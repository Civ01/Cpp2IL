using System;
using System.Linq;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.Reflection;

namespace LibCpp2IL.Metadata;

public class Il2CppPropertyDefinition : ReadableClass, IIl2CppTokenProvider
{
    public int nameIndex;
    public Il2CppVariableWidthIndex<Il2CppMethodDefinition> get;
    public Il2CppVariableWidthIndex<Il2CppMethodDefinition> set;
    public uint attrs;
    [Version(Max = 24)] public int customAttributeIndex;
    public uint token;

    [NonSerialized] private Il2CppTypeDefinition? _type;

    public int PropertyIndex => OwningContext.ReflectionCache.GetPropertyIndexFromProperty(this);

    public Il2CppTypeDefinition? DeclaringType
    {
        get
        {
            if (_type != null)
                return _type;

            _type = OwningContext.Metadata.typeDefs.FirstOrDefault(t => t.Properties!.Contains(this));
            return _type;
        }
        internal set => _type = value;
    }

    public string? Name { get; private set; }

    public Il2CppMethodDefinition? Getter => get.IsNull || DeclaringType == null ? null : OwningContext.Metadata.GetMethodDefinitionFromIndex(DeclaringType.FirstMethodIdx + get);

    public Il2CppMethodDefinition? Setter => set.IsNull || DeclaringType == null ? null : OwningContext.Metadata.GetMethodDefinitionFromIndex(DeclaringType.FirstMethodIdx + set);

    /// <summary>
    /// True if this property has neither a getter nor a setter. This is legal in IL, and happens in practice when an IL weaver
    /// (e.g. InlineMethod.Fody, as used by ZstdSharp) removes the accessor methods but leaves the property definition behind.
    /// Such properties carry no type information, so <see cref="PropertyType"/> and <see cref="RawPropertyType"/> are null for them.
    /// </summary>
    public bool HasNoAccessors => Getter == null && Setter == null;

    //The value parameter is always the last parameter of the setter (indexers put their index parameters first)
    private Il2CppParameterReflectionData? SetterValueParameter => Setter?.Parameters is { Length: > 0 } setterParams ? setterParams[^1] : null;

    public Il2CppTypeReflectionData? PropertyType => Getter != null ? Getter.ReturnType : SetterValueParameter?.Type;

    public Il2CppType? RawPropertyType => Getter != null ? Getter.RawReturnType : SetterValueParameter?.RawType;

    public bool IsStatic => Getter?.IsStatic ?? Setter?.IsStatic ?? false;
    public uint Token => token;

    public override void Read(ClassReadingBinaryReader reader)
    {
        nameIndex = reader.ReadInt32();

        //Cache name now
        var pos = reader.Position;
        Name = ((Il2CppMetadata)reader).ReadStringFromIndexNoReadLock(nameIndex);
        reader.Position = pos;

        get = Il2CppVariableWidthIndex<Il2CppMethodDefinition>.Read(reader);
        set = Il2CppVariableWidthIndex<Il2CppMethodDefinition>.Read(reader);
        attrs = reader.ReadUInt32();

        if (IsAtMost(24f))
            customAttributeIndex = reader.ReadInt32();

        token = reader.ReadUInt32();
    }
}
