import Faest.Proof.IrredFast
namespace Faest
instance isField384 : GF.IsField 384 :=
  isField_of_floop 0x100d 0x6f5da6359476ba88945f6565cadf93b239c7358f1155df7e105263423e2da627582617ccb002b7ebed357eda219d92d4
    (by decide) (by decide +kernel) (by decide +kernel)
instance isField576 : GF.IsField 576 :=
  isField_of_floop 0x2019 0xcc532964d37620882713c0aa345c276c61b20da3a11b5c3e6b133792b758b0e49831954abeb3f00549577239d1b362a54fb5f01a07b8259a6ce0a228d3da904f78027e8b2ce990a8
    (by decide) (by decide +kernel) (by decide +kernel)
instance isField768 : GF.IsField 768 :=
  isField_of_floop 0xa0011 0x527d48edec333f0521389e2ba5c6d019437ff96404d93bb012b274aea166c6f1deb4ddb30213e11c0855ac142291d87854bf53a598cbb107549aa1accef336934cc1690a80af187aab67d0394ef0f9825d912a5ff0f05c8cdefccc720712c75e
    (by decide) (by decide +kernel) (by decide +kernel)
end Faest
