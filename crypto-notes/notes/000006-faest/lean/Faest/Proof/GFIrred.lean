import Faest.Proof.IrredFast
namespace Faest
instance isField8 : GF.IsField 8 :=
  isField_of_floop 0x1b 0x19
    (by decide) (by decide +kernel) (by decide +kernel)
instance isField128 : GF.IsField 128 :=
  isField_of_floop 0x87 0xeac5f769c0dce3010e26706011a9728e
    (by decide) (by decide +kernel) (by decide +kernel)
instance isField192 : GF.IsField 192 :=
  isField_of_floop 0x87 0xb9ddce9c6b037c01409f703acb797b15c8463ff4793bcd5d
    (by decide) (by decide +kernel) (by decide +kernel)
instance isField256 : GF.IsField 256 :=
  isField_of_floop 0x425 0x202fb1ee70716d06b0ae9f290e7b3e31fa81b46475537a47c10a8c743d71aa5d
    (by decide) (by decide +kernel) (by decide +kernel)
end Faest
