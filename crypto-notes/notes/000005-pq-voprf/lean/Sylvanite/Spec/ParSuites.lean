/-! The numbers in the bounds of each suite. Written by tools/gen/suite_nums.py; do not edit. -/
namespace Sylvanite.Par

/-- The loss of the reduction. -/
abbrev K_P192T : Nat := 15
abbrev K_V192 : Nat := 3
abbrev K_V192T : Nat := 3
abbrev K_B192 : Nat := 3
/-- The factor of the squared number of queries in quantum forgery. -/
abbrev qloss_P192T : Nat := 79
abbrev qloss_V192 : Nat := 67
abbrev qloss_V192T : Nat := 67
abbrev qloss_B192 : Nat := 67
/-- Bits of privacy per session. -/
abbrev simBits_P192T : Nat := 97
abbrev simBits_V192 : Nat := 95
abbrev simBits_V192T : Nat := 95
abbrev simBits_B192 : Nat := 93
/-- The same without the simulator's own attempts. -/
abbrev viewBits_P192T : Nat := 97
abbrev viewBits_V192 : Nat := 96
abbrev viewBits_V192T : Nat := 95
abbrev viewBits_B192 : Nat := 94
/-- Bits of failure of Blind. -/
abbrev blindBits_P192T : Nat := 80
abbrev blindBits_V192 : Nat := 80
abbrev blindBits_V192T : Nat := 79
abbrev blindBits_B192 : Nat := 80
/-- The same against quantum queries. -/
abbrev qblindBits_P192T : Nat := 80
abbrev qblindBits_V192 : Nat := 80
abbrev qblindBits_V192T : Nat := 79
abbrev qblindBits_B192 : Nat := 80
/-- Bits of failure of KeyGen. -/
abbrev runBits_P192T : Nat := 279
abbrev runBits_V192 : Nat := 357
abbrev runBits_V192T : Nat := 354
abbrev runBits_B192 : Nat := 355
/-- Bits of failure of the tag hash. -/
abbrev tagBits_P192T : Nat := 121
abbrev tagBits_V192 : Nat := 448
abbrev tagBits_V192T : Nat := 448
abbrev tagBits_B192 : Nat := 448
/-- Attempts of KeyGen that succeed, per thousand. -/
abbrev keyRate_P192T : Nat := 531
abbrev keyRate_V192 : Nat := 620
abbrev keyRate_V192T : Nat := 617
abbrev keyRate_B192 : Nat := 618
/-- Attempts of Blind that fail, per thousand. -/
abbrev blindRate_P192T : Nat := 176
abbrev blindRate_V192 : Nat := 176
abbrev blindRate_V192T : Nat := 177
abbrev blindRate_B192 : Nat := 174
/-- The same for the simulator. -/
abbrev dummyRate_P192T : Nat := 176
abbrev dummyRate_V192 : Nat := 176
abbrev dummyRate_V192T : Nat := 177
abbrev dummyRate_B192 : Nat := 174
/-- Expected attempts of the simulator, in thousandths. -/
abbrev tries_P192T : Nat := 1216
abbrev tries_V192 : Nat := 1216
abbrev tries_V192T : Nat := 1217
abbrev tries_B192 : Nat := 1213
/-- The loss from the mask of the key proof, in thousandths. -/
abbrev mask_P192T : Nat := 7962
abbrev mask_V192 : Nat := 1397
abbrev mask_V192T : Nat := 1605
abbrev mask_B192 : Nat := 1398
/-- The error of a view, in units of 2^-116. -/
abbrev viewUnits_P192T : Nat := 286926
abbrev viewUnits_V192 : Nat := 553164
abbrev viewUnits_V192T : Nat := 788510
abbrev viewUnits_B192 : Nat := 2295748
/-- The error of an encryption, in units of 2^-116. -/
abbrev encUnits_P192T : Nat := 41990
abbrev encUnits_V192 : Nat := 181253
abbrev encUnits_V192T : Nat := 298502
abbrev encUnits_B192 : Nat := 1056785
/-- Bits of zero knowledge of the oracle proof. -/
abbrev zk_P192T : Nat := 211
abbrev zk_V192 : Nat := 234
abbrev zk_V192T : Nat := 233
abbrev zk_B192 : Nat := 233
/-- Blocks that hold the positions drawn from a nonce. -/
abbrev nonceBlocks : Nat := 407

end Sylvanite.Par
