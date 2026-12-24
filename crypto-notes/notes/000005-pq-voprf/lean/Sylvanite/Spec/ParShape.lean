/-! The numbers of the shape of each suite. Written by tools/gen/suite_nums.py; do not edit. -/
namespace Sylvanite.Par

/-- The number of the suite. -/
abbrev id_P192T : Nat := 2
abbrev id_V192 : Nat := 3
abbrev id_V192T : Nat := 4
abbrev id_B192 : Nat := 5
/-- Points of the PRF that one request asks for. -/
abbrev points_P192T : Nat := 1
abbrev points_V192 : Nat := 40
abbrev points_V192T : Nat := 40
abbrev points_B192 : Nat := 256
/-- The factor of the squared number of queries in the error of the reductions on lists, before the loss K. -/
abbrev thin_P192T : Nat := 3
abbrev thin_V192 : Nat := 11
abbrev thin_V192T : Nat := 11
abbrev thin_B192 : Nat := 11
/-- The degree of the extension field of the client's proof. -/
abbrev deg_P192T : Nat := 7
abbrev deg_V192 : Nat := 5
abbrev deg_V192T : Nat := 5
abbrev deg_B192 : Nat := 5
/-- The agreement thresholds of the two proofs. -/
abbrev clThr_P192T : Nat := 56
abbrev clThr_V192 : Nat := 85
abbrev clThr_V192T : Nat := 103
abbrev clThr_B192 : Nat := 147
abbrev keyThr_P192T : Nat := 235
abbrev keyThr_V192 : Nat := 433
abbrev keyThr_V192T : Nat := 433
abbrev keyThr_B192 : Nat := 433
/-- The bound on the client's masks. -/
abbrev betaMax_P192T : Nat := 1320
abbrev betaMax_V192 : Nat := 171472
abbrev betaMax_V192T : Nat := 300076
abbrev betaMax_B192 : Nat := 163817
/-- The l1 norm of t. -/
abbrev l1_P192T : Nat := 11
abbrev l1_V192 : Nat := 1531
abbrev l1_V192T : Nat := 1531
abbrev l1_B192 : Nat := 1531

end Sylvanite.Par
