import Challenge
import Witness.Claims.Names
/-! # Every function that a target exports has a contract -/
namespace PQ.Covered

/-- The functions of the text whose names begin with `fastpq_` are the 63 that have contracts. -/
def Exact (T : String) (P : NistP.Edge.Program) : Prop :=
  ((P.funcs.map (·.1.toList)).filter ("fastpq_".toList.isPrefixOf ·)).isPerm ((names T).map (·.toList)) = true

theorem exact : (names "").length = 63 ∧ ∀ e ∈ [("avx2", Text.avx2), ("avx512y", Text.avx512y), ("avx512", Text.avx512), ("zen", Text.zen),
    ("neon", Text.neon), ("sha3", Text.sha3), ("v2", Text.v2), ("apple", Text.apple), ("portable", Text.portable)], Exact e.1 e.2 := by
  unfold Exact; decide +kernel

end PQ.Covered
