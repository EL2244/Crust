import Model.Check
import Model.Deal
set_option exponentiation.threshold 400
set_option linter.unusedSectionVars false
namespace MM
open Lean.Grind Fields

/-- specs/moulin-majority-bytes.md, section 4: A run's program gives five sizes. nsm counts sources and working masks, M1 = 972, and R bounds the relations. -/
structure Sizes where
  nsm : Nat
  nP : Nat
  nq : Nat
  M2 : Nat
  R : Nat
  M2_pos : 0 < M2
  work_le : nsm + 12 * (4 + 2 * 972 + 2 * M2) - 12 ≤ 2 ^ 22
  nP_le : nP ≤ 2 ^ 22
  nq_le : nq ≤ 2 ^ 22
  R_le : R ≤ 2 ^ 22
  fold_le : 2 * 972 + 2 * M2 ≤ 2 ^ 19

/-- The segments of the log of a key generation: relations, products of each. -/
def keySeg : List (Nat × Nat) :=
  [(28092, 1), (2816, 0), (325, 11), (325, 5), (1472, 1), (64, 2), (1, 127), (1380, 1), (165, 0), (4380, 1), (1, 74), (1, 72)]

namespace Setting
theorem dimP : XP.dim = 12 := spec_fields.1.1
theorem dimQ : XQ.dim = 32 := spec_fields.2.1.1

end Setting

def Sizes.keygen : Sizes :=
  ⟨18728 + 9186, 3241, 2902, 329, 39022, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end MM
