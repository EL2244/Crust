import Potluck.Spec.Marked
import Faest.Spec.Instances
/-! Facts about the marked places, computed for the twelve parameter sets. -/
namespace Faest.Quantum.Marked

/-- Place `p` can be replaced after the places `R`. -/
def Next (P : Params) (R : List Nat) (p : Nat) : Prop :=
  p < 3 * P.L ∧ p ∉ R ∧ (p = 0 ∨ P.placeParent p ∈ R) ∧ (2 * P.L - 1 ≤ p → P.em = false) ∧
    P.mainTweak p < P.sideTweak p ∧ P.sideTweak p < 2 ^ 32

instance (P R p) : Decidable (Next P R p) := by unfold Next; infer_instance

structure OK (P : Params) : Prop where
  next : ∀ J, J < P.marked.length → Next P (P.marked.take J) (P.marked.getD J 0)
  stream : ∀ i, i < P.tau → ∀ j, j < 2 → P.streamPlace i j ∈ P.marked
  grind : 10 * P.w ≤ P.lam
  blocks : Ctx.nblk (4 * P.lam) + Ctx.nblk P.lhat ≤ 32
  count : 54 ≤ P.marked.length ∧ P.marked.length ≤ 207 ∧ P.marked.length < P.Topen + 3 * P.tau ∧
    (P.lam = 128 → P.marked.length ≤ 110)

theorem ok (s : ParamSet) : OK s.params := by
  cases s <;> constructor <;> decide +kernel

end Faest.Quantum.Marked
