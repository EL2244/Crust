import Common.OracleGames.Proof.SmallRangeTop
import Common.Prog
import Common.Oracle
/-! # A witness and a control for the bound on SmallRange -/
noncomputable section
namespace Common.SmallRange
open Classical Function
open scoped ENNReal

/-- Two points of one stem. The player calls both, and says whether the first parts agree and the second parts differ. -/
def both : Player (fun _ : Bool => ()) Bool fun _ => Bool :=
  .ask (.ask false) fun a => .ask (.ask true) fun b => .ret (a.1 == b.1 && a.2 != b.2)
/-- both makes two calls, and its gap is 1/4 under a bound of 1/2. -/
def Witness : Prop := Law.Calls (fun _ => true) both 2 ∧ gap _ both = 1 / 4
/-- With n = 1 the premise and the bound fail for both. -/
def Control : Prop := ¬ Law.Calls (fun _ => true) both 1 ∧
  (1 : ℕ) * ((1 : ℕ) - 1) / 2 / (Fintype.card Bool : ℝ) < gap _ both

theorem left_both : chance _ false both = 1 / 4 := by
  change (lazy (V := fun _ : Bool => Bool × Bool) (fun _ => unif _) (.ask false fun a => .ask true fun b =>
    .ret (a.1 == b.1 && a.2 != b.2)) (fun _ => none) true).toReal = _
  simp [lazy, tsum_fintype, Fintype.sum_prod_type]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num
theorem right_both : chance _ true both = 0 := by
  have key (ν : (c : Bool ⊕ Unit × Bool) → PMF (Cell Bool Bool (fun _ : Unit => Bool) c))
      (h1 : ∀ x, ν (.inl x) = unif Bool) (h2 : ∀ c, ν (.inr c) = unif Bool) : (lazy ν (.ask (.inl false) fun y =>
      .ask (.inr ((), y)) fun z => .ask (.inl true) fun y' => .ask (.inr ((), y')) fun z' =>
      .ret (y == y' && z != z')) (fun _ => none) true).toReal = 0 := by
    simp [lazy, tsum_fintype, h1, h2]
  unfold chance
  refine key _ ?_ ?_ <;> intro _ <;> rfl
theorem gap_both : gap _ both = 1 / 4 := by rw [gap, left_both, right_both]; norm_num
theorem witness : Witness := ⟨by simp [both, Law.Calls], gap_both⟩
theorem control : Control := ⟨by simp [both, Law.Calls], by rw [gap_both]; norm_num⟩
end Common.SmallRange
