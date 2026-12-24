import Common.OracleGames.Proof.CollideTop
import Common.Prog
import Common.Oracle
/-! # A witness and controls for the bound on Collide -/
noncomputable section
namespace Common.Collide
open Classical Function
open scoped ENNReal

/-- Two points with uniform bits, each its own mark. -/
abbrev bits : (_ : Bool) → PMF Bool := fun _ => unif Bool
abbrev same : Unit → (_ : Bool) → Bool → Bool := fun _ _ y => y
/-- The player looks at both points. -/
def both : Player Unit fun _ : Bool => Bool := fun _ => .ask (.look false) fun _ => .ask (.look true) fun _ => .ret ()
/-- both meets the premises with n = 2 and γ = 1/2, and it wins with chance 1/2, which is the bound. -/
def Witness : Prop := Spread bits same (1 / 2) ∧ (∀ w, Law.Calls (fun _ => true) (both w) 2) ∧
  chance (.pure ()) bits same both = 1 / 2
/-- With n = 1 or γ = 1/4 a premise and the bound fail for both. With γ = -1 on one point the other premises hold and
the bound fails. -/
def Controls : Prop := ¬ Law.Calls (fun _ => true) (both ()) 1 ∧ ¬ Spread bits same (1 / 4) ∧
  (1 : ℕ) * ((1 : ℕ) - 1) / 2 * (1 / 2 : ℝ) < chance (.pure ()) bits same both ∧
  (2 : ℕ) * ((2 : ℕ) - 1) / 2 * (1 / 4 : ℝ) < chance (.pure ()) bits same both ∧
  Spread (fun _ : Unit => unif Bool) (fun (_ : Unit) _ y => y) (-1) ∧
  (2 : ℕ) * ((2 : ℕ) - 1) / 2 * (-1 : ℝ) <
    chance (.pure ()) (fun _ : Unit => unif Bool) (fun (_ : Unit) _ y => y) fun _ => .ret ()

theorem one_bit (b : Bool) : (unif Bool).toOuterMeasure {y | y = b} = 2⁻¹ := by
  rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]; simp
theorem chance_both : chance (.pure ()) bits same both = 1 / 2 := by
  unfold chance
  refine (congrArg (fun p => (lazy bits p (fun _ => none) true).toReal) (?_ : _ = .draw (.pure ()) fun _ =>
    .ask false fun y => .ask true fun y' => .ret (y == y'))).trans (by simp [lazy, tsum_fintype])
  refine congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.ask false) (funext fun y =>
    congrArg (Prog.ask true) (funext fun y' => congrArg Prog.ret ?_)))
  cases y <;> cases y' <;> simp [Probe.point]
theorem witness : Witness := by
  refine ⟨fun _ _ _ y' _ => ?_, fun _ => by simp [both, Law.Calls], chance_both⟩
  rw [one_bit, one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
theorem controls : Controls := by
  refine ⟨by simp [both, Law.Calls], fun h => ?_, by rw [chance_both]; norm_num, by rw [chance_both]; norm_num,
    fun _ _ _ _ h => (h rfl).elim, lt_of_lt_of_le (by norm_num) ENNReal.toReal_nonneg⟩
  have := h () false true false (by simp)
  rw [one_bit, one_div, ENNReal.ofReal_inv_of_pos four_pos, ENNReal.inv_le_inv] at this
  norm_num at this
end Common.Collide
