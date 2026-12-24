import Quantum.Witness.MoreBase
import Common.OracleGames.Witness.Hide
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The controls for the counts

One host serves all four. It hides a uniform point of eight, which the oracle marks in world true alone. An adversary
that reads all points tells the worlds apart with certainty. -/
noncomputable section
namespace Quantum.More
open Classical Common Common.Hide
open scoped ENNReal
variable {α β : Type}

abbrev needle : Host (Bits (Fin 8)) (Bits (Fin 8)) (fun _ : Unit => Unit) :=
  ⟨Fin 8, fun _ => .pure (), .draw (unif (Fin 8)) .ret, fun _ s => .ret (false, s), fun b s p => .ret (b && p == s),
    fun s p => .ret (p == s)⟩
def out (a : Bool) (_ : Fin 8) : Prog Unit (fun _ => Unit) Bool := .ret a
theorem chance_needle (b) (D : Player (Bits (Fin 8)) (Bits (Fin 8)) α) (o) :
    chance needle b D o = (∑ s, 8⁻¹ * val needle b D o s fun _ => none).toReal :=
  congrArg ENNReal.toReal ((meanOf_bind ..).trans (by simp [meanOf, tsum_fintype]; rfl))
theorem needle_ok : needle.Ok := by
  refine ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun g s p h => ?_⟩
  have e : (p == s) = false := by simpa [fixed] using congrArg PMF.support h
  show PMF.pure (true && p == s) = PMF.pure (false && p == s)
  rw [e]; rfl
theorem names_sum (P : Player (Bits (Fin 8)) (Bits (Fin 8)) (Option (Fin 8))) (T) :
    ∑ s, val needle false P (named needle) s T ≤ 1 := by
  induction P with
  | ret o =>
    rcases o with _ | p
    · exact (Finset.sum_congr rfl fun s _ => Wit.pure_true false).trans_le (by simp)
    · exact (Finset.sum_congr rfl fun s _ => Wit.pure_true (p == s)).trans_le (by simp)
  | draw p k ih =>
    simp only [val_draw, meanOf]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine (ENNReal.tsum_le_tsum fun b => ?_).trans p.tsum_coe.le
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right' (ih b)
  | ask x k ih => cases x <;> exact ih false
theorem needle_hidden : Hidden needle (1 / 8) := fun P => by
  refine (chance_needle ..).trans_le ((ENNReal.toReal_mono (b := 8⁻¹ * 1) (by simp) ?_).trans (by simp))
  rw [← Finset.mul_sum]; exact mul_le_mul_right (names_sum P _) _
/-- The chance in world b at the point s is the chance on the fixed oracle of that world. -/
theorem val_fixed (p : Prog (Fin 8) (Bits _) Bool) (b s T) :
    val needle b (playerLaw all p) out s T = fixed (fun x => b && x == s) p true := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [playerLaw, val_draw, meanOf, ih, fixed, PMF.bind_apply]
  | ask x k ih => exact ih _
/-- A program whose output is the world, at each hidden point, breaks the rule at all values with √e + x below 1. -/
theorem breaks {p : Prog (Fin 8) (Bits _) Bool} (h : ∀ b s, fixed (fun x => b && x == s) p = .pure b) {x e : ℝ}
    (small : √e + x < 1) : ¬ Resists (playerLaw all p) (1 / 8) x e := fun r => by
  have := r _ _ needle out needle_ok needle_hidden
  simp only [Near, chance_needle, val_fixed, h] at this
  simp [ENNReal.mul_inv_cancel] at this
  linarith
theorem root_small : √(1 / 8 : ℝ) < 1 / 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)

theorem fixed_scan {Q : Type} (g : Q → Bool) (l : List Q) (f : ZMod 2 → Prog Q (Bits Q) α) :
    fixed g ((scan l).bind f) = fixed g (f (bit (l.any g))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show fixed g (Prog.bind (if g x then .ret 1 else scan l) f) = _
    cases e : g x <;> simp [e, ih, bit, Prog.bind]
theorem plain_scan {Q : Type} (l : List Q) : Law.Plain all (scan l) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨rfl, Nat.succ_pos _, fun r => by cases r <;> [exact ih; trivial]⟩
theorem any_all (b : Bool) (s : Fin 8) : (List.finRange 8).any (fun x => b && x == s) = b := by
  cases b <;> simp
theorem needsDepth : NeedsDepth := by
  refine ⟨reads_meets unit (plain_scan _), breaks (fun b s => ?_) ?_⟩
  · rw [reads_shadow _ unit, fixed_scan, any_all, fixed_last_bit]
  · have := root_small; simp only [one_mul, zero_mul, Real.sqrt_zero]; linarith
theorem needsCount : NeedsCount := by
  refine ⟨⟨mass_point _, fun _ => caps_after.2 (Law.spends_of_calls (plain_scan _).calls le_rfl fun _ _ _ => trivial)⟩,
    breaks (fun b s => ?_) ?_⟩
  · refine (congrArg _ (shadow_after _ _ _)).trans ((fixed_scan _ _ _).trans ?_)
    rw [any_all]; cases b <;> rfl
  · have := root_small; simp only [one_mul, zero_mul, Real.sqrt_zero]; linarith
theorem wide_fixed (g : Fin 8 → Bool) : fixed g ((Tree.layer (S := reg (Fin 8) 8) Finset.univ one (tilt 1)).shadow
    (point (id, 0, ()))) = .pure (decide (∃ i, g i)) := by
  have c (x) : lawWith (fun x (_ : Unit) => PMF.pure (g x, ())) (one x) () = .pure (bit (g x), ()) := PMF.pure_bind _ _
  rw [fixed_eq_lawWith, lawWith_layer (S := reg (Fin 8) 8) c, ← fixed_eq_lawWith g,
    shift_point, tilt_shadow unit, toss_one]
  by_cases e : ∃ i, g i <;> simp [fixed, bit_ne, e]
theorem wide_law (b s) : fixed (fun x => b && x == s) (wide.shadow ()) = .pure b :=
  (wide_fixed _).trans (by cases b <;> simp)
theorem needsSlots : NeedsSlots := by
  refine ⟨⟨mass_point _, fun _ => ⟨fun x => plain_one x rfl, (Finset.card_fin 8).le, le_rfl, tilt_caps unit.1 unit.2⟩⟩,
    breaks wide_law ?_⟩
  have := root_small; simp only [one_mul, zero_mul, Real.sqrt_zero]; linarith
theorem needsLayers : NeedsLayers := breaks wide_law (by simp)
end Quantum.More
