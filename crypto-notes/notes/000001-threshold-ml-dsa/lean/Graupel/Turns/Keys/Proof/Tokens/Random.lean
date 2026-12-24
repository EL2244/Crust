import Graupel.Turns.Keys.Proof.Tokens.All
/-! # After key generation, Graupel with tokens: the game with random functions under the keys of honest pairs -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Hops.Tool Upper
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Whole (pairPrf approvalPrf search)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) (A : Forger F Z o)
/-- The chance of the goal win in this game. -/
abbrev random (win : Whole.Pass.Aim F Z (Forgery Crew.types)) : ℝ := (pairPrf F false).chance fun _ => (toPairPrf F Z o C win).run A ()
theorem random_split : random F Z o C A (Whole.Pass.goal F Z) ≤ random F Z o C A (Whole.Pass.clean F Z) + random F Z o C A (barred F Z) := by
  rw [random, random, random, pair_false, pair_false, pair_false, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Whole.Cell.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [run, run_reached, FormZero.Runs.closing, fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add, fixed_ended, worth]
  refine avg_le_avg fun r _ => ?_
  split_ifs
  swap; · exact zero_le
  simp only [judge]
  rw [Whole.fixed_decide, Whole.fixed_decide, Whole.fixed_decide]
  simp only [barred, Whole.Pass.clean, seq_eq_bind_map, Proof.Text.map_then, Hop.via_bind, Hop.via_map, fixed_bind, fixed_map,
    Hyb.avg_bind', avg_map]
  rw [← avg_const (fixed g ((Whole.Pass.goal F Z ..).via _)) (avg (fixed g ((Whole.barred F Z ..).via _)) _), ← Hyb.avg_add]
  refine avg_le_avg fun a _ => ?_
  rw [← Hyb.avg_add, ← avg_const (fixed g ((Whole.barred F Z ..).via _)) (indB _)]
  refine avg_le_avg fun b _ => ?_
  by_cases h : a <;> by_cases hb : b <;> simp [indB, h, hb]
theorem random_clean : random F Z o C A (Whole.Pass.clean F Z) ≤
    Whole.collision F ((toCollision F Z o C).run A ()) + 1 / 2 ^ 257 + (ideal F Z o C false).chance A := by
  have same := pair_false F Z o C (Whole.Pass.clean F Z) A
  have hash := hashes F Z o C (Whole.Pass.clean F Z) A
  have coins := coins_le F Z o C (Whole.Pass.clean F Z) A
  have last := checked_le F Z o C A
  rw [run_listing] at same
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  unfold random
  linarith
theorem random_barred {qH M} (b : Bounded o A qH M) : random F Z o C A (barred F Z) ≤
    advantage (approvalPrf F) ((toApprovalPrf F Z o C (barred F Z)).run A ()) + search qH M := by
  obtain ⟨aim, e, zero⟩ := Barred.never E F Z o C (Forgery Crew.types)
  have u := (pair_pointed F Z o C (fun _ => aim.goal) A).trans (approval_true F Z o C _ A).symm
  have v := (approval_false F Z o C (fun _ => aim.goal) A).trans (pointed_tabled F Z o C aim A)
  have w := le_abs_self ((approvalPrf F true).chance (fun _ => (toApprovalPrf F Z o C fun _ => aim.goal).run A ()) -
    (approvalPrf F false).chance fun _ => (toApprovalPrf F Z o C fun _ => aim.goal).run A ())
  have x := Barred.by_name E F Z o C _ aim A
  have y := Barred.masks Box.near E F Z o C _ aim A qH M b
  have z := Barred.openers E F Z o C _ aim A qH M b
  rw [zero A] at z
  dsimp only at x
  rw [e] at u v w
  unfold random advantage search barred
  generalize ((qH : ℝ) + 2 ^ 13 * M) / 2 ^ 383 = e at z ⊢
  linarith
set_option exponentiation.threshold 600 in
theorem random_functions : Random := fun o x u y v E F Z C ε A qH M fit few pos right b => by
  have f : ∀ B, World.rom.nma65 true B ≤ y B := v.elim Top.key_term fun ⟨L, pre, S, low, high, e⟩ B =>
    e ▸ Graupel.Ending.toStock B L pre S low high
  have gains : (Gains.counted qH).Bounds (isOracle o) A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := ideal_le hops (random_clean F Z o C A) fit few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  obtain ⟨-, r, l, c0, s, -⟩ := signs (A := A) (C := C)
  have one : random F Z o C A (Whole.Pass.clean F Z) ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have none : 0 ≤ Whole.collision F ((toCollision F Z o C).run A ()) := ENNReal.toReal_nonneg
  have clean := s ▸ Whole.Pass.classical_fold one none fit.2.2.2 pos r l c0 main
  have up := (rises (A := A) (C := C) (a := Whole.collision F ((toCollision F Z o C).run A ())) u f (Whole.calls_pos qH M) pos .passed).1
  have split := random_split F Z o C A
  have more := random_barred F Z o C A b
  simp only [Count.error, sub_self, add_zero] at up
  dsimp only [Whole.tokensBound, random] at clean split up more ⊢
  linarith
end Graupel.Turns.Keys.WithTokens
