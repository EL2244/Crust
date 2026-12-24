import Graupel.Turns.Keys.Proof.Tokens.Outer
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
/-! # After key generation, the strong forms with tokens: the PRF, collisions of the hash, and repeated strings -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (lazy_of_fixed)
open Graupel.Turns.Whole (cell listed pairPrf)
open Graupel.Turns.Whole.Mu (last0)
open Graupel.Turns.Keys.FormZero
open WithTokens.Upper
attribute [local irreducible] Tamper.Short
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

theorem chance_ideal (strict) (A : Forger F Z o) : (ideal F Z o C strict).chance A = (lazy Whole.Cell.dist
    (WithTokens.Upper.listing F Z o C Whole.freshly (fun f l g => last0 F Z (beyond F Z l) strict f g) false A) (fun _ => none) true).toReal := by
  refine Eq.trans ?_ ((WithTokens.dealt F Z C).chance_playing o C _ [] _ _ cell (listed F Z C cell Whole.freshly)
    (fun f l g => last0 F Z (beyond F Z l) strict f g) A)
  unfold ideal
  refine congrArg (fun t => Game.chance ((WithTokens.dealt F Z C).playing o C _ _ _ _ _ t false) A) (funext₃ fun f l g => ?_)
  have e (h : Bytes → Prog Whole.Cell Whole.Cell.Ans Bytes) (L : List Bytes) : lower (L.mapM h) = L.mapM fun m => lower (h m) := by
    induction L with
    | nil => rfl
    | cons m L ih => rw [List.mapM_cons, List.mapM_cons, ← ih]; simp only [lower, Hop.via_bind, Hop.via_pure]
  simp only [lower] at e
  simp only [last0, Whole.Mu.closing, Whole.verdict, lower, Hop.via_bind, Hop.via_map, Hop.via_pure, Proof.Text.via_twice, e]
  rfl
theorem checked_le (A : Forger F Z o) : (lazy Whole.Cell.dist (WithTokens.Upper.listing F Z o C Whole.freshly
    (checked F Z (beyond F Z)) false A) (fun _ => none) true).toReal ≤ (ideal F Z o C false).chance A := by
  rw [chance_ideal]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  simp only [run_reached, Runs.closing, fixed_bind, bind_true, fixed_ended]
  refine congrArg _ (funext fun r => congrArg (worth · _ _) (funext₂ fun f s => ?_))
  simp only [last0, Whole.Mu.closing, Whole.verdict, fixed_bind, bind_true, checked, judge, Bool.false_eq_true,
    false_imp_iff, and_true, avg_const, fixed_map, map_true, avg_map]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Whole.Apart F s.1.2.2)) = PMF.pure (decide b && decide (Whole.Apart F s.1.2.2)) true
  cases (decide b && decide (Whole.Apart F s.1.2.2)) <;> simp [indB]
theorem outer_le : Outer := fun _ F Z o C A _ _ => by
  have real := le_pair F Z o C (beyond F Z) (fun _ _ _ _ e => by simp only [beyond, Whole.barred, e]) A
  have swap := sub_le_iff_le_add'.1 (le_abs_self
    ((pairPrf F true).chance (fun _ => (WithTokens.toPairPrf F Z o C (beyond F Z)).run A ()) -
      (pairPrf F false).chance fun _ => (WithTokens.toPairPrf F Z o C (beyond F Z)).run A ()))
  have random := pair_false F Z o C (beyond F Z) A
  have hash := hashes F Z o C (beyond F Z) A
  have coins := coins_le F Z o C (beyond F Z) A
  have last := checked_le F Z o C A
  rw [run_listing] at random
  unfold advantage
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Turns.Keys.Strong.Tokens
