import Moulin.Model.ReductionConcrete
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.GateAll
import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Rejection.Family
import Moulin.Proof.Rows.Bridge
import Moulin.Proof.Rows.Dither
import Moulin.Proof.Rows.Guard
import Moulin.Proof.Rows.Move
import Moulin.Proof.Rows.One
import Moulin.Proof.Rows.Set
open Common Common.Hop Moulin.Proof.Chain Moulin.Proof.OneKey
noncomputable section
namespace Moulin.Proof.Rows
open Classical Finset Function Shared.Games Common Moulin.Proof.Box
open Common.Hop (Tools)
open Common (Game)
open Shared.Gauss.Core (muOf highOf checkSis Solved eval_recompute eval_verify noDraw_recompute noDraw_verify noDraw_check pure_le length_muOf support_fixed leaves_mono sis_eq odds_real odds_unif)
open Common (length_take48)
open scoped ENNReal
attribute [local irreducible] least moved first
variable (C : Caps)

def plain (k : Mat → PMF (Vec 6 Fq)) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let t ← sample (k A); pure (A, State.start A t)) (reply (simulate C)) ending
theorem unguard (B : Chain.Inner) : (core C .first true).chance B ≤ (plain C fun A => keyLaw.map (Common.image A)).chance B := by
  refine on_le _ (fun _ σ s => σ.2 = s) (fun g F F' u => ?_) (fun g x σ s F F' e u => ?_) (fun g a σ s e => ?_) B
  · simp only [Shared.Gauss.Core.fixed_sample, fixed_pure, PMF.bind_map, comp_def, avg_bind, avg_pure]
    exact avg_le_avg fun A _ => avg_le_avg fun s _ => u _ _ _ rfl
  · subst e; rw [fixed_map, avg_map]; exact avg_le_avg fun r _ => u _ _ _ rfl
  · subst e; rw [fixed_map, map_true, ← avg_true]
    have one (b d : Bool) : indB (b && d) ≤ indB b := by cases b <;> cases d <;> simp [indB]
    exact avg_le_avg fun b _ => one ..
end Moulin.Proof.Rows
end
noncomputable section
namespace Moulin.Proof.Rows
open Classical Finset Function Shared.Games Common Moulin.Proof.Box
open Common (Gains Sends)
open Common.Hop (Tools)
open Common.Hop (chance_nonneg)
def coreOf (C : Caps) (v : Gains) (n : ℕ) (Y : ℝ) : ℝ :=
  let Y7 := (√(swapped ^ C.opens * Y + v.freshE 1 n C.opens eCell) + v.freshX 1 n C.opens eCell) ^ 2
  let N : ℕ := min (2 * C.blocks) C.opens
  eMatrix + dithered ^ (4 * C.blocks) * ((law21.s0 ^ N * law21.σ ^ C.opens) ^ (1 / 512 : ℝ) * Y7 ^ (511 / 512 : ℝ) + N * law21.eps)
theorem core_le (T : Tools) (mixes : Mixes) {C} (B : Chain.Inner) (v : Gains) (hv : v.Bounds Ask.isOra B) {Y : ℝ}
    (hY : (plain C fun A => keyLaw.map (Common.image A)).chance B ≤ Y) :
    (core C .real false).chance B ≤ coreOf C v (34 * C.opens + 6) Y := by
  have a := near_le (chance_nonneg _ _) (SetAt.Mix.sets T C B v hv)
    ((swaps T C B).trans (mul_le_mul_of_nonneg_left ((unguard C B).trans hY) (pow_nonneg swapped_nonneg _)))
  have b := (Trees.Mix.tilts T gates C law21 B (by norm_num [law21]) (by norm_num [law21]) (by norm_num [law21])
    Family.holds mixes).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) a (by norm_num)) (by unfold law21; positivity)) le_rfl)
  have c := (dithers T C B).trans (mul_le_mul_of_nonneg_left b (pow_nonneg dithered_nonneg _))
  exact (Test.Mix.guards T C B).trans (by rw [add_comm]; exact add_le_add le_rfl c)
theorem signs_le (T : Tools) (mixes : Mixes) (C : Caps) {a : ℝ} (h1 : 1 < a) (h2 : a ≤ 2 ^ 16) (B : Box.Caller) (v : Gains) (M : ℕ)
    (hv : v.Bounds Call.isOra B) (hs : Sends Call.isOra B M) {Y : ℝ}
    (hY : (plain C fun A => keyLaw.map (Common.image A)).chance ((toCore C).run B) ≤ Y) :
    (signs (one C)).chance B ≤ eTable + psibar a ^ ((1 + C.resharings) / a) * coreOf C v (34 * C.opens + 6) Y ^ (1 - 1 / a) := by
  obtain ⟨-, ⟨ans', r2⟩, core0, -, -⟩ := profiles C
  have p2 := T.passes _ _ _ _ _ _ _ _ (toCore C) _ _ (max · 1) (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
  have o2 := (T.owns _ _ _ _ _ _ _ _ (toCore C) _ _ _ _ hs).1 _ _ (steps_below core0)
  have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ o2 hv
  have c := (Mix.plants T C _).trans (core_le T mixes _ _ v2 hY)
  have e : coreOf C (v.under (max · 1) (0 * (M + 2))) (34 * C.opens + 6) Y = coreOf C v (34 * C.opens + 6) Y := by
    simp only [coreOf, Gains.under, max_self, zero_mul, mul_zero, add_zero]
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  exact (Mix.tests C _).trans ((moves_step T C _ a h1 h2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) (c.trans e.le) θ) (Real.rpow_nonneg (psibar_nonneg a) _))))
end Moulin.Proof.Rows
end
