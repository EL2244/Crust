import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Proof.Whole.Channels.ComPlant
open _root_.Common Moulin.Base Moulin.Engine Moulin.Engine.End MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (each gauss)
open _root_.Common (avg fixed)
open _root_.Common (Closed odds)
open MoulinUnaided.Whole.LatticeCommit (keyP matP rowP Capped capTail odds_draws lawM_comKey mean_comKeys)

theorem capped_le (Φ : ComKey → ℝ≥0∞) (hΦ : ∀ K, Φ K ≤ 1) : mean (keyP True) (fun k => Φ k.1) ≤
    (mean matP fun A => mean (rowP 6 (gauss 3.2 0)) fun s => mean (rowP 142 (gauss 3.2 0)) fun e => Φ (LatticeCommit.planted A s e)) +
      1 / 2 ^ 431 := by
  simp only [keyP, if_true, mean_bind, mean_pure]
  rw [← mean_const matP (1 / 2 ^ 431), ← mean_add]
  refine mean_mono _ fun A _ => ?_
  rw [← mean_const (rowP 6 (gauss 3.2 0)) (1 / 2 ^ 431), ← mean_add]
  refine mean_mono _ fun s _ => le_trans ?_ (add_le_add le_rfl capTail)
  rw [← mean_add]
  refine mean_mono _ fun e _ => ?_
  by_cases h : Capped e
  · simp only [if_pos h, add_zero, le_refl]
  · rw [if_neg h, if_neg h]; exact le_add_left (hΦ _)
attribute [local irreducible] each elt rowP matP in
theorem lift_one (Γ : ComKey → Closed Bool) (Φ : ComKey → ℝ≥0∞) (one : ∀ K, Φ K ≤ 1) (e : ∀ K, fixed (fun _ => ()) (Γ K) true = Φ K) :
    (mean (keyP True) fun k => Φ k.1).toReal ≤ (learning 64 p 6 142 Γ + 1 / 2 ^ 431) + (mean (keyP False) fun k => Φ k.1).toReal := by
  have ex := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => one _), ENNReal.div_ne_top (by simp) (by simp)⟩) (capped_le Φ one)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => one _))
    (ENNReal.div_ne_top (by simp) (by simp)), ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at ex
  have mat : distM 0 (each 142 fun _ => each 6 fun _ => elt 64 (below p)) = matP := by rw [lawM_eq, lawOf_mat]
  have row (n) : distM 0 (each n fun _ => elt 64 (Coin.call (Ask.gauss 3.2 0))) = rowP n (gauss 3.2 0) := by
    rw [lawM_eq, lawOf_row, lawOf_call]; rfl
  have flat : distM 0 (each 142 fun _ => elt 64 (below p)) = rowP 142 (belowP p) := by rw [lawM_eq, lawOf_row]; rfl
  simp only [learning, odds_draws, Moulin.Engine.lawM_bind, lawM_pure, mean_bind, mean_pure, mat, row, flat, e]
  generalize (mean (keyP True) fun k => Φ k.1).toReal = a at ex ⊢
  simp only [keyP, if_false, mean_bind, mean_pure]
  unfold LatticeCommit.planted at ex
  generalize (1 / 2 ^ 431 : ℝ) = δ at ex ⊢
  linarith [le_abs_self ((mean matP fun A => mean (rowP 6 (gauss 3.2 0)) fun s => mean (rowP 142 (gauss 3.2 0)) fun e =>
    Φ (A, fun i => pos p (∑ j, A i j * s j + e i))).toReal -
    (mean matP fun A => mean (rowP 142 (belowP p)) fun b => Φ (A, b)).toReal)]
end MoulinUnaided.Whole.KeyStore.Fourth
