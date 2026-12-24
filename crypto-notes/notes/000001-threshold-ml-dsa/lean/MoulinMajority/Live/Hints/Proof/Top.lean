import MoulinMajority.Live.Hints.Data
import MoulinMajority.Live.Hints.Proof.Challenge
import MoulinMajority.Live.Hints.Proof.ChallengeShare
import MoulinMajority.Live.Hints.Proof.Counting
import MoulinMajority.Live.Hints.Proof.JoinAll
import MoulinMajority.Live.Hints.Proof.Keys
import MoulinMajority.Live.Hints.Proof.Pairs
import MoulinMajority.Live.Hints.Proof.Places
import MoulinMajority.Live.Hints.Proof.Products
import MoulinMajority.Live.Hints.Proof.Reach
import MoulinMajority.Live.Hints.Proof.Smooth
import MoulinMajority.Live.Hints.Proof.Spread
import MoulinMajority.Live.Hints.Proof.TablesHeavyTop
import MoulinMajority.Live.Hints.Proof.TablesHeavyZero
import MoulinMajority.Live.Hints.Proof.TablesHigh
import MoulinMajority.Live.Hints.Proof.TablesLow
import MoulinMajority.Live.Hints.Proof.Transfer
/-! # The numbers -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games
open scoped ENNReal

abbrev α (r : ZMod 1024) : ℝ := lineA.getD (cls r) 0 / 2 ^ 40
abbrev β (r : ZMod 1024) : ℝ := lineB.getD (cls r) 0 / 2 ^ 72
def Tables : Prop := 0.00000024245 ≤ cum (gen 1 0 ^ 1536) 78600 ∧ cum (gen 1 1 ^ 1536) 78600 ≤ 0.000000242502 ∧
  heavy α β (1 / 11) 0 78600 ≤ 0.0000031402 ∧ heavy α β (1 / 11) 390000000 78600 ≤ 0.0000278
theorem tables : Tables := ⟨low_ge, low_le, heavy_zero, heavy_top⟩
theorem oneChance_of (cr : Crossing lineA lineB) : OneChance := by
  have tb := tables
  have fig : Figures α β 78600 0.00000024245 0.000000242502 (1 / 11) 390000000 0.0000031402 0.0000278 0.00013 0.0016 :=
    ⟨tb.1, tb.2.1, tb.2.2.1, tb.2.2.2, by norm_num, by norm_num, by norm_num⟩
  have := failsFit_of transfer smooth keys pairs (γ := 0.0000273) (by norm_num) fun A k ev ap light =>
    succeeds_of counting placesEq spread products smooth cr filteredMean capped shareMore fig (by norm_num) (by norm_num) (by norm_num) ev ap light
  refine (mean_mono _ fun A _ => mean_mono _ fun k _ => ind_mono fun ⟨p, n⟩ => ⟨p, fun h => n fun G past rho i ok range pass =>
    (h G past rho i ok range pass).trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩).trans (this.trans ?_)
  have e (m : ℕ) : (1 / 2 ^ m : ℝ≥0∞) = .ofReal (1 / 2 ^ m) := (Smoothing.ofReal_half_pow m).symm
  rw [e, e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem exp_fig : Real.exp (-15.9) ≤ 1 / 2 ^ 22 := exp_half (by norm_num)
theorem figure : Figure := fun G hs hn => by
  have := figureWith G (2 ^ 10) (1 / 2 ^ 16) (1.001 / 2 ^ 20) 15.9 hs hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := exp_fig
  refine le_trans (le_of_eq (by norm_num)) (this.trans ?_)
  norm_num at e ⊢; linarith
theorem opens_of_chance (h : OneChance) : Opens := fun G c a s m l n k o ok room ch ne big =>
  opensWith G c a s m l n k _ _ o ok room ch ne big (by norm_num) (by norm_num) h
theorem reaches_of_chance (h : OneChance) : Reaches := fun G c a s m l n k o i ok room ch ne big =>
  reachesWith G c a s m l n k _ _ o i ok room ch ne big (by norm_num) (by norm_num) h
theorem atCaps_of_chance (h : OneChance) : AtCaps := by
  have e := exp_fig
  have := reachesAt_of reachesWith (k := 1024) (p := 1 / 2 ^ 16) (x := 15.9) (η := 1 / 2 ^ 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h (by norm_num at e ⊢; linarith)
  rwa [show 1024 * 1024 = 2 ^ 20 from rfl] at this
end MoulinMajority.Live.Hints
