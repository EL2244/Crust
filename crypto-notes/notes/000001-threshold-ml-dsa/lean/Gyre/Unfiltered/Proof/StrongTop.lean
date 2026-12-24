import Gyre.Unfiltered.Proof.Mass
import Gyre.Unfiltered.Proof.StrongKey
import Gyre.Unfiltered.Proof.StrongKeyEq
import Gyre.Unfiltered.Proof.StrongTopCalls
import Gyre.Unfiltered.Proof.StrongTopEnd
import Gyre.Unfiltered.Proof.Top
open Gyre.Unfiltered Common.Coin

noncomputable section
attribute [local irreducible] unif setup game gameListing playListing
namespace Gyre.Unfiltered.StrongTop
open Classical Finset Gyre.Unfiltered.Top
open scoped ENNReal

theorem game_le (ahead : StrongAhead) (met : StrongMet) {𝒜 : Attacker} {qH N : ℕ}
    (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) (A : Mat) {m : ℝ≥0∞} (hm : MassLe A m) :
    prob (gameListing 𝒜 A (fun s1 t => realFin A t s1) false (winsStrongly A)) (fun _ => none) ≤
    prob (gameListing 𝒜 A (fun s1 t => drawFree A s1 (t - A.app s1) 0 (fun _ => none) fun _ => False) false
      (winsStrongly A)) (fun _ => none) + N * (qH + 3 * N + 4) * m := by
  rw [gameListingEq, gameListingEq]
  refine prob_noAsk_le (NoAsk.unif _) fun rho => prob_noAsk_le (NoAsk.setup A) fun r => ?_
  cases r.2 with
  | none => exact le_self_add
  | some key => exact (ahead ..).trans_le (met _ A rho key.2 key.1 qH N m (hc ..) hm)

theorem prob_strong_le (ahead : StrongAhead) (met : StrongMet) {𝒜 : Attacker} {qH N : ℕ}
    (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) :
    prob (strong 𝒜) (fun _ => none) ≤
      prob (keyedListing 𝒜 fun _ => False) (fun _ => none) + N * (qH + 3 * N + 4) * 2⁻¹ ^ 1023 := by
  obtain ⟨mass, hmass, hmean⟩ := entropy kernelMean
  unfold strong keyedListing
  rw [prob_unif_bind, prob_unif_bind]
  exact mean_le _ (fun A => game_le ahead met hc A (hmass A)) hmean

theorem strong_le (ahead : StrongAhead) (met : StrongMet) {𝒜 : Attacker} {qH N : ℕ}
    (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) :
    Pr (strong 𝒜) ≤ Pr (keyedListing 𝒜 (· < 0)) + N * (qH + 3 * N + 4) / 2 ^ 1023 := by
  have : (fun j : ℕ => j < 0) = fun _ => False := funext fun j => propext (iff_false_intro (Nat.not_lt_zero j))
  rw [this]
  exact toReal_le (prob_le_one ..) (prob_strong_le ahead met hc)

theorem chain_le {g a : ℕ → ℝ} {c : ℝ} (h : ∀ τ, g τ ≤ g (τ + 1) + a τ + c) (n : ℕ) :
    g 0 ≤ g n + ∑ τ ∈ range n, a τ + n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith [h n]

end Gyre.Unfiltered.StrongTop

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Top Gyre.Unfiltered.StrongTop
attribute [local irreducible] toSis'

theorem strongTop : StrongAhead → StrongMet → StrongMask → StrongAll → StrongSplit → StronglyUnforgeable := by
  intro ahead met mask all split 𝒜 qH N hc
  have hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N := hc
  refine ⟨?_, strongCalls 𝒜 qH N hc⟩
  have h1 := strong_le ahead met hc
  have h2 := chain_le (g := fun τ => Pr (keyedListing 𝒜 (· < τ))) (fun τ => mask 𝒜 qH N τ hc) N
  have h3 := all 𝒜 qH N hc
  have h4 := split 𝒜 qH N hc
  have h5 := strongKey 𝒜
  have h6 := sample_le (box 5 (-4) 8) (box 6 (-4) 8) (toKey' 𝒜)
  have h7 := strongEnd 𝒜
  beta_reduce at h2
  rw [h3, ← mul_div_assoc] at h2
  rw [h5] at h4
  generalize (N * (qH + 3 * N + 4) / 2 ^ 1023 : ℝ) = c1 at h1 ⊢
  generalize (N * (qH + 3 * N + 4) / 2 ^ 6144 : ℝ) = c3 at h2 ⊢
  generalize ((qH + 3 * N + 4) ^ 2 / 2 ^ 512 : ℝ) = c2 at h4 ⊢
  linarith

end Gyre.Unfiltered
