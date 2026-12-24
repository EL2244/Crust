import Ml87.Glaze.Centred.JointTest.Proof.ViewRules
import Ml87.Glaze.Centred.JointTest.Proof.Watch
-- A copy of `Glaze.Centred.JointTest.Proof.RealFail` at the constants of ML-DSA-87.
/-! # A signer rarely fails to prove its score -/
noncomputable section
namespace JointTest.Test.View
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Proof Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {n : Figures} {κ : T.Known} {k : Key} {ball : Dig → Out}

theorem rest_new (i) (A : T.Team) : rest κ k i ({ team := A } : T.View) = 1 :=
  prod_eq_one fun _ _ => by split_ifs <;> rfl
theorem pick_le (meets : T.Meets good n) (hk : good κ k) {ε : ℝ} (fails : ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
      (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal n.k * inside w * φ tw c) ∧
      mean (T.toss A) (fun ω => φ (T.twist A ω) c) ≤ .ofReal ε) (u : Prog T.Act Act.Full Unit) :
    mean (lawWith (T.realUnit κ k ball) u none) (fun r => ind (∃ z, r.2 = some z ∧ z.FailedAtPick)) ≤ .ofReal (n.k ^ 2 * ε) := by
  choose φ hφ using fails
  have k0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  let K : ℝ≥0∞ := .ofReal n.k
  let g (A : T.Team) (ω : T.Toss) (o : Option Chal) : ℝ≥0∞ := K * o.elim 0 (φ A (T.twist A ω))
  let G (A : T.Team) (t : Option (T.Entries × T.Toss)) (c : Option (Option Chal × Prop)) : ℝ≥0∞ :=
    t.elim (K * (K * .ofReal ε)) fun t => c.elim (K * mean (T.picks k ball A) fun p => g A t.2 (p.1.map (·.2))) fun c => g A t.2 c.1
  have cover (v : T.View) (h : v.Ok k ball) (hs : v.shown = none) (hi : T.watched v.team ∈ T.crew v.team) :
      v.real κ k (fun s => ind s.FailedAtPick) ≤ pre κ k (T.watched v.team) (G v.team) v := by
    refine cover_of h hs hi (fun tw => ∃ e ω c b, v.tossed = some (e, ω) ∧ v.closed = some (some c, b) ∧
      v.scored (T.watched v.team) = some c ∧ tw = T.twist v.team ω) ?_ ?_
    · rintro s hs ⟨e, ω, c, b, d, m, a1, a2, a3, a4, a5⟩
      rw [← hs]
      refine ⟨m, a5, fun t ht => ⟨e, ω, c, b, a1, a2, a4, ?_⟩⟩
      rw [a3] at ht; cases ht; rfl
    · rintro tw c w hc ⟨e, ω, c', b, a1, a2, a3, rfl⟩
      rw [hc] at a3; cases a3
      refine ((hφ _ c (h.fit c b a2)).1 _ w).trans_eq ?_
      rw [a1, a2, mul_comm K, mul_assoc]; rfl
  refine ends_view (fun v => if T.watched v.team ∈ T.crew v.team then watch κ k (T.watched v.team) (·.FailedAtPick) (G v.team) v else 0)
    (·.FailedAtPick) (fun A => ?_) (fun v h => ?_) (fun v x h hx => ?_) u
  · split_ifs
    · rw [watch, if_pos rfl, pre, rest_new, pow_two, mul_assoc n.k, ENNReal.ofReal_mul k0, ENNReal.ofReal_mul k0]
      simp only [tossMass, values, G, K, Option.elim, if_true, one_mul, le_refl]
    · exact zero_le
  · split_ifs with hi
    · rw [watch]
      split_ifs with hs
      exacts [cover v h hs hi, le_rfl]
    · refine (real_mono (g' := fun _ => 0) fun l b => (ind_neg ?_).le).trans (v.real_weighs κ k).zero.le
      rintro ⟨e, ω, c, b, d, m, -, -, a, -⟩
      exact Option.some_ne_none _ (a.symm.trans (dif_neg hi))
  · split_ifs with hi
    · refine le_trans (after_mono fun s _ => ?_) (watch_fall meets hk h hx (fun w hw hs ht => ?_) (fun _ _ _ => Iff.rfl) ?_
        (fun _ a => a) (fun e => ?_) fun t shift b ρ hρ => ?_)
      · simp only [move_team, if_pos hi, le_refl]
      · rw [← ht] at hi ⊢; exact cover w hw hs hi
      · rintro s t hs ⟨e, ω, c, b, d, m, -, a, -⟩
        exact absurd (a.symm.trans hs) (Option.some_ne_none _)
      · change mean (T.toss v.team) (fun ω => K * mean (T.picks k ball v.team) fun p => K * _) ≤ K * (K * _)
        rw [mean_mul, mean_comm]
        refine mul_le_mul_right (mean_le _ fun p hp => ?_) _
        rw [mean_mul]
        refine mul_le_mul_right ?_ _
        cases a : p.1 with
        | none => exact mean_le _ fun _ _ => zero_le
        | some c => exact (hφ _ c.2 (picks_fit k ball hp a)).2
      · change _ ≤ K * mean _ _
        rw [mean_picks k ball shift]
        simp only [← ENNReal.tsum_mul_left, ← mul_assoc]
        exact ENNReal.tsum_le_tsum fun w => ENNReal.tsum_le_tsum fun y => mul_le_mul_left (mul_le_mul_left (hρ w) _) _
    · refine (after_mono (G := fun _ _ => 0) fun s _ => ?_).trans (by simp [after])
      simp only [move_team, if_neg hi, le_refl]
end JointTest.Test.View
