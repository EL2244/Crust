import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftSessionsPlain
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftSessionsRare
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftSessions` at the constants of ML-DSA-87.
/-! # Sessions reduce to the game on attempts, under a shifted key -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Sess
open Finset hiding image
open scoped ENNReal
namespace Waiting
variable {Γ : Setting} (U : PieceSet Γ.ρ) (n : Numbers) (pass : Deal Γ.ρ → Prop) (A : Shifter (scheme Γ) (Forgery (types Γ)))
  (j : Party Γ.ρ) (g : Bytes → Out)

/-- Before the shift the adversary sees neither the piece of `U` nor a key of two hidden parties. -/
theorem early_open (a d) (K K' : PairKeys Γ.ρ) : early U.1 U.1 (a, d, mixed U K K') = early U.1 U.1 (a, (Γ.test U n.Z).seen d, K) := by
  have e (d : Deal Γ.ρ) (K : PairKeys Γ.ρ) : early U.1 U.1 (a, d, K) =
      (a, (given₀ U 0 d K).1.2, fun i => ((given₀ U 0 d K).2 i).map fun s => (s.2.2.key, s.2.2.pair)) :=
    Prod.ext rfl (Prod.ext rfl (funext fun i => by simp only [early, given₀]; by_cases h : i ∈ U.1 <;> simp only [h, if_true, if_false] <;> rfl))
  rw [e, e, given_open U n.Z]
/-- A bound at the shift, for each draw, bounds the real run by a mean over the simulator's table. -/
theorem left_le (sized : Γ.Δ.OnRows) (E : Public → Result Γ × LeftSt Γ → Prop)
    (go : Rho × Mat → Deal Γ.ρ → PairKeys Γ.ρ → PairKeys Γ.ρ → Pair → Adversary (scheme Γ) (Forgery (types Γ)) → Sess.Table Γ → ℝ≥0∞)
    (c : PairKeys Γ.ρ → PairKeys Γ.ρ → ℝ≥0∞) (h : ∀ a d K K' w B u, Before U n.Z j g n.counts K K' u →
      mean (leftFrom U n j g B (shift d w) a (mixed U K K') u) (fun r => ind (E (keyOf (shift d w) a).pub r ∧ pass d)) ≤
        go a d K K' w B u.2 + c K K') :
    leftLate U n pass A j g E ≤ mean (Common.unif (Rho × Mat)) fun a => mean (deal Γ.ρ) fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
      mean (Common.unif (PairKeys Γ.ρ)) fun K' =>
        prize (tabled g) (go a d K K') (A (early U.1 U.1 (a, (Γ.test U n.Z).seen d, K))) (fun _ => none) + c K K' := by
  simp only [leftLate, drawing, mean_bind', mean_pure']
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => ?_
  rw [mean_mixed U]
  refine mean_mono _ fun K _ => mean_mono _ fun K' _ => ?_
  rw [early_open U n]
  exact prize_le Prod.snd (under_snd U _ _) (before_step U n.Z j g n.counts K K' (rows_T sized)) (h a d K K') _
    (before_start U n.Z j g n.counts K K')
end Waiting
open Waiting

/-- **Sessions reduce to the game on attempts.** -/
theorem sessionsLate : SessionsLate := by
  intro Γ pass n C U j A fit _ cnt B T
  have ch (e) : Costs (lateWeight (2 ^ 16)) (B e) n.calls := costs_fill' fit.row fit.sized cnt C e
  have w : cleanLate U n pass B ≤ Pr (forgingLate U j n B pass) + 0 := clean_le U n pass B j le_rfl fun g => by
    rw [Waiting.fixed_forging, ENNReal.ofReal_zero, add_zero]
    refine (left_le U n pass B j g fit.sized _ (fun a d K _ w B t => mean (plainFrom U j g K (shift d w) a n B t) fun r =>
      ind (CoreWin U g (keyOf (shift d w) a).pub r.1.1 r.2.2.1 ∧ pass d)) (fun _ _ => 0) fun a d K K' w B u hu => ?_).trans
      (by simp only [add_zero, mean_const]; rfl)
    exact (middle_from U j g K K' _ a n B fit.sized hu _).1.trans ((late_from U j g K _ a n B _ fun r c =>
      ind (CoreWin U g (keyOf (shift d w) a).pub r.1 c ∧ pass d)).le.trans le_self_add)
  have f (l) : stoppedLate U n pass B (.fail l) ≤ Pr (failingLate U l n B pass) + 0 := Waiting.stopped_le U n pass B l le_rfl _ fun g => by
    rw [fixed_failing, ENNReal.ofReal_zero, add_zero]
    refine (left_le U n pass B l g fit.sized _ (fun a d K _ w B t => mean (plainFrom U l g K (shift d w) a n B t) fun r =>
      ind (Failed r.2.2.1 ∧ pass d)) (fun _ _ => 0) fun a d K K' w B u hu => ?_).trans (by simp only [add_zero, mean_const]; rfl)
    exact (middle_from U l g K K' _ a n B fit.sized hu _).2.1.trans ((late_from U l g K _ a n B _ fun _ c =>
      ind (Failed c ∧ pass d)).le.trans le_self_add)
  have h : stoppedLate U n pass B .hit ≤ Pr (pure False) + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 :=
    Waiting.stopped_le U n pass B j (by positivity) _ fun g => by
      refine le_trans ((left_le U n pass B j g fit.sized _ (fun a d K K' w B t => mean (nowFrom U j g K (shift d w) a n B t) fun r =>
        ind (Hit U n.Z K' r.2)) (fun K K' => ind ¬ Lone U (mixed U K K'))
        fun a d K K' w B u hu => (middle_from U j g K K' _ a n B fit.sized hu _).2.2).trans ?_) le_add_self
      exact mean_le _ fun a _ => mean_le _ fun d _ => mean_le _ fun K _ => hidden_late U j g K d a n fit.row fit.sized (ch _)
  have z : Pr (pure False) = 0 := by
    show ((PMF.pure False : PMF Prop) True).toReal = 0
    simp
  have s := split_late U n pass B
  have c := collides_late U n pass B fit.row fit.sized ch
  have o := long_late U n pass B fit ch
  have sum := sum_le_sum fun l (_ : l ∈ U.1ᶜ) => f l
  simp only [add_zero, ← failed_eq] at sum
  rw [add_zero, ← forgery_eq] at w
  rw [z] at h
  linarith

end Glaze.Game.Generated
