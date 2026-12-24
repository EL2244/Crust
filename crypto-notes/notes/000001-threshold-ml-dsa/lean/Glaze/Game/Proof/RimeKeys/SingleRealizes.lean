import Glaze.Game.Proof.RimeKeys.SinglePlan
import Glaze.Game.Proof.Generated.ShiftRealizes
/-! # The pool realizes the check -/
noncomputable section
namespace Glaze.Game.Generated.Pooled.On
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Hybrid Generated.On
variable {Γ : Setting} (δ : PMF (Deal Γ.ρ)) (pass : Deal Γ.ρ → Prop) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)

section
open Hybrid.Count
variable (A : Shifter (scheme₂ Γ) (Forgery (types Γ)))
def callerOn : Prog (Mid Γ) Mid.Ans Prop := aside (fun _ => Common.unif Out) do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample δ
  let K ← each _ fun i => each _ fun l => mid (.key i l)
  playingLate pass C Qa Qs Qr A (a, d, K)
variable {A} in
theorem costs_on {q m : ℕ} (row : Γ.ρ ∈ rows) (cnt : Moving q m A) : Paid cost (callerOn δ pass C Qa Qs Qr A) (q + 2 ^ 10 * m) := by
  obtain ⟨hN, hK⟩ := rows_le row
  refine map (serve (c := topCost) (fun x T => ?_) (free (draw _) fun a => free (draw _) fun d => ?_) _)
  · rcases x with x | x
    · exact map (one _ le_rfl)
    · rw [keeps]; split; exacts [trivial, map (draw _)]
  refine free (loop_free fun _ => loop_free fun _ => mid_paid _ le_rfl) fun K => rest ?_ fun r => ?_
  · exact (serve (calling_late_paid C Qa Qs Qr hN hK _) (two 1 (2 ^ 10) (cnt _).1 (cnt _).2) _).mono (by omega)
  · exact elim trivial fun g => rest
      (via oracles_paid (rest (rest (accepted (a := 0) (fun _ => one _ le_rfl) ..) fun _ => trivial) fun _ => trivial)) fun _ => trivial
end
section
open Hybrid.Lay
theorem layered_on (n : Numbers) (A) : on₂ δ pass C n Qr A ≤
    Hybrid.odds (run C n.Qa Qr false false false (callerOn δ pass C n.Qa n.Qs Qr A)) (·.1.1.1) := by
  have env : (world₂ Γ).env = Env.random Lay.laws :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  have e : on₂ δ pass C n Qr A = (Env.random Lay.laws).Pr (lateOn δ (model₂ Γ n.Qa n.Qs Qr) C begun₂ ((model₂ Γ n.Qa n.Qs Qr).unapproved 0) pass A) :=
    congrArg (fun E : Env _ (Hashes₂ Γ) => E.Pr _) env
  rw [e, Hybrid.odds, Env.pr_eq_mean, mean_run]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_
  simp only [callerOn, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq, lateOn, drawing, Env.random, mean_pure,
    mean_bind', mean_pure']
  refine le_of_le_of_eq (mean_mono _ fun a _ => le_of_le_of_eq ?_ (mean_comm ..)) (mean_comm ..)
  exact mean_mono _ fun d _ => mean_mono _ fun K _ => (sim_playing_late A a d K).event fun _ _ e => e ▸ id

end
theorem simulated_on (n : Numbers) (A) (row : Γ.ρ ∈ rows) (few : #C < Γ.ρ.T) :
    Hybrid.odds (run C n.Qa Qr true true true (callerOn δ pass C n.Qa n.Qs Qr A)) (fun e => e.1.1.1 ∧ ¬ e.Bad) ≤
      on₁ δ pass C n (realize' C n Qr A) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_le_of_eq ?_ (law_world
    (lateOn δ (model Γ n.Qa n.Qs) C begun₁ ((model Γ n.Qa n.Qs).unapproved 0) pass (realize' C n Qr A))).symm)
  rw [mean_run]
  simp only [callerOn, aside, mean_lawWith_map, mean_lawWith_serve, under_keeps_top, mean_lawWith_sample_seq, lateOn, drawing,
    mean_bind', mean_pure']
  rw [mean_comm]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun d _ => mean_mono _ fun K _ => ?_
  rw [lawWith_seq, lawWith_each_fixed fun i => lawWith_each_fixed fun l => top_key C n.Qa Qr i l _, PMF.pure_bind]
  simp only [KeySt.pair, playing_keys]
  simp only [playingLate, realize', mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_map]
  have key := coupled_run (h := leftLate C n.Qa n.Qs Qr (a, d, K)) (Bad := fun s => s.2.Bad)
    (under_keeps (P := Below.Bad) (top_stays C n.Qa Qr)) (follows_late n.Qa n.Qs Qr row few) (A (early C (a, d, K)))
    (.early (σ := fresh C (0, fun _ => none) {}) (start_rel C a (shift d 0) K) rfl)
  simp only [Coupled, one_mul, add_zero] at key
  refine key _ _ (fun _ => mean_le _ fun _ _ => ind_le_one _) ?_
  rintro ⟨f, s⟩ ⟨f', t⟩ (bad | ⟨rfl, rel⟩)
  · exact (mean_le _ fun r hr => (ind_neg fun h => h.2 (lawWith_inv (top_stays C n.Qa Qr) _ bad r hr)).le).trans zero_le
  rcases rel with _ | @⟨y, b, z, σ, c, T, rel⟩
  · exact (mean_le _ fun r hr => (ind_neg fun h => by rw [mem_lawWith_pure.1 hr] at h; exact h.1).le).trans zero_le
  simp only [judged, Option.elim_some, mean_lawWith_seq, mean_lawWith_pure]
  by_cases ok : pass d
  · simp only [ok, and_true]
    exact (mean_mono _ fun r _ => ind_mono fun h => h.1).trans (verdict_follows C n.Qa n.Qs Qr _ f rel _)
  · exact (mean_le _ fun r _ => (ind_neg fun h => ok h.1.2).le).trans zero_le

theorem realizes (n : Numbers) (A) (row : Γ.ρ ∈ rows) (few : #C < Γ.ρ.T) (cnt : Moving n.q n.qM A) :
    on₂ δ pass C n Qr A ≤ on₁ δ pass C n (realize' C n Qr A) + poolLoss n Qr Γ.ρ.N := by
  have paid := costs_on δ pass C n.Qa n.Qs Qr row cnt
  have a₁ := layered_on δ pass C Qr n A
  have a₁₁ := simulated_on δ pass C Qr n A row few
  have a₃ := privatePads Γ C n.Qa Qr _ _ row few paid
  have a₄ := Hybrid.tossed Γ C n.Qa Qr _ _ row few paid
  have a₅ := split Γ C n.Qa Qr _ _ row few paid fun e => e.1.1 ∨ e.2.2.early ∨ e.2.2.reused
  have a₆ := clash Γ C n.Qa Qr _ _ row few paid
  have a₇ := reused Γ C n.Qa Qr _ _ row few paid
  have a₈ := Hybrid.total Γ C n.Qa Qr _ _ row few paid
  have a₉ := Hybrid.early Γ C n.Qa Qr _ _ row few paid
  have a₁₀ := unready Γ C n.Qa Qr _ _ row few paid
  set p := run C n.Qa Qr true true true (callerOn δ pass C n.Qa n.Qs Qr A)
  have b₁ := odds_or p (E := fun e => e.1.1.1 ∨ e.2.2.2.early ∨ e.2.2.2.reused) (A := fun e => e.1.1.1 ∧ ¬ e.Bad) (B := End.Bad)
    fun e h => by unfold End.Bad; tauto
  have b₂ := odds_or p (E := End.Bad) (A := (·.1.1.2.clash)) fun e h => h
  have b₃ := odds_or p (A := (·.2.2.2.early)) (B := fun e => e.2.2.2.reused ∨ e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₄ := odds_or p (A := (·.2.2.2.reused)) (B := fun e => e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₅ := odds_or p (A := (·.2.2.2.total)) (B := (·.2.2.2.unready)) fun e h => h
  have seven : (7 : ℝ) ≤ Γ.ρ.N := by exact_mod_cast rows_seven row
  have eq : Hybrid.calls Γ.ρ.N n.Qa (n.q + 2 ^ 10 * n.qM) = n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by
    unfold Hybrid.calls; push_cast; ring
  simp only [eq] at a₃ a₆ a₇ a₉ a₁₀
  unfold poolLoss
  have pos : (0 : ℝ) ≤ n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by positivity
  generalize (n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 : ℝ) = Q at *
  have u : (0 : ℝ) ≤ Q / 2 ^ 256 := by positivity
  simp only [mul_div_assoc] at *
  generalize Q / 2 ^ 256 = x at *
  generalize Q ^ 2 / 2 ^ 513 = y at *
  nlinarith [mul_le_mul_of_nonneg_right seven u]

end Glaze.Game.Generated.Pooled.On
