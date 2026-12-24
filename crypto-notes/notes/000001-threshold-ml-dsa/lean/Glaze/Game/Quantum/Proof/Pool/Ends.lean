import Glaze.Game.Quantum.Proof.Pool.ClerkCounts
import Glaze.Game.Proof.Pool.Most
import Glaze.Game.Proof.Pool.Unready
/-! # The pool against quantum calls: the classical hops around the clerk -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open Finset hiding image
open Sess (Costs)
open Hybrid Hybrid.Count
variable {Γ : Setting} {α : Type}
namespace Clerked

theorem paid_iff {Q : Type} {R : Q → Type} {c : Q → ℕ} {p : Prog Q R α} {n : ℕ} : Paid c p n ↔ Costs c p n := by
  induction p generalizing n with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
/-- The caller pays for masks, for the oracles of the pool and for moves alone. -/
theorem caller_paid (row : Γ.ρ ∈ rows) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) {A : Adversary (scheme₂ Γ) (Forgery (types Γ))} {m : ℕ}
    (hA : ∀ x, Costs (rate 0 1 1 (2 ^ 10)) (A x) m) : Paid cost (caller C Qa Qs Qr A) m := by
  obtain ⟨hN, hK⟩ := rows_le row
  refine map (serve (c := topCost) (fun x T => ?_) (free (draw _) fun a => free (draw _) fun d => ?_) _)
  · rcases x with x | x
    · exact map (one _ le_rfl)
    · rw [keeps]; split; exacts [trivial, map (draw _)]
  refine free (loop_free fun _ => loop_free fun _ => mid_paid _ le_rfl) fun K => rest (serve (fun x g => ?_) (paid_iff.2 (hA _)) _) fun r => ?_
  · rcases x with (y | z | z) | _ | _ | _
    · exact map (hash_paid _)
    · cases z <;> exact map (mid_paid _ le_rfl)
    · exact map (mid_paid _ le_rfl)
    all_goals exact calling_paid C hN hK ..
  · exact via oracles_paid (rest (rest (accepted (a := 0) (fun _ => one _ le_rfl) ..) fun _ => trivial) fun _ => trivial)
/-- The hops after the one on pair keys, for an adversary with any finite count of calls. -/
theorem hops {C : Finset (Party Γ.ρ)} {n : Numbers} {q Qr : ℕ} {A} (row : Γ.ρ ∈ rows) (few : #C < Γ.ρ.T)
    (cnt : Counted₂ { n with q } A) (paid : Paid cost (caller C n.Qa n.Qs Qr A) (n.q + 2 ^ 10 * n.qM)) :
    Hybrid.odds (run C n.Qa Qr true false false (caller C n.Qa n.Qs Qr A)) (·.1.1.1) ≤
      advantage n C (realize C n.Qa n.Qs Qr A) + poolLoss n Qr Γ.ρ.N := by
  have a₁₁ : _ ≤ advantage n C _ := Hybrid.simulated Γ C { n with q } Qr A row few cnt
  have a₄ := Hybrid.tossed Γ C n.Qa Qr _ _ row few paid
  have a₅ := Hybrid.split Γ C n.Qa Qr _ _ row few paid fun e => e.1.1 ∨ e.2.2.early ∨ e.2.2.reused
  have a₆ := Hybrid.clash Γ C n.Qa Qr _ _ row few paid
  have a₇ := Hybrid.reused Γ C n.Qa Qr _ _ row few paid
  have a₈ := Hybrid.total Γ C n.Qa Qr _ _ row few paid
  have a₉ := Hybrid.early Γ C n.Qa Qr _ _ row few paid
  have a₁₀ := Hybrid.unready Γ C n.Qa Qr _ _ row few paid
  set p := run C n.Qa Qr true true true (caller C n.Qa n.Qs Qr A)
  have b₁ := odds_or p (E := fun e => e.1.1.1 ∨ e.2.2.2.early ∨ e.2.2.2.reused) (A := fun e => e.1.1.1 ∧ ¬ e.Bad) (B := End.Bad)
    fun e h => by unfold End.Bad; tauto
  have b₂ := odds_or p (E := End.Bad) (A := (·.1.1.2.clash)) fun e h => h
  have b₃ := odds_or p (A := (·.2.2.2.early)) (B := fun e => e.2.2.2.reused ∨ e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₄ := odds_or p (A := (·.2.2.2.reused)) (B := fun e => e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₅ := odds_or p (A := (·.2.2.2.total)) (B := (·.2.2.2.unready)) fun e h => h
  have seven : (7 : ℝ) ≤ Γ.ρ.N := by exact_mod_cast rows_seven row
  have pairs : (0 : ℝ) ≤ Γ.ρ.N.choose 2 := Nat.cast_nonneg _
  have eq : calls Γ.ρ.N n.Qa (n.q + 2 ^ 10 * n.qM) = n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by
    unfold Hybrid.calls; push_cast; ring
  simp only [eq] at a₆ a₇ a₉ a₁₀
  unfold poolLoss
  have pos : (0 : ℝ) ≤ n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by positivity
  generalize (n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 : ℝ) = Q at *
  have u : (0 : ℝ) ≤ Q / 2 ^ 256 := by positivity
  simp only [mul_div_assoc] at *
  generalize Q / 2 ^ 256 = x at *
  generalize Q ^ 2 / 2 ^ 513 = y at *
  nlinarith [mul_le_mul_of_nonneg_right seven u, mul_nonneg pairs u]
end Clerked
open Clerked

theorem ends : Ends := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row few cnt B
  have hN := (rows_le row).1
  refine hops (n := { n with q := 2 ^ 25 * (M + 1), qM := M }) row few (fun x => ⟨Costs.calls (Costs.of_le (fun y => ?_)
    (costs_plays hN cnt _ 1 1 1 0 x)), Costs.calls (Costs.of_le (fun y => ?_) ((costs_moves hN cnt _ 0 0 1 x).mono (by simp)))⟩)
    (caller_paid row _ _ _ _ fun x => (costs_moves hN cnt _ 1 1 _ x).mono (by dsimp only; omega))
  all_goals
    rcases y with (_ | z | _) | _ | _ | _
    any_goals exact le_rfl
    cases z <;> exact le_rfl

end Glaze.Game.Quantum.Pool
