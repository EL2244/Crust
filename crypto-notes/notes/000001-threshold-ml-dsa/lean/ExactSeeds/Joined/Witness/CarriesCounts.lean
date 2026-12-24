import ExactSeeds.Joined.Statement.Carries
import ExactSeeds.Joined.Witness.SetupCounts
/-! # The coordinator of two batches makes few calls -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Carry
open Classical Finset Function Common Setup
open Shares (Engine)
open Prog (Calls)
open scoped ENNReal

section Calls
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (pk : Online.Key) (x : J.Session) (z : J.Second)
theorem roundsAt_calls (b left r g o) : (x.roundsAt b left r g o).Calls (fun _ => true) (left * (Γ.N + 1) + Γ.N) := by
  induction left generalizing r g o with
  | zero => exact (toAll_calls _ _).map.mono (by simp)
  | succ left ih =>
    exact Calls.bind_le (Calls.call_one _) (fun _ => (toAll_calls _ _).bind fun _ => ih _ _ _) (by rw [Nat.succ_mul]; omega)
theorem batchAt_calls (b) {l : ℕ} (hl : (Prep.Design.program x.y).last ≤ l) :
    (x.batchAt b).Calls (fun _ => true) ((l + 4) * (Γ.N + 1)) :=
  Calls.bind_le (toAll_calls _ _) (fun _ => (Calls.call_one _).bind fun _ => (toAll_calls _ _).bind fun _ =>
    (toAll_calls _ _).bind fun _ => (roundsAt_calls x _ _ _ _ _).map) (by
      have := Nat.mul_le_mul_right (Γ.N + 1) hl
      rw [Nat.add_mul]; omega)
theorem stepsAt_calls (n left u y) : (stepsAt (J := J) H pk n left u y).Calls (fun _ => true) (left * (Γ.N + 1)) := by
  induction left generalizing u y with
  | zero => exact Calls.pure _ _
  | succ left ih =>
    unfold stepsAt
    split
    · exact Calls.pure _ _
    · exact Calls.pure _ _
    · exact Calls.bind_le (toAll_calls _ _) (fun _ => (challenges_calls H pk _ _).bind fun _ => (Calls.call_one _).bind fun _ =>
        ih _ _) (by rw [Nat.succ_mul]; omega)
theorem runAt_calls {t : ℕ} (ht : ∀ one, G.levels one ≤ t) (n m) {r : RunReq Γ.N} (one : r.attempts.length = 1) :
    (runAt (J := J) H pk n m r).Calls (fun _ => true) ((t + 18) * (Γ.N + 1)) := by
  have last (u y) (b) : (stepsAt (J := J) H pk n (8 + r.attempts.length * (G.levels b + 7)) u y).Calls (fun _ => true)
      ((t + 15) * (Γ.N + 1)) :=
    (stepsAt_calls H pk _ _ u y).mono (Nat.mul_le_mul_right _ (by have := ht b; rw [one]; omega))
  refine Calls.bind_le (toAll_calls _ _) (fun _ => Calls.ite (m := 1 + (Γ.N + (t + 15) * (Γ.N + 1))) (Calls.pure _ _)
    ((Calls.call_one _).bind fun _ => ?_)) ?_
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [Nat.add_mul]
    omega
/-- **The coordinator keeps to counts** that are linear in the rounds of the batches and of the runs. -/
theorem signCarried_keeps {l t : ℕ} (h₁ : (Prep.Design.program x.y).last ≤ l) (h₂ : ∀ rid, (Prep.Design.program (z.y rid)).last ≤ l)
    (ht : ∀ one, G.levels one ≤ t) (one : x.y.r.attempts.length = 1) :
    Keeps (x.signCarried H pk z) (flat (2 * (l + t + 24) * (Γ.N + 1))) := by
  refine keeps_flat (Calls.bind_le ((Calls.call_one _).bind fun _ => (toAll_calls _ _).bind fun _ => batchAt_calls x 0 h₁)
    (fun ⟨rid, g⟩ => (runAt_calls H pk ht 0 _ (by simp [Session.request, one])).bind fun ⟨o, v⟩ =>
      Calls.ite (m := Γ.N + (l + 4) * (Γ.N + 1) + (t + 18) * (Γ.N + 1))
        (((toAll_calls _ _).bind fun _ => (batchAt_calls (x.later z rid g) 1 (h₂ rid)).map).bind fun _ =>
          (runAt_calls H pk ht 1 _ rfl).map) (Calls.pure _ _)) ?_)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega
end Calls
end ExactSeeds.Joined.Witness.Carry
