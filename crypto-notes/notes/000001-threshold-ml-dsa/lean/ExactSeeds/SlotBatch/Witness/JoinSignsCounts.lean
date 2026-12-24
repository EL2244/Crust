import ExactSeeds.SlotBatch.Statement.Completes
import SeedEngine.Proof.Game.MendFew
import Common.Tools.Calls
/-! # The honest coordinator makes few calls -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined Setup
open SlotRuns (Engine)
open Prog (Calls)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
/-- All counts are `m`. -/
def flat (m : ℕ) : Counts := ⟨⟨m, m, m, m, m⟩, m, m, m, m⟩
/-- A program with at most `m` calls in all keeps to these counts. -/
theorem keeps_flat {α : Type} {B : J.Caller α} {m : ℕ} (h : B.Calls (fun _ => true) m) : Keeps B (flat m) := by
  have all (o : J.Calls → Bool) : B.Calls o m := h.of_le fun _ _ => rfl
  exact ⟨all _, all _, all _, all _, by simpa [flat] using SeedEngine.Setting.Few.of_calls (fun _ _ _ => rfl) h ∅, all _, all _, all _, all _⟩

variable (H : Bytes → Out) (pk : Online.Key) (x : J.Session)
theorem toAll_calls (P : Finset G.H) (y : G.H → J.Ask) : (toAll P y).Calls (fun _ => true) Γ.N := by
  refine (Calls.each (a := 1) fun _ => ?_).mono (mul_one _).le
  split_ifs
  exacts [Calls.call_one _, Calls.pure _ 1]
theorem challenges_calls (r : RunReq Γ.N) (v : List Reply) :
    (Protocol.challenges Γ (fun z => (pure (H z) : J.Caller Out)) pk r v).Calls (fun _ => true) 0 := by
  have hash (z : Bytes) : (pure (H z) : J.Caller Out).Calls (fun _ => true) 0 := Calls.pure _ _
  unfold Protocol.challenges
  split
  · exact Calls.bind_le (Calls.digest hash _ _) (fun _ => (Calls.each fun _ => Calls.challengeOf hash _ _).map) (by simp)
  · exact Calls.pure _ _
theorem rounds_calls (left r g o) : (x.rounds left r g o).Calls (fun _ => true) (left * (Γ.N + 1) + Γ.N) := by
  induction left generalizing r g o with
  | zero => exact (toAll_calls _ _).map.mono (by simp)
  | succ left ih =>
    exact Calls.bind_le (Calls.call_one _) (fun _ => (toAll_calls _ _).bind fun _ => ih _ _ _) (by rw [Nat.succ_mul]; omega)
theorem batch_calls : x.batch.Calls (fun _ => true) (((Prep.Design.program x.y).last + 4) * (Γ.N + 1)) :=
  Calls.bind_le (toAll_calls _ _) (fun _ => (Calls.call_one _).bind fun _ => (toAll_calls _ _).bind fun _ =>
    (toAll_calls _ _).bind fun _ => rounds_calls x _ _ _ _) (by rw [Nat.add_mul]; omega)
theorem steps_calls (left u y) : (steps (J := J) H pk left u y).Calls (fun _ => true) (left * (Γ.N + 1)) := by
  induction left generalizing u y with
  | zero => exact Calls.pure _ _
  | succ left ih =>
    unfold steps
    split
    · exact Calls.pure _ _
    · exact Calls.pure _ _
    · exact Calls.bind_le (toAll_calls _ _) (fun _ => (challenges_calls H pk _ _).bind fun _ => (Calls.call_one _).bind fun _ =>
        ih _ _) (by rw [Nat.succ_mul]; omega)
/-- A bound on all calls of the coordinator, where `l` bounds the rounds of levels of a run. -/
def calls (l : ℕ) : ℕ := ((Prep.Design.program x.y).last + 16 + x.y.r.attempts.length * (l + 7)) * (Γ.N + 1)
theorem sign_calls {l : ℕ} (hl : ∀ one, G.levels one ≤ l) : (x.sign H pk).Calls (fun _ => true) (calls x l) := by
  let k := x.request.attempts.length
  have hk : k = x.y.r.attempts.length := by simp [k, Session.request]
  have last (u y) (one) : (steps (J := J) H pk (8 + k * (G.levels one + 7)) u y).Calls (fun _ => true)
      ((8 + k * (l + 7)) * (Γ.N + 1)) :=
    (steps_calls H pk _ u y).mono (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := hl one; omega)) _))
  refine Calls.bind_le ((Calls.call_one _).bind fun _ => (toAll_calls _ _).bind fun _ => batch_calls x) (fun _ =>
    (toAll_calls _ _).bind fun _ => Calls.ite (m := 1 + (Γ.N + (8 + k * (l + 7)) * (Γ.N + 1))) (Calls.pure _ _)
      ((Calls.call_one _).bind fun _ => ?_)) ?_
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [calls, Nat.add_mul, hk]
    omega
/-- **The honest coordinator keeps to counts.** -/
theorem sign_keeps {l : ℕ} (hl : ∀ one, G.levels one ≤ l) : Keeps (x.sign H pk) (flat (calls x l)) :=
  keeps_flat (sign_calls H pk x hl)
end ExactSeeds.SlotBatch.Witness.Join
