import ExactSeeds.Joined.Witness.BesideCounts
import ExactSeeds.Joined.Statement.Turns
/-! # The coordinator of runs on a part of the batch makes few calls -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open Shares (Engine)
open Prog (Calls)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (m g : ℕ)
  (lead : G.H) (salt : J.E.H → J.E.Dg) {l : ℕ} (hl : ∀ one, G.levels one ≤ l)
theorem part_length : (x.part m g).attempts.length = m ∧ (x.part m g).gates.length = g := by simp [Session.part]
theorem turn_length (n) : (x.turn m g n).attempts.length = m ∧ (x.turn m g n).gates.length = g := by simp [Session.turn]
theorem stepsTurn_calls (book n left u y) : (x.stepsTurn H C pk book n left u y).Calls (fun _ => true) (left * (Γ.N + 1)) := by
  induction left generalizing u y with
  | zero => exact Calls.pure _ _
  | succ left ih =>
    unfold Session.stepsTurn
    split
    · exact Calls.pure _ _
    · exact Calls.pure _ _
    · exact Calls.bind_le (toAll_calls _ _) (fun _ => (challenges_calls H pk _ _).bind fun _ => (Calls.call_one _).bind fun _ =>
        ih _ _) (by rw [Nat.succ_mul]; omega)
include hl
theorem signPart_keeps : Keeps (x.signPart H pk m g) (flat (((Prep.Design.program x.y).last + 16 + m * (l + 7)) * (Γ.N + 1))) := by
  have last (u y) (one) : (steps (J := J) H pk (8 + (x.part m g).attempts.length * (G.levels one + 7)) u y).Calls (fun _ => true)
      ((8 + m * (l + 7)) * (Γ.N + 1)) := by
    rw [(part_length x m g).1]
    exact (steps_calls H pk _ u y).mono
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := hl one; omega)) _))
  refine keeps_flat (Calls.bind_le ((Calls.call_one _).bind fun _ => (toAll_calls _ _).bind fun _ => batch_calls x) (fun _ =>
    (toAll_calls _ _).bind fun _ => Calls.ite (m := 1 + (Γ.N + (8 + m * (l + 7)) * (Γ.N + 1))) (Calls.pure _ _)
      ((Calls.call_one _).bind fun _ => ?_)) ?_)
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [Nat.add_mul]
    omega
theorem runPartBeside_calls (book d) :
    (x.runPartBeside H C pk m g book d).Calls (fun _ => true) ((10 + m * (l + 7)) * (Γ.N + 1)) := by
  have last (u y) (one) : (x.stepsBeside H C pk book (8 + (x.part m g).attempts.length * (G.levels one + 7)) u y).Calls (fun _ => true)
      ((8 + m * (l + 7)) * (Γ.N + 1)) := by
    rw [(part_length x m g).1]
    exact (stepsBeside_calls H C pk x book _ u y).mono
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := hl one; omega)) _))
  refine Calls.bind_le (toAll_calls _ _) (fun _ => Calls.ite (m := 1 + (Γ.N + (8 + m * (l + 7)) * (Γ.N + 1))) (Calls.pure _ _)
    ((Calls.call_one _).bind fun _ => ?_)) ?_
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [Nat.add_mul]
    omega
theorem signPartBeside_calls {L : ℕ} (hz : ∀ ν z, J.X.parse (x.name ν) = some z → z.prog.Shape J.X ∧ z.prog.last ≤ L) :
    (x.signPartBeside H C pk m g lead salt).Calls (fun _ => true)
      ((L + 6) * ((Γ.N + 1) * stepCalls J) + (10 + m * (l + 7)) * (Γ.N + 1)) :=
  (prepare_calls C x lead salt hz).bind fun p => by
    cases p
    exacts [Calls.pure _ _, runPartBeside_calls H C pk x m g hl ..]
theorem runTurn_calls (book d n) :
    (x.runTurn H C pk m g book d n).Calls (fun _ => true) ((10 + m * (l + 7)) * (Γ.N + 1)) := by
  have last (u y) (one) : (x.stepsTurn H C pk book n (8 + (x.turn m g n).attempts.length * (G.levels one + 7)) u y).Calls (fun _ => true)
      ((8 + m * (l + 7)) * (Γ.N + 1)) := by
    rw [(turn_length x m g n).1]
    exact (stepsTurn_calls H C pk x book n _ u y).mono
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := hl one; omega)) _))
  refine Calls.bind_le (toAll_calls _ _) (fun _ => Calls.ite (m := 1 + (Γ.N + (8 + m * (l + 7)) * (Γ.N + 1))) (Calls.pure _ _)
    ((Calls.call_one _).bind fun _ => ?_)) ?_
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [Nat.add_mul]
    omega
omit hl in
/-- Runs in turn make the calls of each run. -/
theorem turns_calls {o : J.Calls → Bool} {c : ℕ} (book d) (each : ∀ n, (x.runTurn H C pk m g book d n).Calls o c) :
    ∀ left n, (x.turns H C pk m g book d left n).Calls o (left * c)
  | 0, _ => Calls.pure _ _
  | left + 1, n => Calls.bind_le (b := left * c) (each n) (fun
      | none => turns_calls book d each left (n + 1)
      | some _ => Calls.pure _ _) (by rw [Nat.succ_mul]; omega)
theorem signInTurn_calls {L : ℕ} (t) (hz : ∀ ν z, J.X.parse (x.name ν) = some z → z.prog.Shape J.X ∧ z.prog.last ≤ L) :
    (x.signInTurn H C pk m g t lead salt).Calls (fun _ => true)
      ((L + 6) * ((Γ.N + 1) * stepCalls J) + t * ((10 + m * (l + 7)) * (Γ.N + 1))) :=
  (prepare_calls C x lead salt hz).bind fun p => by
    cases p
    exacts [Calls.pure _ _, turns_calls H C pk x m g _ _ (fun _ => runTurn_calls H C pk x m g hl ..) ..]
end ExactSeeds.Joined.Witness
