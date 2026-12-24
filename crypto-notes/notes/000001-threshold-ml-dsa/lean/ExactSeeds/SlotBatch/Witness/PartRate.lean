import ExactSeeds.SlotBatch.Statement.Turns
import ExactSeeds.SlotBatch.Witness.PlayedBesideMet
import ExactSeeds.SlotBatch.Proof.Joined.Part
import ExactSeeds.SlotBatch.Proof.Joined.PartBeside
/-! # The rates and the counts of runs on parts of the batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Part
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Prog (Calls)
open Completes (onePass fails rate)
open ExactSeeds.Proof.Gated (fails_nonneg fails_le_one)
open SlotBatch.Witness.Join

/-! ## The rate -/

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
theorem rate_range {m g t : ℕ} (hg : 1 ≤ g) (gm : g ≤ m) (ht : 1 ≤ t) : 0 ≤ rate 0.132 m g t ∧ rate 0.132 m g t + 1 / 2 ^ 60 ≤ 1 := by
  have range (m g) : 0 ≤ fails 0.132 0.196 m g ∧ fails 0.132 0.196 m g ≤ 1 :=
    ⟨fails_nonneg (by norm_num) (by norm_num) m g, fails_le_one (by norm_num) (by norm_num) (by norm_num) m g⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hg.trans gm)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have one : fails 0.132 0.196 (m + 1) (g + 1) ≤ 0.868 := by
    rw [fails]
    nlinarith [(range m g).2, (range m (g + 1)).2]
  have := pow_le_of_le_one (range (m + 1) (g + 1)).1 (range _ _).2 (Nat.ne_zero_of_lt ht)
  have := pow_nonneg (range (m + 1) (g + 1)).1 t
  have : (1 : ℝ) / 2 ^ 60 ≤ 0.132 := by norm_num
  rw [rate]
  constructor <;> linarith
theorem gate_le {A : Mat} {B : ℕ} (r : Further.Regular B A) : 0.195356 + wide B A ≤ 0.196 ∧ (0.196 : ℝ) ≤ 1 := by
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.195356 + 1 / 2 ^ 80 : ℝ) ≤ 0.196 := by norm_num
  rw [Further.Regular] at r
  exact ⟨by linarith, by norm_num⟩
/-- At a matrix that meets the premise, one attempt signs with chance near 0.177 times the share of calm challenges. -/
theorem onePass_ge {H : Bytes → Out} {A : Mat} (r : Further.Regular ((8 + 1) * 1023) A) {mu : Bytes} {s : Pair} (h₁ : size s.1 ≤ 4)
    (h₂ : size s.2 ≤ 4) : 0.177 * Further.calm H (image A s) mu - 1 / 2 ^ 30 ≤ onePass H design ((8 + 1) * 1023) A s mu := by
  have p := (often H A s mu h₁ h₂).2
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 : ℝ) ≤ 1 / 2 ^ 30 := by norm_num
  rw [Further.Regular] at r
  rw [onePass]
  linarith

/-! ## Counts -/

variable (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (m g : ℕ) {l : ℕ} (hl : ∀ one, G.levels one ≤ l)
include hl
theorem sign_calls : (x.signPart H pk m g).Calls (fun _ => true)
    (((Prep.Design.program x.y).last + 16 + m * (l + 7)) * (Γ.N + 1)) := by
  let k := (x.part m g).attempts.length
  have hk : k = m := by simp [k, Session.part]
  have last (u y) (one) : (steps (J := J) H pk (8 + k * (G.levels one + 7)) u y).Calls (fun _ => true)
      ((8 + k * (l + 7)) * (Γ.N + 1)) :=
    (steps_calls H pk _ u y).mono (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := hl one; omega)) _))
  refine Calls.bind_le ((Calls.call_one _).bind fun _ => (toAll_calls _ _).bind fun _ => batch_calls x) (fun _ =>
    (toAll_calls _ _).bind fun _ => Calls.ite (m := 1 + (Γ.N + (8 + k * (l + 7)) * (Γ.N + 1))) (Calls.pure _ _)
      ((Calls.call_one _).bind fun _ => ?_)) ?_
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [Nat.add_mul, hk]
    omega
theorem run_calls (book d) : (x.runPartBeside H C pk m g book d).Calls (fun _ => true) ((10 + m * (l + 7)) * (Γ.N + 1)) := by
  let k := (x.part m g).attempts.length
  have hk : k = m := by simp [k, Session.part]
  have last (u y) (one) : (x.stepsBeside H C pk book (8 + k * (G.levels one + 7)) u y).Calls (fun _ => true)
      ((8 + k * (l + 7)) * (Γ.N + 1)) :=
    (stepsBeside_calls H C pk x book _ u y).mono
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := hl one; omega)) _))
  refine Calls.bind_le (toAll_calls _ _) (fun _ => Calls.ite (m := 1 + (Γ.N + (8 + k * (l + 7)) * (Γ.N + 1))) (Calls.pure _ _)
    ((Calls.call_one _).bind fun _ => ?_)) ?_
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [Nat.add_mul, hk]
    omega
theorem beside_calls (lead salt) {L : ℕ} (hz : ∀ ν z, J.X.parse (x.name ν) = some z → z.prog.Shape J.X ∧ z.prog.last ≤ L) :
    (x.signPartBeside H C pk m g lead salt).Calls (fun _ => true)
      ((L + 6) * ((Γ.N + 1) * stepCalls J) + (10 + m * (l + 7)) * (Γ.N + 1)) :=
  (prepare_calls C x lead salt hz).bind fun p => by
    cases p
    exacts [Calls.pure _ _, run_calls H C pk x m g hl ..]
omit hl in
theorem stepsTurn_calls (book i left u y) : (x.stepsTurn H C pk book i left u y).Calls (fun _ => true) (left * (Γ.N + 1)) := by
  induction left generalizing u y with
  | zero => exact Calls.pure _ _
  | succ left ih =>
    unfold Session.stepsTurn
    split
    · exact Calls.pure _ _
    · exact Calls.pure _ _
    · exact Calls.bind_le (toAll_calls _ _) (fun _ => (challenges_calls H pk _ _).bind fun _ => (Calls.call_one _).bind fun _ =>
        ih _ _) (by rw [Nat.succ_mul]; omega)
theorem runTurn_calls (p book d i) : (x.runTurn H C pk m g p book d i).Calls (fun _ => true) ((10 + m * (l + 7)) * (Γ.N + 1)) := by
  let k := (x.turn m g i).attempts.length
  have hk : k = m := by simp [k, Session.turn]
  have last (u y) (one) : (x.stepsTurn H C pk book i (8 + k * (G.levels one + 7)) u y).Calls (fun _ => true)
      ((8 + k * (l + 7)) * (Γ.N + 1)) :=
    (stepsTurn_calls H C pk x book i _ u y).mono
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := hl one; omega)) _))
  refine Calls.bind_le (toAll_calls _ _) (fun _ => Calls.ite (m := 1 + (Γ.N + (8 + k * (l + 7)) * (Γ.N + 1))) (Calls.pure _ _)
    ((Calls.call_one _).bind fun _ => ?_)) ?_
  · split_ifs
    exacts [(toAll_calls _ _).bind fun _ => last _ _ _, Calls.bind_le (Calls.pure _ 0) (fun _ => last _ _ _) (by omega)]
  · simp only [Nat.add_mul, hk]
    omega
theorem turns_calls (p book d) : ∀ left i, (x.turns H C pk m g p book d left i).Calls (fun _ => true)
    (left * ((10 + m * (l + 7)) * (Γ.N + 1)))
  | 0, _ => trivial
  | left + 1, i => Calls.bind_le (runTurn_calls H C pk x m g hl p book d i) (fun
      | none => turns_calls p book d left _
      | some _ => trivial) (by rw [Nat.succ_mul, add_comm])
theorem inTurn_calls (p t lead salt) {L : ℕ} (hz : ∀ ν z, J.X.parse (x.name ν) = some z → z.prog.Shape J.X ∧ z.prog.last ≤ L) :
    (x.signInTurn H C pk m g p t lead salt).Calls (fun _ => true)
      ((L + 6) * ((Γ.N + 1) * stepCalls J) + t * ((10 + m * (l + 7)) * (Γ.N + 1))) :=
  (prepare_calls C x lead salt hz).bind fun b => by
    cases b
    exacts [Calls.pure _ _, turns_calls H C pk x m g hl ..]
end ExactSeeds.SlotBatch.Joined.Witness.Part
