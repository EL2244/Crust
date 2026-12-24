import ExactSeeds.SlotBatch.Witness.JoinSignsCounts
import ExactSeeds.SlotBatch.Proof.Joined.BesideShape
import SeedEngine.Proof.HonestIdeal
/-! # The coordinator beside corrupt parties makes few calls -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Prog (Calls)
open SlotBatch.Witness.Join (flat keeps_flat toAll_calls challenges_calls)
open SeedEngine.Proof.Honest (advance_calls send_calls)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session)
  (lead : G.H) (salt : J.E.H → J.E.Dg)
variable (J) in
/-- A bound on the calls of the oracle in one step of a batch. -/
def stepCalls : ℕ := 2 + Fintype.card J.E.H * SeedEngine.parts J.E.deep
theorem hashing_calls {α : Type} {p : Prog J.E.Hash _ α} {m : ℕ} (h : p.Calls (fun _ => true) m) :
    (hashing p).Calls (fun _ => true) m := (Calls.via (k := 1) (fun _ => Calls.call_one _) h).mono (one_mul _).le
theorem sendAll_calls {z : J.E.Request} (sh : z.prog.Shape J.X) (v y) :
    (x.sendAll C z v y).Calls (fun _ => true) (Γ.N * stepCalls J) :=
  Calls.each fun j => .ite (.ite (.map (hashing_calls ((send_calls (L := live z v) sh ..).mono
    ((Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨J.holder j⟩)).trans (Nat.le_add_left ..)))))
    (.map ((Calls.call_one _).mono (by unfold stepCalls; omega)))) (Calls.pure _ _)
theorem roundsBeside_calls {z : J.E.Request} (sh : z.prog.Shape J.X) (left v o) :
    (x.roundsBeside C lead z left v o).Calls (fun _ => true) (left * ((Γ.N + 1) * stepCalls J) + Γ.N) := by
  induction left generalizing v o with
  | zero => exact (toAll_calls _ _).map.mono (by simp)
  | succ left ih =>
    refine Calls.bind_le (b := Γ.N * stepCalls J + (left * ((Γ.N + 1) * stepCalls J) + Γ.N))
      (hashing_calls (advance_calls sh ..)) (fun w => ?_) (by rw [← stepCalls, Nat.succ_mul, Nat.succ_mul]; omega)
    cases w
    exacts [Calls.pure _ _, (sendAll_calls C x sh ..).bind fun _ => ih _ _]
theorem prepare_calls {L : ℕ} (hz : ∀ ν z, J.X.parse (x.name ν) = some z → z.prog.Shape J.X ∧ z.prog.last ≤ L) :
    (x.prepareBeside C lead salt).Calls (fun _ => true) ((L + 6) * ((Γ.N + 1) * stepCalls J)) := by
  have two : 2 ≤ stepCalls J := Nat.le_add_right ..
  have tail (ν rid b) : (Proof.Aside.tail C x lead (x.name ν) rid b).Calls (fun _ => true)
      (Γ.N * stepCalls J + (L * ((Γ.N + 1) * stepCalls J) + Γ.N + 0)) := by
    unfold Proof.Aside.tail
    cases e : J.X.parse (x.name ν) with
    | none => exact Calls.pure _ _
    | some z => exact (sendAll_calls C x (hz ν z e).1 ..).bind fun _ => ((roundsBeside_calls C x lead (hz ν z e).1 ..).mono
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hz ν z e).2) _)).bind fun _ => Calls.pure _ _
  rw [Proof.Aside.prepare_eq]
  refine Calls.bind_le (Calls.call_one _) (fun _ => (toAll_calls _ _).bind fun _ => (toAll_calls _ _).bind fun _ =>
    (Calls.call_one _).bind fun _ => (toAll_calls _ _).bind fun _ => tail ..) ?_
  have : Γ.N * 2 ≤ Γ.N * stepCalls J := Nat.mul_le_mul_left _ two
  simp only [Nat.add_mul, one_mul]
  omega
theorem stepsBeside_calls (book left u y) : (x.stepsBeside H C pk book left u y).Calls (fun _ => true) (left * (Γ.N + 1)) := by
  induction left generalizing u y with
  | zero => exact Calls.pure _ _
  | succ left ih =>
    unfold Session.stepsBeside
    split
    · exact Calls.pure _ _
    · exact Calls.pure _ _
    · exact Calls.bind_le (toAll_calls _ _) (fun _ => (challenges_calls H pk _ _).bind fun _ => (Calls.call_one _).bind fun _ =>
        ih _ _) (by rw [Nat.succ_mul]; omega)
theorem runBeside_calls {l : ℕ} (hl : ∀ one, G.levels one ≤ l) (book g) :
    (x.runBeside H C pk book g).Calls (fun _ => true) ((10 + x.y.r.attempts.length * (l + 7)) * (Γ.N + 1)) := by
  let k := x.request.attempts.length
  have hk : k = x.y.r.attempts.length := by simp [k, Session.request]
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
/-- **The coordinator beside corrupt parties keeps to counts.** -/
theorem beside_keeps {L l : ℕ} (hz : ∀ ν z, J.X.parse (x.name ν) = some z → z.prog.Shape J.X ∧ z.prog.last ≤ L)
    (hl : ∀ one, G.levels one ≤ l) : Keeps (x.signBeside H C pk lead salt)
      (flat ((L + 6) * ((Γ.N + 1) * stepCalls J) + (10 + x.y.r.attempts.length * (l + 7)) * (Γ.N + 1))) :=
  keeps_flat ((prepare_calls C x lead salt hz).bind fun p => by
    cases p
    exacts [Calls.pure _ _, runBeside_calls H C pk x hl ..])
end ExactSeeds.SlotBatch.Joined.Witness
