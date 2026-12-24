import Refine.GyreHelpedBatch.Statement.Play.Game
import Common.Tools.Calls
/-! # The moves that the reduction makes for each request -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} (O : Oracles) (key : Keys c)

/-- The moves that some count reads. -/
def loud : Move c.p lock → Bool
  | .coin _ | .oracle _ | .start .. | .keygen .. | .round3 .. => true
  | _ => false
variable {α β : Type} {o : Move c.p lock → Bool}
theorem quiet_seq {mv : Move c.p lock} {f : mv.Reply → Moves c α} {m : ℕ} (h : o mv = false) (hf : ∀ r, (f r).Calls o m) :
    (move mv >>= f).Calls o m := Prog.Calls.bind_le (Prog.Calls.call_zero h 0) hf (by omega)
theorem marked_seq {mv : Move c.p lock} {f : mv.Reply → Moves c α} {m : ℕ} (h : (o mv).toNat ≤ m) (hf : ∀ r, (f r).Calls o 0) :
    (move mv >>= f).Calls o m := Prog.Calls.bind_le (Prog.Calls.call mv) hf (by omega)
variable (n : ℕ) (e : Entry c) (k : Book c) (b : Bytes)
theorem taken_quiet (v) : (e.taken O key n v).Calls loud 0 := quiet_seq rfl fun _ => trivial
theorem hear_quiet : (hear O key n e k b).Calls loud 0 := by
  unfold hear
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | trivial
    | exact (taken_quiet O key n _ _).map
    | exact quiet_seq rfl fun _ => trivial
    | exact quiet_seq rfl fun _ => (taken_quiet O key n _ _).map
theorem speak_quiet : (speak O key n e).Calls loud 0 := by
  unfold speak
  dsimp only
  split <;> (try split) <;>
    first
    | trivial
    | exact quiet_seq rfl fun _ => trivial
    | exact quiet_seq rfl fun _ => by split <;> first | trivial | exact quiet_seq rfl fun _ => trivial
variable (ho : ∀ mv, o mv → loud mv) {m : ℕ}
include ho
theorem off {mv : Move c.p lock} (h : loud mv = false) : o mv = false := by
  cases e : o mv
  · rfl
  · rw [ho mv e] at h; cases h
theorem toss_calls (hc : ∀ x, (o (.coin x)).toNat ≤ m) : (toss O key n e).Calls o m := by
  unfold toss
  split
  · exact quiet_seq (off ho rfl) fun _ => marked_seq (hc _) fun _ => trivial
  · trivial
theorem round_calls (hc : ∀ x, (o (.coin x)).toNat ≤ m) : (round O key n e k b).Calls o m := by
  have send (e' : Entry c) {f : _ → Moves c (Except Abort Bytes × Hint c × Book c)} (hf : ∀ r, (f r).Calls o 0) :
      (speak O key n e' >>= f).Calls o 0 := Prog.Calls.bind_le (Prog.Calls.of_le ho (speak_quiet O key n e')) hf le_rfl
  unfold round
  dsimp only
  split
  · trivial
  · split
    · trivial
    split
    · trivial
    exact quiet_seq (off ho rfl) fun _ => (send _ fun r => by split <;> trivial).mono (Nat.zero_le _)
  · refine Prog.Calls.bind_le (b := m) (Prog.Calls.of_le ho (hear_quiet O key n e k b)) (fun r => ?_) (by omega)
    split
    · exact Prog.Calls.bind_le (toss_calls O key n _ ho hc) (fun _ => send _ fun r => by split <;> trivial) (by omega)
    · trivial
  · trivial
  · trivial
omit ho
theorem handOff_quiet : (handOff O key n e k b).Calls loud 0 := by
  unfold handOff
  dsimp only
  split <;> (try split) <;> (try split) <;> first | trivial | exact quiet_seq rfl fun _ => trivial
variable (i : Fin c.N) (r : Run c.p) (z : Holder c)
theorem take_quiet : (take O key i r z k b).Calls loud 0 := by
  unfold take
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    first | trivial | exact quiet_seq rfl fun _ => trivial | exact quiet_seq rfl fun _ => by split <;> trivial
theorem round1_quiet (msg) : (round1 O key i r z k msg b).Calls loud 0 := by
  unfold round1
  split <;> (try split) <;> (try split) <;> first | trivial | exact quiet_seq rfl fun _ => trivial
theorem round2_quiet : (round2 O key i r z k b).Calls loud 0 := by
  unfold round2
  split <;> (try split) <;> first | trivial | exact quiet_seq rfl fun _ => trivial
theorem round3_calls (h3 : ∀ a j u v, (o (.round3 a j u v)).toNat ≤ m) : (round3 O key i r z k b).Calls o m := by
  unfold round3
  split <;> (try split) <;> first | trivial | exact marked_seq (h3 ..) fun _ => by split <;> trivial
theorem toParty_calls {γ : Type} {x : Option γ} {fits} {f : γ → Moves c _} (h : ∀ x, (f x).Calls o m) : (toParty k x fits f).Calls o m := by
  unfold toParty
  split
  · split
    · exact h _
    · trivial
  · trivial

/-- The marked moves of one request, for a mark on loud moves. -/
theorem shim_calls' (ho : ∀ mv, o mv → loud mv) (a : Ask c) (h : match a with
      | .model mv => (o mv.1).toNat ≤ m
      | .start j r t => (o (.start j r (c.size t))).toNat ≤ m
      | .round .. => ∀ x, (o (.coin x)).toNat ≤ m
      | .enrol .. => ∀ j r t, (o (.start j r t)).toNat ≤ m
      | .round3 .. => ∀ a j u v, (o (.round3 a j u v)).toNat ≤ m
      | _ => True) : (shim O key a k).Calls o m := by
  have quiet {γ : Type} {p : Moves c γ} (q : p.Calls loud 0) : p.Calls o m := (Prog.Calls.of_le ho q).mono (Nat.zero_le _)
  cases a with
  | model mv =>
    obtain ⟨mv, free⟩ := mv
    cases mv <;> first | exact marked_seq h fun _ => trivial | exact free.elim
  | start j r t => exact marked_seq h fun _ => by split <;> trivial
  | round n b => exact toParty_calls k fun e => round_calls O key n e k b ho h
  | handOff n b => exact toParty_calls k fun e => quiet (handOff_quiet O key n e k b)
  | enrol i r =>
    simp only [shim]
    split
    · trivial
    split
    · split
      · exact Prog.Calls.bind_le (b := 0) ((Prog.Calls.call _).map.mono (h _ _ _)) (fun _ => trivial) (by omega)
      · trivial
    · trivial
  | nonce i r => exact toParty_calls k fun z => .ite trivial (quiet (quiet_seq rfl fun _ => by split <;> trivial))
  | take i r b => exact toParty_calls k fun z => .ite (quiet (take_quiet O key k b i r z)) trivial
  | round1 i r msg b => exact toParty_calls k fun z => quiet (round1_quiet O key k b i r z msg)
  | round2 i r b => exact toParty_calls k fun z => quiet (round2_quiet O key k b i r z)
  | round3 i r b => exact toParty_calls k fun z => round3_calls O key k b i r z h

def third : Move c.p lock → Bool | .round3 .. => true | _ => false
/-- A request makes at most one move of round 3. -/
theorem shim_third (a : Ask c) : (shim O key a k).Calls third 1 :=
  shim_calls' O key k (fun mv h => by cases mv <;> first | rfl | cases h) a (by
    cases a <;> dsimp only <;> first | trivial | exact Bool.toNat_le _ | (intros; exact Bool.toNat_le _))

theorem toModel_calls {o' : Ask c → Bool} {B : Forger c} {q : ℕ} (h : ∀ a k, (shim O key a k).Calls o (o' a).toNat) (hB : B.Calls o' q) :
    (toModel O key B).Calls o q :=
  Prog.Calls.bind_le (b := 0) (Prog.Calls.serve (k := 1) (fun a k => by rw [one_mul]; exact (h a k).map) hB _) (fun _ => trivial) (by omega)

theorem bounded_of {B : Forger c} {Qc QG Qb Rk E R : ℕ} (h : Bounds B Qc QG Qb Rk E R) :
    Bounded (toModel O key B) (Qc + R) QG (Qb + E) Rk := by
  refine ⟨toModel_calls O key (fun a k => shim_calls' O key k ?_ a ?_) (h.coin.or h.round),
    toModel_calls O key (fun a k => shim_calls' O key k ?_ a ?_) h.lock,
    toModel_calls O key (fun a k => shim_calls' O key k ?_ a ?_) (h.start.or h.enrol),
    toModel_calls O key (fun a k => shim_calls' O key k ?_ a ?_) h.keygen⟩
  any_goals (intro mv h; cases mv <;> first | rfl | cases h)
  all_goals
    rcases a with ⟨mv, free⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · cases mv <;> first | exact free.elim | exact le_rfl | (rename_i x _; cases x <;> simp) | simp
    all_goals first | trivial | exact Nat.zero_le _ | (intros; first | exact Nat.zero_le _ | exact Bool.toNat_le _) | simp [Bool.toNat_le]
end Refine.GyreHelpedBatch.Play
