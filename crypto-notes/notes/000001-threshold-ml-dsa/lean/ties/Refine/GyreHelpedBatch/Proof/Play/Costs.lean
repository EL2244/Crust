import Refine.GyreHelpedBatch.Proof.Play.Join
/-! # The count of all moves -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {α : Type} {o : Move c.p lock → Bool}
theorem one_seq {mv : Move c.p lock} {f : mv.Reply → Moves c α} {m : ℕ} (hf : ∀ r, (f r).Calls o m) : (move mv >>= f).Calls o (m + 1) :=
  Prog.Calls.bind_le (Prog.Calls.call mv) hf (by have := Bool.toNat_le (o mv); omega)
variable (n : ℕ) (e : Entry c) (k : Book c) (b : Bytes)
theorem taken_all (v) : (e.taken O key n v).Calls o 1 := one_seq (m := 0) fun _ => trivial
theorem hear_all : (hear O key n e k b).Calls o 2 := by
  unfold hear
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | trivial
    | exact ((taken_all O key n _ _).map).mono (by omega)
    | exact one_seq fun _ => trivial
    | exact one_seq fun _ => (taken_all O key n _ _).map
theorem speak_all : (speak O key n e).Calls o 2 := by
  unfold speak
  dsimp only
  split <;> (try split) <;>
    first
    | trivial
    | exact one_seq fun _ => trivial
    | exact one_seq fun _ => by split <;> first | trivial | exact one_seq (m := 0) fun _ => trivial
theorem toss_acts : (toss O key n e).Calls Lazy.acts 1 := by
  unfold toss
  split
  · exact one_seq (m := 0) fun _ => quiet_seq rfl fun _ => trivial
  · trivial
theorem round_acts : (round O key n e k b).Calls Lazy.acts 5 := by
  have send (e' : Entry c) {f : _ → Moves c (Except Abort Bytes × Hint c × Book c)} (hf : ∀ r, (f r).Calls Lazy.acts 0) :
      (speak O key n e' >>= f).Calls Lazy.acts 2 := Prog.Calls.bind_le (speak_all O key n e') hf le_rfl
  unfold round
  dsimp only
  split
  · trivial
  · split
    · trivial
    split
    · trivial
    exact one_seq fun _ => (send _ fun r => by split <;> trivial).mono (by omega)
  · refine Prog.Calls.bind_le (b := 3) (hear_all O key n e k b) (fun r => ?_) (by omega)
    split
    · exact Prog.Calls.bind_le (toss_acts O key n _) (fun _ => send _ fun r => by split <;> trivial) (by omega)
    · trivial
  · trivial
  · trivial
theorem shim_acts (a : Ask c) : (shim O key a k).Calls Lazy.acts 5 := by
  cases a with
  | model mv =>
    obtain ⟨mv, free⟩ := mv
    cases mv <;> first | exact one_seq fun _ => trivial | exact free.elim
  | start j r t => exact one_seq fun _ => by split <;> (try split) <;> trivial
  | round n b => exact toParty_calls k fun e => round_acts O key n e k b
  | handOff n b =>
      refine toParty_calls k fun e => ?_
      unfold handOff
      dsimp only
      split <;> (try split) <;> (try split) <;> first | trivial | exact one_seq fun _ => trivial
  | enrol i r =>
    simp only [shim]
    split
    · trivial
    split
    · split
      · exact Prog.Calls.bind_le (b := 0) ((Prog.Calls.call _).map.mono (Bool.toNat_le _)) (fun _ => trivial) (by omega)
      · trivial
    · trivial
  | nonce i r => exact toParty_calls k fun z => .ite trivial (one_seq fun _ => by split <;> trivial)
  | take i r b =>
      refine toParty_calls k fun z => .ite ?_ trivial
      unfold take
      dsimp only
      split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        first | trivial | exact one_seq fun _ => trivial | exact one_seq fun _ => by split <;> trivial
  | round1 i r msg b =>
      refine toParty_calls k fun z => ?_
      unfold round1
      split <;> (try split) <;> (try split) <;> first | trivial | exact one_seq fun _ => trivial
  | round2 i r b =>
      refine toParty_calls k fun z => ?_
      unfold round2
      split <;> (try split) <;> first | trivial | exact one_seq fun _ => trivial
  | round3 i r b =>
      refine toParty_calls k fun z => ?_
      unfold round3
      split <;> (try split) <;> first | trivial | exact one_seq fun _ => by split <;> trivial
end Refine.GyreHelpedBatch.Play
