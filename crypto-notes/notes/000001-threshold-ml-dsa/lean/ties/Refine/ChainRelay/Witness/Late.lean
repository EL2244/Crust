import Refine.ChainRelay.Late
import Refine.ChainRelay.Witness
/-! # A run with a call and a tick before one take -/
namespace Refine.ChainRelay.Witness.Late
open Aeneas Aeneas.Std Aeneas.Std.WP chain_relay Spec

/-- Two votes set a replay. Then an ask for an unknown digest arrives, and a tick follows. -/
def events : List Event :=
  [.vote 0 0 (ballot 0 10), .vote 1 2 (ballot 2 12),
    .receive (10 ^ 9) 5 (Message.ask (toy []) (List.replicate 16 (byte 1)) []).encode, .tick (10 ^ 9)]

/-- Take follows each vote, and the ask is followed by a tick before the next take, as in a pass of the actor's
loop. The refusal waits across the tick, and the last take gives it before the replay. -/
def Waits : Prop := System.Platform.numBits = 64 →
  ∃ (_ : Ext) (HI : ext.Hash Unit) (a b c d : Call) (settings : _) (l : _) (epoch : _) (n : _) (me : _) (payload : _) (seed : _),
    let LI := layout.Lists.Insts.Chain_relayLayoutLayout
    let moves := [some a, none, some b, none, some c, some d, none]
    Within ∧ Fixed LI HI (conf toy 2) settings l epoch n me payload seed ∧ [a, b, c, d].map (·.event) = events ∧
    (∀ x ∈ moves.reduceOption, x.event.Small) ∧ Roomy (conf toy 2) moves (start (conf toy 2)) ∧
    (step (conf toy 2) (before (conf toy 2) events 2) c.event).actions = [.send 5 (Message.refuse (toy [])).encode] ∧
    (do let r ← core.Relay.new LI HI settings l epoch n me payload seed; drive LI HI moves r) ⦃ x =>
      x.2.map toAction = [.send 5 (Message.refuse (toy [])).encode, .replay 0 (ballot 0 10)] ⦄

theorem waits : Waits := fun hw => by
  obtain ⟨X, HI, calls, -, w, e, small, settings, l, epoch, n, me, payload, seed, -, -, -, fixed, -⟩ :=
    played hw toy toy_length 2 (by omega) events (by decide +kernel) (by decide +kernel)
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, calls = [a, b, c, d] := by
    have : calls.length = 4 := by simpa [events] using congrArg List.length e
    match calls, this with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have sm : ∀ x ∈ [a, b, c, d], x.event.Small := fun x hx => small _ (e ▸ List.mem_map_of_mem hx)
  have e' := e
  simp only [events, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e'
  obtain ⟨ea, eb, ec, ed⟩ := e'
  have room : Roomy (conf toy 2) [some a, none, some b, none, some c, some d, none] (start (conf toy 2)) := by
    simp only [Roomy, ea, eb, ec, ed]
    decide +kernel
  refine ⟨X, HI, a, b, c, d, settings, l, epoch, n, me, payload, seed, w, fixed, e, sm, room, ?_,
    spec_mono (ChainRelay.late w _ HI _ [some a, none, some b, none, some c, some d, none] sm room _ _ _ _ _ _ _ fixed)
      fun x ⟨plays, _, last⟩ => ?_⟩
  · rw [ec]; decide +kernel
  obtain ⟨_, _, _, _, _, _, _, r₀, r, acts, fixed', e₀, e₁, -, out⟩ := plays
  have run := runs w _ HI _ _ sm _ _ _ _ _ _ _ fixed'
  have e₁ : play _ HI [a, b, c, d] r₀ = .ok (r, acts) := e₁
  simp only [e₀, bind_tc_ok, e₁, spec_ok, e] at run
  rw [last rfl, List.append_nil, run.2.1] at out
  rw [out]; decide +kernel

end Refine.ChainRelay.Witness.Late
