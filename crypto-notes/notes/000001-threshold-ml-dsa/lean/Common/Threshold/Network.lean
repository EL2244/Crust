import Common.Threshold
/-! # A network that delivers

The game lets the adversary deliver anything, which is right for unforgeability. Robustness and blame need a network
that delivers what honest parties send. This file gives one: a relay. It delivers each message that an honest step sent,
any message that claims to come from a party that is not clean, and a tick, which tells a run that a round is over, once
all that honest steps sent to honest machines has arrived: a round is one synchronous round trip, since honest machines
answer in the step that receives. A scheme says how its messages travel by a `Wire`. Messages that travel through an ideal resource, such as private
channels, are outside the relay, so the goals on it speak of schemes whose messages travel through the wire. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- How a scheme's messages travel: the messages that an output of a run carries, each to a run of a machine; the party
that an input claims to come from; and the tick. -/
structure Wire (S : Scheme τ O RO) where
  route : τ.Id → ℕ → S.Out → List (τ.Id × ℕ × S.In)
  sender : S.In → Option τ.Card
  tick : S.In

variable (W : Wire S) (w : Log S)
/-- A card that a machine carries, and whose machines were never corrupted. -/
def Log.Clean (c : τ.Card) : Prop := w.Party c (fun _ => True) ∧ ¬ w.Party c w.Corrupt
/-- What honest steps sent to run `run` of machine `i`, ticks left out. -/
def Wire.sent (i : τ.Id) (run : ℕ) : List S.In :=
  w.events.flatMap fun
    | .step j r _ o _ => ((W.route j r o).filter fun m => m.1 = i ∧ m.2.1 = run ∧ m.2.2 ≠ W.tick).map (·.2.2)
    | _ => []
/-- What run `run` of machine `i` has received. -/
def Log.got (i : τ.Id) (run : ℕ) : List S.In :=
  w.events.filterMap fun | .step j r (.inr x) _ _ => if j = i ∧ r = run then some x else none | _ => none
/-- The relay's rule for one input to a run that has started: a tick once all that honest steps sent to the started
runs of honest machines has arrived; any other message if an honest step sent it to this machine, for any of its runs, or if it claims no clean
sender. So the relay is authenticated only as far as `sender` is faithful. -/
def Wire.Relays (i : τ.Id) (run : ℕ) (x : S.In) : Prop := (∃ t, w.Started i run t) ∧
  if x = W.tick then ∀ j r, ¬ w.Corrupt j → (∃ t, w.Started j r t) → ∀ y ∈ W.sent w j r, y ∈ w.got j r
  else (∃ r', x ∈ W.sent w i r') ∨ ∀ c ∈ W.sender x, ¬ w.Clean c
/-- The wire names the true sender of each message that a machine routes, and routes no tick. A claim on the relay
states this of its wire, and shows that the delivery of honest messages ends: a scheme whose steps keep sending would
hold every tick back. -/
def Wire.Faithful (pub : τ.Pub) : Prop :=
  ∀ j r o m, m ∈ W.route j r o → W.sender m.2.2 = some (S.card pub j) ∧ m.2.2 ≠ W.tick
/-- The number of ticks that a run has received: the rounds that it has waited through. -/
def Wire.ticks (i : τ.Id) (run : ℕ) : ℕ := (w.got i run).count W.tick
/-- The model `M` on the relay: its own rules, and the relay's for every message. -/
def Model.over (M : Model S) : Model S :=
  { M with allows := fun w i run x => M.allows w i run x ∧ ∀ y, x = .inr y → W.Relays w i run y }
end Common.Threshold
