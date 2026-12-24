import Refine.ChainRelay.Abs
import Refine.ChainRelay.Spec.Queue
/-!
# The crate chain-relay computes the rules of the certificate relay

Spec/ gives the messages, layouts and rules 1 to 12 of the specification (specs/certificate-relay.md) as functions on lists and numbers, and Abs
reads Rust values as their values. The claims below say that each public call of wire, layout and core returns the
specification's whole result, and that runs of these calls have the properties in Spec/Runs and Spec/Queue: where
deliveries and replays come from, how many answers and asks a message draws, the price and what credit pays for, the
order and the pace of answers, and the lengths of the lists that are stored. Of section 5 of the specification they
leave out the engine and its blocks, the chance of the lot, all means over tosses, the figures on memory and work, and
the cap on peers outside the committee, which lies in the actor. The wait Q of section 6 is counted in answers, beside the
pace and the time to wake, and is not summed to a time. The count needs a clock that does not step back while the ask
waits, and, by reading, the actor passes a time that never steps back. No claim says which announcements leave an offer standing, beyond
the rules themselves. The model of Bytes does not show that a view keeps its whole buffer alive. No game is played
here, and nothing is said of progress.

In f x ⦃ r => P r ⦄ the call f x returns some r for which P r holds, so it neither panics nor overflows. This is said
of the translated code on 64-bit words. The compiler, Charon, Aeneas and the models in Rust/Std are trusted, and
allocation never fails in them. The code asks for a capacity of at most eight times the length of its input, and it
orders only integers, spans of time, and arrays and vectors of integers. The hash, the layout and ext::within are any
functions that keep the laws Hashes, Computes with Layout.Sane for the layout as the relay reads it (Layout.tested), and
Within. Layouts shows that the crate's own layouts keep theirs. It is not shown for the layouts of other crates. The actor, the channels, the default settings, the sum
of counts and the derived traits are outside.
-/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP chain_relay

/-- Slots, numbers, subjects, bitmaps and messages, on any bytes. What is written stays under 2^60 bytes. -/
def Wire : Prop :=
  (∀ a b, wire.Slot.covers a b ⦃ r => r = (toSlot a).covers (toSlot b) ⦄) ∧
  (∀ a b, wire.Slot.below a b ⦃ r => r = (toSlot a).below (toSlot b) ⦄) ∧
  (∀ (l : Slice U8) (i : Usize), wire.read_varint l i ⦃ r =>
    r.map (fun x => (x.1.val, x.2.val)) = Spec.readVarint l.val i.val ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) (x : U64), out.val.length < 2 ^ 60 →
    wire.write_varint out x ⦃ r => r.val = out.val ++ Spec.writeVarint x.val ⦄) ∧
  (∀ (l : Slice U8) (payload : Usize), wire.read_subject l payload ⦃ r =>
    r.map toSubject = Spec.readSubject l.val payload.val ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) (bits : Slice Bool), out.val.length + bits.val.length < 2 ^ 60 →
    wire.write_bits out bits ⦃ r => r.val = out.val ++ Spec.writeBits bits.val ⦄) ∧
  (∀ (l : Slice U8) (n : Usize), wire.read_bits l n ⦃ r => r.map (·.val) = Spec.readBits l.val n.val ⦄) ∧
  (∀ l : Slice U8, wire.is_relay l ⦃ r => r = Spec.isRelay l.val ⦄) ∧
  (∀ x, (toMessage x).encode.length < 2 ^ 60 → wire.Message.encode x ⦃ r => r.val = (toMessage x).encode ⦄) ∧
  ∀ (l : Slice U8) (size payload : Usize), wire.Message.decode l size payload ⦃ r =>
    r.map toMessage = Spec.Message.decode l.val size.val payload.val ⦄

/-- Lists with a width of 1 to 8 bytes and other fields under 2^32, and whole certificates, keep the laws on layouts
for 1 to 2^16 validators, and the relay drops none of their shapes. The two constants are such lists. That they fit the
encoders of the schemes is not shown. For up to 2^16 validators, under each layout, the shapes that the relay takes fit
and have at most n + 1 parts, so the clause on shapes of Layout.Sane asks nothing of a layout. -/
def Layouts : Prop :=
  (∀ (x : layout.Lists) (n : Usize), 1 ≤ n.val → n.val ≤ 2 ^ 16 → 1 ≤ x.width.val → x.width.val ≤ 8 →
    x.before.val < 2 ^ 32 → x.after.val < 2 ^ 32 → x.part.val < 2 ^ 32 → x.offset.val < 2 ^ 32 →
    Computes layout.Lists.Insts.Chain_relayLayoutLayout x n ((toLists x).layout n.val) ∧
      ((toLists x).layout n.val).Sane ∧ (toLists x).Sized n.val ∧
      ((toLists x).layout n.val).tested n.val = (toLists x).layout n.val) ∧
  (∀ (x : layout.Whole) (n : Usize),
    Computes layout.Whole.Insts.Chain_relayLayoutLayout x n (Spec.whole x.max.val) ∧ (Spec.whole x.max.val).Sane ∧
      (Spec.whole x.max.val).tested n.val = Spec.whole x.max.val) ∧
  toLists layout.Lists.ML_DSA_65 = ⟨0, 2, 0, 3309, 0⟩ ∧ toLists layout.Lists.ED25519 = ⟨0, 8, 0, 64, 0⟩ ∧
  ∀ (ly : Spec.Layout) n f sh, n ≤ 2 ^ 16 → (ly.tested n).shape f = some sh → sh.Fits f ∧ sh.signers.length ≤ n + 1

section
variable [Ext] {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf)

/-- Each call of the core, from each state that keeps the invariant and holds fewer than 2^60 actions, on all
messages under 2^32 bytes. -/
def Calls : Prop :=
  (∀ settings l epoch n me payload seed, Fixed LI HI C settings l epoch n me payload seed →
    core.Relay.new LI HI settings l epoch n me payload seed ⦃ r => Rep LI HI C r (Spec.start C) ⦄) ∧
  ∀ r s, Rep LI HI C r s → Spec.Inv C s → s.actions.length < 2 ^ 60 →
    (core.Relay.take LI HI r ⦃ x => x.1.val.map toAction = s.actions ∧ Rep LI HI C x.2 { s with actions := [] } ⦄) ∧
    (core.Relay.take_counts LI HI r ⦃ x => toCounts x.1 = s.counts ∧ Rep LI HI C x.2 { s with counts := {} } ⦄) ∧
    (core.Relay.wake LI HI r ⦃ x => x.map (·.nanos) = Spec.wake s ⦄) ∧
    (core.Relay.stored LI HI r ⦃ x => x.val = Spec.stored s ⦄) ∧
    ∀ now : core.time.Duration,
      (core.Relay.tick LI HI r now ⦃ x => Rep LI HI C x (Spec.tick C s now.nanos) ⦄) ∧
      (∀ p b, core.Relay.block LI HI r now p b ⦃ x => Rep LI HI C x (Spec.block C s now.nanos p.val b) ⦄) ∧
      ∀ m : Slice U8, m.val.length < 2 ^ 32 →
        (core.Relay.broadcast LI HI r now m ⦃ x => x.1 = (Spec.broadcast C s now.nanos m.val).1 ∧
          Rep LI HI C x.2 (Spec.broadcast C s now.nanos m.val).2 ⦄) ∧
        ∀ p : U32,
          (core.Relay.vote LI HI r now p m ⦃ x => Rep LI HI C x (Spec.vote C s now.nanos p.val m.val) ⦄) ∧
          (core.Relay.receive LI HI r now p m ⦃ x => Rep LI HI C x (Spec.receive C s now.nanos p.val m.val) ⦄) ∧
          (core.Relay.unplayed LI HI r now p m ⦃ x => Rep LI HI C x (Spec.unplayed s now.nanos p.val m.val) ⦄)
end

/-- A call on a relay. -/
inductive Call
  | broadcast (now : core.time.Duration) (m : Slice U8)
  | vote (now : core.time.Duration) (peer : U32) (m : Slice U8)
  | receive (now : core.time.Duration) (peer : U32) (m : Slice U8)
  | block (now : core.time.Duration) (peer : U32) (blocked : Bool)
  | unplayed (now : core.time.Duration) (peer : U32) (m : Slice U8)
  | tick (now : core.time.Duration)
  | counts

def Call.event : Call → Spec.Event
  | .broadcast now m => .broadcast now.nanos m.val
  | .vote now p m => .vote now.nanos p.val m.val
  | .receive now p m => .receive now.nanos p.val m.val
  | .block now p b => .block now.nanos p.val b
  | .unplayed now p m => .unplayed now.nanos p.val m.val
  | .tick now => .tick now.nanos
  | .counts => .counts

section
variable [Ext] {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H)

def Call.make (r : core.Relay L H) : Call → Result (core.Relay L H)
  | .broadcast now m => do let x ← core.Relay.broadcast LI HI r now m; .ok x.2
  | .vote now p m => core.Relay.vote LI HI r now p m
  | .receive now p m => core.Relay.receive LI HI r now p m
  | .block now p b => core.Relay.block LI HI r now p b
  | .unplayed now p m => core.Relay.unplayed LI HI r now p m
  | .tick now => core.Relay.tick LI HI r now
  | .counts => do let x ← core.Relay.take_counts LI HI r; .ok x.2

/-- The calls in turn, each followed by take. The result holds the relay and all actions that it gave. -/
def play : List Call → core.Relay L H → Result (core.Relay L H × List core.Action)
  | [], r => .ok (r, [])
  | c :: rest, r => do
    let r ← c.make LI HI r
    let (out, r) ← core.Relay.take LI HI r
    let (r, more) ← play rest r
    .ok (r, out.val ++ more)

/-- The calls run on a new relay to the state s and give the actions out. -/
def Plays (C : Spec.Conf) (calls : List Call) (s : Spec.State) (out : List Spec.Action) : Prop :=
  ∃ settings l epoch n me payload seed r₀ r acts, Fixed LI HI C settings l epoch n me payload seed ∧
    core.Relay.new LI HI settings l epoch n me payload seed = .ok r₀ ∧ play LI HI calls r₀ = .ok (r, acts) ∧
    Rep LI HI C r s ∧ out = acts.map toAction
end

/-- **The refinement.** -/
def Claim : Prop := System.Platform.numBits = 64 → Wire ∧ Layouts ∧ Spec.Codes ∧
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf), Calls LI HI C

/-- **Runs.** Each list of calls with messages under 2^32 bytes returns on a new relay, and gives the run of the
specification, which keeps the invariant and has the properties of Spec.Holds. -/
def Runs : Prop :=
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (calls : List Call),
    (∀ c ∈ calls, c.event.Small) → ∀ settings l epoch n me payload seed,
    Fixed LI HI C settings l epoch n me payload seed →
    let events := calls.map (·.event)
    (do let r ← core.Relay.new LI HI settings l epoch n me payload seed; play LI HI calls r) ⦃ x =>
      Rep LI HI C x.1 (Spec.run C events).1 ∧ x.2.map toAction = (Spec.run C events).2 ∧
        Spec.Holds C events (toState C x.1) (x.2.map toAction) ⦄

/-- **The queue and the price.** The Fills that a run of the code sends are those of the specification's turns of rule 7,
which have the properties of Spec.Queues. By Runs, each first part of the calls leaves the state that these speak of. -/
def Queues : Prop :=
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (calls : List Call) s out,
    (∀ c ∈ calls, c.event.Small) → Plays LI HI C calls s out →
    out.filter (fun a => match a with | .send _ m => Spec.Tagged 0x82 [] m | _ => false) =
      ((Spec.turns C (calls.map (·.event))).filterMap (·.bill C)).map (fun b => .send b.peer b.message) ∧
    Spec.Queues C (calls.map (·.event))

/-- **What is given under a peer**, for runs of translated relays that read bytes alike. -/
def Origin : Prop :=
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (calls : List Call) s out p
    (runs : List (Spec.Conf × List Call × List Spec.Action)), (∀ c ∈ calls, c.event.Small) → Plays LI HI C calls s out →
    (∀ x ∈ runs, (∀ c ∈ x.2.1, c.event.Small) ∧ Spec.Alike C x.1 ∧ ∃ s', Plays LI HI x.1 x.2.1 s' x.2.2) →
    Spec.Given C (calls.map (·.event)) out p (runs.map fun x => (x.1, x.2.1.map (·.event), x.2.2))

end Refine.ChainRelay
