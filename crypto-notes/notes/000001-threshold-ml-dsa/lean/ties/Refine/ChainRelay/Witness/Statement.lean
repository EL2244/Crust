import Refine.ChainRelay.Statement
/-!
# Runs that meet the premises and reach each kind of action

Four validators use lists with parts of 8 bytes. The hash is a toy with digests of 32 bytes.
-/
namespace Refine.ChainRelay.Witness
open Aeneas Aeneas.Std chain_relay Spec

def toy (l : Bytes) : Bytes :=
  (List.range 32).map fun i => byte (l.foldl (fun a b => (a * (257 + 2 * i) + b.val + 1) % 65521) i)
/-- The default settings of the crate, with this hash and this place in the committee. A slow relay sends 1,000 bytes
a second. -/
def conf (hash : Bytes → Bytes) (me : ℕ) (slow : Bool := false) : Conf where
  toSettings := ⟨25 * 10 ^ 6, 10 ^ 8, 2 * 10 ^ 8, 2 * 10 ^ 9, 16, 64, some 2, if slow then some 1000 else none, 32, 16, 4, true⟩
  layout := (⟨0, 2, 0, 8, 0⟩ : Lists).layout 4
  hash := hash
  size := 32
  epoch := 1
  n := 4
  me := some me
  payload := 2
  seed := List.replicate 32 (byte me)

def subject : Bytes := [2, 1, 7, 6, 5, 5].map byte
def ballot (signer b : ℕ) : Bytes := subject ++ byte signer :: List.replicate 8 (byte b)
/-- A finalization by validators 0, 1 and 3, whose last part is b eight times. -/
def list (b : ℕ) : Bytes := subject ++ ([0, 4, 11] ++ List.replicate 8 10 ++ List.replicate 8 11 ++ List.replicate 8 b).map byte
/-- The bytes of the last action. -/
def last (out : List Action) : Bytes := match out.getLast? with
  | some (.broadcast m) | some (.send _ m) | some (.deliver _ m) | some (.replay _ m) => m
  | none => []

section
variable (hash : Bytes → Bytes)
def announcement : Bytes := last (run (conf hash 0) [.broadcast 0 (list 13)]).2
/-- Validator 2 holds the vote of 0 and other bytes for the vote of 3. It hears 0 and asks it. -/
def asking : List Event :=
  [.vote 0 0 (ballot 0 10), .vote 0 3 (ballot 3 99), .receive 0 0 (announcement hash), .tick (10 ^ 9)]
/-- Validator 0 has heard 1 and 3 announce the slot, sends its list, and answers the ask of 2. -/
def holder : List Event :=
  [.receive 0 1 (announcement hash), .receive 0 3 (announcement hash), .broadcast 0 (list 13),
    .receive (10 ^ 9) 2 (last (run (conf hash 2) (asking hash)).2), .tick (10 ^ 9)]
def asker : List Event := asking hash ++ [.receive (10 ^ 9) 0 (last (run (conf hash 0) (holder hash)).2)]
end

/-- Some calls that leave the crate keep their laws, and with them the events are calls on a translated relay that
return and give the actions out. -/
def Played (C : Conf) (events : List Event) (out : List Action) : Prop :=
  ∃ (X : Ext) (HI : ext.Hash Unit) (calls : List Call) (s : State), Within ∧ calls.map (·.event) = events ∧
    (∀ e ∈ events, e.Small) ∧ Plays layout.Lists.Insts.Chain_relayLayoutLayout HI C calls s out

/-- A pull runs on the code from the announcement to the delivery. The answer of the specification carries two parts and is paid at the
price 1, and the announcement that reached the asker has left the holder. -/
def Pulls : Prop := System.Platform.numBits = 64 → ∃ out out',
  Played (conf toy 2) (asker toy) out ∧ Played (conf toy 0) (holder toy) out' ∧ Alike (conf toy 2) (conf toy 0) ∧
  out.getLast? = some (.deliver 0 (list 13)) ∧ .broadcast (announcement toy) ∈ out' ∧
  (bills (conf toy 0) (holder toy)).map (fun b => (b.peer, b.price, b.amount, b.paid)) = [(2, 1, 16, true)]

/-- Control: under a hash on which all strings collide, the asker gives its engine a list that the holder never
sent. So the case of a collision in Origin cannot be dropped. -/
def Collides : Prop := System.Platform.numBits = 64 → ∃ out,
  Played (conf (fun _ => List.replicate 32 (byte 0)) 2) (asker fun _ => List.replicate 32 (byte 0)) out ∧
  out.getLast? = some (.deliver 0 (list 99))

/-- An early vote is replayed, and an ask for an unknown digest is refused. -/
def Replays : Prop := System.Platform.numBits = 64 → ∃ out,
  Played (conf toy 2) [.vote 0 0 (ballot 0 10), .vote 1 2 (ballot 2 12), .tick (10 ^ 9),
    .receive (10 ^ 9) 5 (Message.ask (toy []) (List.replicate 16 (byte 1)) []).encode] out ∧
  out = [.replay 0 (ballot 0 10), .send 5 (Message.refuse (toy [])).encode]

/-- Validator 0 sends its list, then hears 1 and 3 announce the slot, and answers the ask of 2. -/
def late : List Event :=
  [.broadcast 0 (list 13), .receive 0 1 (announcement toy), .receive 0 3 (announcement toy),
    .receive (10 ^ 9) 2 (last (run (conf toy 2) (asking toy)).2), .tick (10 ^ 9)]

/-- The floor of the price is met: the list is kept from event 1 on, two announcements count, and the price is 1. -/
def Floors : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf toy 0) late out ∧
  (∀ l ∈ [1, 2, 3, 4], ∃ y ∈ (before (conf toy 0) late l).kept, y.message = list 13) ∧
  ((List.range 4).filter fun q => (List.range' 1 3).any fun l =>
    late[l]?.any (·.counted (conf toy 0) (before (conf toy 0) late l) q ⟨7, .finalize⟩)) = [1, 3] ∧
  (bills (conf toy 0) late).map (fun b => (b.peer, b.price)) = [(2, 1)]

def nullified (view : ℕ) : Bytes := ([1, 1, view, 0, 4, 11] ++ List.replicate 24 10).map byte
def askFor (view : ℕ) : Bytes :=
  (Message.ask (((last (run (conf toy 0) [.broadcast 0 (nullified view)]).2).drop 1).take 32)
    (List.replicate 16 (byte 1)) [byte 0]).encode
/-- Validator 2 asks for three certificates, then a peer outside the committee and validator 1 ask for one each. -/
def crowd : List Event :=
  [.broadcast 0 (nullified 5), .broadcast 0 (nullified 6), .broadcast 0 (nullified 7), .receive 0 2 (askFor 5),
    .receive 0 2 (askFor 6), .receive 0 2 (askFor 7), .receive 0 9 (askFor 5), .receive 0 1 (askFor 6), .tick (10 ^ 9)]

/-- One tick sends three Fills to validator 2, one to validator 1 between them, and one to the other peer last. -/
def Takes : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf toy 0) crowd out ∧
  (turnsAt (conf toy 0) crowd 8).map (fun t => (t.ask.peer, (t.bill (conf toy 0)).isSome)) =
    [(2, true), (1, true), (2, true), (2, true), (9, true)]

/-- A slow validator 0 takes three asks of validator 2 and two of validator 1, and then six ticks pass. -/
def line : List Event :=
  [5, 6, 7].map (fun v => .broadcast 0 (nullified v)) ++
    [(2, 5), (1, 5), (1, 6), (2, 6), (2, 7)].map (fun a => .receive 0 a.1 (askFor a.2)) ++
    [100, 105, 110, 120, 130, 140].map fun k => .tick (k * 10 ^ 7)

/-- No tick sends more than one Fill, which takes 58 ms. After the first the relay names 56 ms later to wake, and the
tick 50 ms after the first has no turn. The premises of Queued are met across three ticks, and validator 1 is two Fills ahead. -/
def Spaced : Prop := System.Platform.numBits = 64 → let C := conf toy 0 true
  ∃ out, Played C line out ∧ wake (before C line 9) = some (1056 * 10 ^ 6) ∧
    (turns C line).map (fun t => (t.event, t.ask.peer, spans C 1000 [t])) =
      [(8, 2), (10, 1), (11, 1), (12, 2), (13, 2)].map (fun x => (x.1, x.2, 58 * 10 ^ 6)) ∧
    ∃ a t b u d, turns C line = a ++ t :: b ++ u :: d ∧ t.event + 2 = u.event ∧ ∃ x ∈ t.state.waiting, x.ready ≤ t.now ∧
      x ∈ u.state.waiting ∧ (∀ l, t.event < l → ∀ e ∈ line[l]?, e.after C x) ∧ x.peer = 2 ∧
      cycleOf C u.state 2 + 1 < top ∧ fills C (t :: b) 1 = fills C (t :: b) 2 + 2

/-- Validator 1 asks three times and validator 2 once. Between the ticks come blocks of validator 3 at these times. -/
def back (first second : ℕ) : List Event :=
  [5, 6, 7].map (fun v => .broadcast 0 (nullified v)) ++
    [(1, 7), (1, 6), (1, 5), (2, 5)].map (fun a => .receive 0 a.1 (askFor a.2)) ++
    [.tick (10 * 10 ^ 8), .block first 3 true, .tick (11 * 10 ^ 8), .block second 3 true, .tick (12 * 10 ^ 8),
      .tick (13 * 10 ^ 8)]

/-- Control: if the clock steps back at the blocks, validator 1 gets three Fills before validator 2 gets one. So the
premise of Queued on time cannot be dropped. -/
def Back : Prop := System.Platform.numBits = 64 → let C := conf toy 0 true
  ∃ out, Played C (back 0 0) out ∧
    (turns C (back 0 0)).map (fun t => (t.ask.peer, (t.bill C).isSome)) = [(1, true), (1, true), (1, true), (2, true)] ∧
    (turns C (back (10 * 10 ^ 8) (11 * 10 ^ 8))).map (·.ask.peer) = [1, 2, 1, 1]

/-- Validator 2 asks five times, 1 and 3 ask once, 1 is blocked, 3 announces a finalization, and a tick passes. -/
def leaving : List Event :=
  [3, 4, 5, 6, 7].map (fun v => .broadcast 0 (nullified v)) ++ [3, 4, 5, 6, 7].map (fun v => .receive 0 2 (askFor v)) ++
    [.receive 0 1 (askFor 5), .receive 0 3 (askFor 5), .block 0 1 true, .receive 0 3 (announcement toy), .tick (10 ^ 9)]

/-- An ask leaves the queue in each of the four ways of Leaves. The lists hold peer and view of the waiting asks. -/
def Drops : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf toy 0 true) leaving out ∧
  [9, 10, 12, 13, 14, 15].map (fun l => (before (conf toy 0 true) leaving l).waiting.map fun x => (x.peer, x.slot.view)) =
    [[(2, 3), (2, 4), (2, 5), (2, 6)], [(2, 3), (2, 5), (2, 6), (2, 7)], [(2, 3), (2, 5), (2, 6), (2, 7), (1, 5), (3, 5)],
      [(2, 3), (2, 5), (2, 6), (2, 7), (3, 5)], [(2, 3), (2, 5), (2, 6), (2, 7)], [(2, 5), (2, 6), (2, 7)]]

/-- In the holder's run the list is first kept at event 2, when the offers of 1 and 3 stand, and the price is 1. -/
def Stands : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf toy 0) (holder toy) out ∧
  (before (conf toy 0) (holder toy) 2).kept.length = 0 ∧
  (∀ l ∈ [3, 4], ∃ y ∈ (before (conf toy 0) (holder toy) l).kept, y.message = list 13) ∧
  announcers (before (conf toy 0) (holder toy) 2) ⟨7, .finalize⟩ = [1, 3] ∧
  (bills (conf toy 0) (holder toy)).map (fun b => (b.peer, b.price)) = [(2, 1)]

/-- Validators 0 and 1 announce the finalization to validator 2, and 3 announces the notarization that it covers. -/
def turning : List Event :=
  [.receive 0 0 (announcement toy), .receive 0 1 (announcement toy),
    .receive 0 3 (last (run (conf toy 3) [.broadcast 0 (byte 0 :: (list 13).tail)]).2),
    .tick (25 * 10 ^ 6), .tick (200 * 10 ^ 6), .tick (225 * 10 ^ 6), .tick (400 * 10 ^ 6)]

/-- The notarization waits for the finalization, and a turn of rule 11 asks validator 3 for it. A holder shows its
engine a validator that announces and has sent no vote. -/
def Turns : Prop := System.Platform.numBits = 64 → ∃ out out',
  Played (conf toy 2) turning out ∧ out.length = 3 ∧ (out.getLast?.any (·.sendsTo 3 0x81 [])) ∧
  0 < ((run (conf toy 2) turning).1.peer 3).turned.1 ∧
  (run (conf toy 2) turning).1.wants.map (·.parked.isSome) = [true, false] ∧
  Played (conf toy 0) [.broadcast 0 (list 13), .receive 0 1 (announcement toy)] out' ∧
  out' = [.broadcast (announcement toy), .deliver 1 (list 13)]

/-- For each shape, some layout gives it on each frame and meets the premises on the fixed fields. -/
def Careless : Prop := System.Platform.numBits = 64 → ∀ sh : layout.Shape, ∃ (LI : layout.Layout Unit) (HI : ext.Hash Unit),
  ∃ C settings epoch n me payload seed, Fixed LI HI C settings () epoch n me payload seed ∧ ∀ b, LI.shape () n b = .ok (some sh)

end Refine.ChainRelay.Witness
