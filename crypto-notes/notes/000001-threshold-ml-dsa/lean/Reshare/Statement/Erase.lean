import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# The erasure rule never removes a stored share of a newest sharing

A key moves from committee to committee by resharing. An index k stands for one sharing and the
committee that gets it. A retry on the same keys is another index, in which a party that was read
before that sharing's own trigger counts as read early. A *place* is one party in one sharing. Each sharing has an order number. A *trigger* is a public string which shows that the
committee holds the key, and a party that sees one erases all its places of lower order.

The adversary is the network and the coordinator. It picks the next move freely, so nothing is
assumed about delivery or clocks. It reads places, controls them and destroys their disks.

The indices are the approved sharings alone, each with T at most the size of its committee. That a
committee to which nobody was approved to deal gets no trigger is assumed by this choice.

Three facts of cryptography are rules of this model, and no reduction is given for them. An echo
can be forged only for a place that was read or controlled. A trigger can be forged only once some
committee has more exposed places than its bound. A place that computes a share computes a true
one, which the designs claim only while enough new places are sound. The model holds no key and
says nothing on progress.
-/

namespace Reshare.Erase

/-- The public data of all sharings K among parties P. -/
structure Setup (K P : Type) where
  /-- the parties of each committee -/
  member : K → Finset P
  /-- the order number -/
  order : K → ℕ
  /-- the number of signers -/
  T : K → ℕ
  /-- the number of exposed places that unforgeability bears -/
  f : K → ℕ

/-- What a place holds. -/
inductive Status
  /-- its keys alone -/
  | keyed
  /-- a share in memory -/
  | computed
  /-- the share on disk -/
  | stored
  /-- the share on disk, and the echo "stored" has been sent -/
  | echoed
  /-- as before, with the mark that an echo came from every place of the committee -/
  | marked
  /-- nothing -/
  | erased
  /-- the place is controlled by the adversary or has lost its disk -/
  | broken
  deriving DecidableEq

/-- The share is on disk at a place that follows the rule. -/
def Status.holds : Status → Bool
  | .stored | .echoed | .marked => true
  | _ => false

/-- The state of all places. -/
structure State (K P : Type) where
  /-- the status of each place -/
  place : K → P → Status
  /-- an echo in the name of this place has been sent -/
  sent : K → P → Bool
  /-- the place was read or controlled during its life (a read after erasure shows nothing, and an
  adversary need not make that move) -/
  exposed : K → P → Bool
  /-- the place was read before a trigger for its sharing existed -/
  early : K → P → Bool
  /-- a trigger for this sharing exists -/
  trigger : K → Bool

/-- The moves that the adversary may schedule. -/
inductive Action (K P : Type)
  | compute (k : K) (i : P)
  | store (k : K) (i : P)
  /-- a crash, or giving up, before the place has sent its echo -/
  | drop (k : K) (i : P)
  | echo (k : K) (i : P)
  | mark (k : K) (i : P)
  | read (k : K) (i : P)
  | control (k : K) (i : P)
  | loseDisk (k : K) (i : P)
  /-- an echo in the name of an exposed place, whatever it has stored -/
  | falseEcho (k : K) (i : P)
  | certify (k : K)
  /-- a false trigger for k, from the exposed places of another sharing -/
  | forge (k other : K)
  /-- party i sees the trigger for k -/
  | see (k : K) (i : P)

variable {K P : Type} [DecidableEq K] [DecidableEq P]

/-- Change one entry of a table. -/
def set {α : Type} (t : K → P → α) (k : K) (i : P) (v : α) : K → P → α :=
  fun k' i' => if k' = k ∧ i' = i then v else t k' i'

/-- Set the status of one place. -/
def State.put (st : State K P) (k : K) (i : P) (v : Status) : State K P :=
  { st with place := set st.place k i v }

/-- Record a trigger. -/
def State.fire (st : State K P) (k : K) : State K P :=
  { st with trigger := fun k' => if k' = k then true else st.trigger k' }

/-- The places of a committee that follow the rule and have the share on disk. -/
def holders (s : Setup K P) (st : State K P) (k : K) : Finset P :=
  (s.member k).filter fun i => (st.place k i).holds = true

/-- The faulty places: controlled, with a lost disk, or read before the trigger existed. -/
def faulty (s : Setup K P) (st : State K P) (k : K) : Finset P :=
  (s.member k).filter fun i => st.place k i = .broken ∨ st.early k i = true

/-- The exposed places. -/
def exposed (s : Setup K P) (st : State K P) (k : K) : Finset P :=
  (s.member k).filter fun i => st.exposed k i = true

/-- When a trigger can be formed. Under the rule (marks = true) either T places sign the report,
each of them exposed or holding the mark, or every place has acknowledged. The broken rule
(marks = false) lets a place sign once it has stored its share. -/
def canCertify (s : Setup K P) (marks : Bool) (st : State K P) (k : K) : Bool :=
  decide (s.T k ≤ ((s.member k).filter fun i => st.exposed k i = true ∨
      (if marks then st.place k i = .marked else (st.place k i).holds = true)).card) ||
    decide (∀ j ∈ s.member k, st.sent k j = true)

/-- One move, or none if its condition fails. -/
def step (s : Setup K P) (marks : Bool) (st : State K P) : Action K P → Option (State K P)
  | .compute k i => if st.place k i = .keyed then some (st.put k i .computed) else none
  | .store k i => if st.place k i = .computed then some (st.put k i .stored) else none
  | .drop k i =>
    if st.place k i = .keyed ∨ st.place k i = .computed ∨ st.place k i = .stored then
      some (st.put k i .erased) else none
  | .echo k i =>
    if st.place k i = .stored then
      some { st.put k i .echoed with sent := set st.sent k i true } else none
  | .mark k i =>
    if st.place k i = .echoed ∧ ∀ j ∈ s.member k, st.sent k j = true then
      some (st.put k i .marked) else none
  | .read k i =>
    some { st with exposed := set st.exposed k i true
                   early := set st.early k i (st.early k i || !st.trigger k) }
  | .control k i => some { st.put k i .broken with exposed := set st.exposed k i true }
  | .loseDisk k i => some (st.put k i .broken)
  | .falseEcho k i =>
    if st.exposed k i then some { st with sent := set st.sent k i true } else none
  | .certify k => if canCertify s marks st k then some (st.fire k) else none
  | .forge k other => if s.f other < (exposed s st other).card then some (st.fire k) else none
  | .see k i =>
    if st.trigger k then
      some { st with place := fun k' i' =>
        if i' = i ∧ s.order k' < s.order k ∧ st.place k' i' ≠ .broken then .erased
        else st.place k' i' }
    else none

/-- A sequence of moves. -/
def run (s : Setup K P) (marks : Bool) : State K P → List (Action K P) → Option (State K P)
  | st, [] => some st
  | st, a :: as => (step s marks st a).bind fun st' => run s marks st' as

/-- At the start the committee first holds the key, and all other places have their keys alone. -/
def start (first : K) : State K P where
  place k _ := if k = first then .marked else .keyed
  sent k _ := decide (k = first)
  exposed _ _ := false
  early _ _ := false
  trigger k := decide (k = first)

/-- The sharing has a trigger, and no sharing with a trigger has a greater order. -/
def Top (s : Setup K P) (st : State K P) (k : K) : Prop :=
  st.trigger k = true ∧ ∀ k', st.trigger k' = true → s.order k' ≤ s.order k

/-- **No loss.** Take any sequence of moves under the rule after which each committee has at most
f exposed places, with f below T. Then some sharing with a trigger has the greatest order, and in
each such sharing every place is faulty or has its share on disk. So T places or more hold the
share if at most N - T are faulty, where a place that was read before the trigger is faulty. The
same count serves any larger number of parties that a design needs in place of T. That stored
shares are true is a rule of the model, which the designs claim beside that many sound places. -/
def Claim : Prop :=
  ∀ (K P : Type) [DecidableEq K] [DecidableEq P] (s : Setup K P) (first : K)
    (moves : List (Action K P)) (st : State K P),
    run s true (start first) moves = some st →
    (∀ k, s.f k < s.T k) → (∀ k, (exposed s st k).card ≤ s.f k) →
      (∃ k, Top s st k) ∧
      ∀ k, Top s st k →
        s.member k ⊆ holders s st k ∪ faulty s st k ∧
        ((faulty s st k).card + s.T k ≤ (s.member k).card → s.T k ≤ (holders s st k).card)

end Reshare.Erase
