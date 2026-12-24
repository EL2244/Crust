import Refine.MoulinHelped.Core.Proof.Params.Base
import Refine.MoulinHelped.Proof.Reads
import Refine.MoulinHelped.Statement.Values
open Common MoulinHelped
/-! # How tasks and the first round are read -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_core moulin_majority
variable {G : Setup} (X : Tables)

/-- The counts of the further random values that a task keeps. -/
def extraOf : MoulinHelped.Task G → List ℕ | t@(.batch ..) => [t.macCount.1, t.macCount.2] | _ => [0, 0]
/-- The code's task c is the task t, whose bytes have these parts. -/
structure TaskIs (c : committee.Task) (t : MoulinHelped.Task G) (parts : List Bytes) : Prop where
  (group : GroupIs c.group t) (attempts : c.attempts.val = t.attempts) (extra : nats c.extra.val = extraOf t)
  (audits : c.audits.val = t.audits) (params : params.FIPS_SMALL = .ok c.params) (row : ClassReads c.params (G.params t.committee))
  (bytes : owned c.parts.val = parts) (count : 6 ≤ parts.length ∧ parts.length ≤ 9) (short : ∀ p ∈ parts, p.length ≤ 512)
  (unsealed : c.sealed = false)
/-- A row with one block of 64 bytes for each place holds these keys, where they are set. -/
def KeysIn (row : List U8) (t : MoulinHelped.Task G) (i : Party G) (keys : Party G → Bytes) : Prop :=
  row.length = 64 * (partyList t).length ∧ ∀ j ∈ partyList t, j ≠ i → keys j ≠ [] → blockAt 64 (placeOf t j) (bytes row) = keys j
/-- The parties to which party j sends a ciphertext in the first round. -/
def greeted (t : MoulinHelped.Task G) (j : Party G) : List (Party G) := match t with
  | .keygen _ => t.partyList.erase j | .batch .. => [] | .reshare .. => if j ∈ t.parties then t.receiverList else (partyList t).erase j
/-- The state after the start, where l is the caller's side of the call and each key that the party greets is valid. -/
def setupAt (d : Duty G) (h : Host) (H : Here G) : Here G :=
  let t := H.l.task; let j := H.l.party; let u := h.source X
  let v := if t.attempts = 0 then h.later.source X else u
  { H with
    l := { H.l with nonce := v.read 0 64 }
    seeds := (List.range (if j ∈ t.rounders then t.candidates else 0)).map fun c => v.read (64 + 64 * c) 64
    keys := d.keys
    sent := fun i => if i ∈ greeted t j then X.K.enc (d.hostKey i) (fix 32 (u.read (32 * (greeted t j).idxOf i) 32)) else ([], 0) }
/-- The greeting holds the ciphertexts and secrets of the state H, and the seed of the party's key. -/
structure GreetingIs (g : pairs.Greeting) (kem : Dig) (H : Here G) : Prop where
  (seed : _root_.Rust.fixed 64 g.kem_seed.val = kem)
  (sent : bytes g.sent.val = (greeted H.l.task H.l.party).flatMap fun i => (H.sent i).1)
  (secrets : bytes g.secrets.val = (greeted H.l.task H.l.party).flatMap fun i => List.ofFn (H.sent i).2)
  (sized : ∀ i ∈ greeted H.l.task H.l.party, (H.sent i).1.length = 1568)
/-- The keys of the parties of t stand in the bytes of the committees old and new. -/
def Registered (old new : committee.Committee) (t : MoulinHelped.Task G) (keys : Party G → Bytes) : Prop :=
  (∃ y, CommitteeIs (G := G) old t.committee y ∧ ∀ j ∈ t.parties, keys j = keyIn y j) ∧
    ∀ S key ρ, t = .reshare S key ρ → ∃ y, CommitteeIs (G := G) new ρ y ∧ ∀ j ∈ t.receivers, keys j = keyIn y j
/-- The state in which the first message has left. -/
def begun (d : Duty G) (h : Host) (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes) : Here G :=
  (setupAt X d h (Here.begin j t parts)).sending {} ∅ false false .other
end Refine.Helped
