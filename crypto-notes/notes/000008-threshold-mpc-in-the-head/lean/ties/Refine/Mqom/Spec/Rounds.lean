import Rust.Rounds.Funs
import Refine.Mqom.Spec.Prf
import Refine.Mqom.Spec.Statements
import Selection.Spec.Callers
/-!
# The two rounds of the crate mqom-threshold, as translated, are those of the game

A store is any four functions. `consent` and `release` are the bodies of `round1` and `round2`.
-/
namespace Refine.Mqom
open Faest hiding Params PK byte
open Selection.Protocol hiding K Rule
open Aeneas Aeneas.Std Result Selection Selection.Mqom TfCore mqom_threshold
open tf_threshold.store (Store)
variable {P : Params} {seeded : Bool} [DecidableEq (PK P)] {n t : Nat} {corrupt : List (Fin n)}

def value {α ε : Type} : core.result.Result α ε → Option α | .Ok a => some a | .Err _ => none

/-- The entries of `v` at these places. -/
def pick {m : Nat} (places : List Nat) (v : Vector K m) : List K := places.map (v.getD · 0)
def wordOf (signers : List (Fin n)) (w : Vector K (4 + n)) : List K :=
  tab 4 (w.getD · 0) ++ signers.map fun j : Fin n => w.getD (4 + j) 0
def ticketRows (signers : List (Fin n)) : List Nat :=
  List.range 4 ++ signers.flatMap fun j : Fin n => [4 + j.val, 4 + j.val + n, 4 + j.val + n + n]
def tableRows (P : Params) : List Nat := (List.range P.entries).rotateLeft

def SetOf (x : U32) (Q : Vector Bool n) : Prop := ∀ j, x.val.testBit j = Q.getD j false

/-- The crate lists the signers in order. -/
structure SidOf (id : Digest) (s : sharing.Sharing) (sid : Sid (protocol P seeded n t corrupt)) : Prop where
  named : sid.name = bits id.val
  signers : ∃ Q, SetOf s.holders Q ∧ sid.signers = members _ Q
  sizes : s.threshold.val = t ∧ 0 < t ∧ n ≤ 32
  wellFormed : sid.wellFormed

inductive RuleOf (id : Digest) (s : sharing.Sharing) : rule.Rule → Protocol.Rule (protocol P seeded n t corrupt) → Prop where
  | overlap : RuleOf id s .Overlap .large
  | allot {q Q} : rule.allotted id s = ok q → SetOf q Q → RuleOf id s .Allot (.fixed Q)
  | external : RuleOf id s .External .log

/-- The key share and the record are what honest signer `i` holds for session `sid` of the game. -/
structure Holds (k : key.KeyShare) (r : record.Record) (id : Digest) (ring : (protocol P seeded n t corrupt).Keyring)
    (s : State (protocol P seeded n t corrupt)) (sid : Sid (protocol P seeded n t corrupt)) (i : Fin n) : Prop where
  set : Set P k.public_key.params
  me : k.me.val = i ∧ i ∈ sid.signers ∧ i ∉ corrupt
  session : SidOf id r.sharing sid
  coins : ∃ pub rest coins, s.sessions.lookup sid = some ((pub, rest), coins) ∧ PrefixOf r.prefix pub ∧
    coins[i] = prf.coins (dig r.seed) (pkOf P k.public_key, sid, i)
  pairs : ∀ j ∈ sid.signers, ∃ x, k.pair_keys.val[j.val]? = some x ∧
    (j ∉ corrupt → j ≠ i → ring.lookup (.pair (Protocol.pair _ i j)) = some (dig x))

/-! ## Records -/

/-- What `from_bytes` tests. -/
def Fits (k : key.KeyShare) (r : record.Record) : Prop :=
  r.sharing.holders.val < 2 ^ k.parties.val ∧ r.sharing.threshold = k.threshold ∧
  k.threshold.val ≤ (List.range 32).countP r.sharing.holders.val.testBit

def StoresRecord : Prop := ∀ P k sources id r (pub : Pub P), Set P k.public_key.params → k.parties.val ≤ 32 →
  Fits k r → PrefixOf r.prefix pub →
  ∃ b, r.to_bytes sources id = ok b ∧ record.Record.from_bytes k sources id b.deref = ok (.Ok r)

/-- Any bytes are read or refused. A record is read only from its own encoding, which ends with a hash of the sources,
the name and the rest. -/
def ReadsRecord : Prop := ∀ P k sources id (b : Slice U8), Set P k.public_key.params → k.parties.val ≤ 32 →
  ∃ o, record.Record.from_bytes k sources id b = ok o ∧ ∀ r, o = .Ok r →
  Fits k r ∧ (∃ b', r.to_bytes sources id = ok b' ∧ b'.val = b.val) ∧ bits (b.val.drop 437) =
    tagged "tmqom record" (sources.val.map (bits ·.val) ++ [bits id.val, bits (b.val.take 437)]) 128

/-- A record is loaded exactly from a store of this key share, and both rounds pass on an error in loading. -/
def LoadsRecord : Prop := ∀ P S (inst : Store S) (k : key.KeyShare) store sources id, Set P k.public_key.params → ∃ f : Digest,
  bits f.val = tagged "tmqom share" [tagged "tmqom group" [keyLabel (pkOf P k.public_key), bits k.group.val,
    byte k.parties.val ++ byte k.threshold.val] 256, byte k.me.val] 256 ∧
  (∀ r, record.Record.load inst k store sources id = ok (.Ok r) ↔ ∃ b, inst.owner store = ok (.Ok f) ∧
    inst.read store id = ok (.Ok b) ∧ record.Record.from_bytes k sources id b.deref = ok (.Ok r)) ∧
  ∀ e, record.Record.load inst k store sources id = ok (.Err e) → ∀ q msg ticket,
    sign.consent inst k store sources id q msg = ok (.Err e) ∧ sign.release inst k store sources id msg ticket = ok (.Err e)

/-- Neither round answers without a record, and round 1 not without a binding. -/
def NeedsRecord : Prop := ∀ S (inst : Store S) k store sources id q msg ticket,
  (∀ x, sign.consent inst k store sources id q msg = ok (.Ok x) →
    (∃ r, record.Record.load inst k store sources id = ok (.Ok r)) ∧ ∃ y u, inst.bind store id y = ok (.Ok u)) ∧
  ∀ x, sign.release inst k store sources id msg ticket = ok (.Ok x) →
    ∃ r, record.Record.load inst k store sources id = ok (.Ok r)

/-- The rows that a signer gives the MPC are its coins in the game, and the pads lie at the stated places. -/
def Expands : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt (k : key.KeyShare) seed id s
    (sid : Sid (protocol P seeded n t corrupt)) (i : Fin n), Set P k.public_key.params → SidOf id s sid → k.me.val = i →
  let c := prf.coins (dig seed) (pkOf P k.public_key, sid, i)
  ∃ a b rows, record.ticket_pads s = ok a ∧ record.table_pads s k.public_key.params = ok b ∧
  a.start.val = 7 ∧ a.end = b.start ∧ b.end.val = b.start.val + P.entries ∧ record.Seed.expand seed k id ⟨0#usize, b.end⟩ = ok rows ∧
  rows.val = c.δ.toList ++ [c.β] ++ pick (ticketRows sid.signers) c.s ++ pick (tableRows P) c.p

/-- The allotted quorum, a function of the name and the signers, has `t` of them. -/
def Allots : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt id s (sid : Sid (protocol P seeded n t corrupt)),
  SidOf id s sid → ∃ q Q, rule.allotted id s = ok q ∧ SetOf q Q ∧ isQuorum _ sid Q ∧ (members _ Q).length = t

/-- The premises of the rounds can be met: by any record that passes the tests, names this signer and holds the hash states
of a public part, with any other holders corrupt. -/
def Occurs : Prop := ∀ P seeded [DecidableEq (PK P)] corrupt k r id (pub : Pub P) (i : Fin 32),
  Set P k.public_key.params → k.parties.val ≤ k.pair_keys.length → 0 < k.threshold.val → Fits k r → PrefixOf r.prefix pub →
  k.me.val = i → r.sharing.holders.val.testBit i → i ∉ corrupt →
  ∃ ring s, ∃ sid : Sid (protocol P seeded 32 k.threshold.val corrupt), Holds k r id ring s sid i

/-! ## The rounds -/

/-- The signer answers as in the game if the rule allows the quorum and the store binds the name to the digest.
It does not call `bind` for a request that it refuses on other grounds, since that call need not return. -/
def Consents : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt D w,
  let G := protocol P seeded n t corrupt
  ∀ S (inst : Store S) k store sources id r ring s (sid : Sid G) i rule q Q (msg : Slice U8) Y (y : Digest) bind,
  let pk := pkOf P k.public_key
  let known := (((G.members Q).filter (· ∈ corrupt)).map fun j =>
    prf.mask (dig k.pair_keys.val[j.val]!) (pk, sid, Q, Y)).foldr plus zeros
  record.Record.load inst k store sources id = ok (.Ok r) → Holds k r id ring s sid i →
  RuleOf id r.sharing r.rule rule → SetOf q Q →
  Gives D ((scheme P).others (bound pk (bits msg.val))) Y → bits y.val = vecBits Y →
  (G.approves rule [] sid i Q Y ∧ Q[i] ∧ G.isQuorum sid Q → inst.bind store id y = ok bind) →
  ∃ o a, sign.consent inst k store sources id q msg = ok o ∧
  Replies D pk w ring s (.round1 sid i Q (bits msg.val) known) a ∧
  (value o).map (fun x => (x.party, x.values.val)) =
    if G.approves rule [] sid i Q Y ∧ (value bind).isSome then a.map fun v => (k.me, wordOf sid.signers v) else none

/-- The signer answers as in the game. It refuses where the game, for want of an admissible counter, gives no values. -/
def Releases : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt D w,
  let G := protocol P seeded n t corrupt
  ∀ S (inst : Store S) k store sources id r ring s (sid : Sid G) i (msg : Slice U8) (ticket : sign.Ticket) (a : Vector K 4),
  record.Record.load inst k store sources id = ok (.Ok r) → Holds k r id ring s sid i → ticket.a.val = a.toList →
  ∃ o z, sign.release inst k store sources id msg ticket = ok o ∧
  Replies D (pkOf P k.public_key) w ring s (.round2 sid i (bits msg.val) a ticket.mac) z ∧
  (value o).map (fun x => (x.1.party, x.1.values.val)) = (z.filter (· ≠ [])).map fun v => (k.me, v)

end Refine.Mqom
