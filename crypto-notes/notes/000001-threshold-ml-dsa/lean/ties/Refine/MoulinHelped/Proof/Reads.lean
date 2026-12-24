import Refine.MoulinHelped.Core.Proof.Pack.Forms
import Refine.MoulinHelped.Proof.Eval
import Rust.MoulinMajority.Types
open Common MoulinMajority MoulinHelped
/-! # How the values of group.rs, wire.rs and channel.rs are read -/
noncomputable section
namespace Refine.Helped
open Rust hiding le slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_core moulin_majority
variable {G : Setup} (X : Tables)

/-- The parties of a session by place, and the place of a party. -/
def partyList (t : MoulinHelped.Task G) : List (Party G) := t.partyList ++ t.receiverList
def placeOf (t : MoulinHelped.Task G) (j : Party G) : ℕ := (partyList t).idxOf j
def placesOf (t : MoulinHelped.Task G) (l : List (Party G)) : List ℕ := l.map (placeOf t)
/-- Block p of a row of blocks of w bytes. -/
def blockAt (w p : ℕ) (row : Bytes) : Bytes := (row.drop (w * p)).take w
def kindOf : MoulinHelped.Task G → group.Kind
  | .keygen _ => .KeyGen | .batch _ _ K => if K.slots = 0 then .Plain else .Packed | .reshare .. => .Reshare
/-- What each lemma may use of a task: the setup and the task pass their tests, and words have 64 bits. -/
structure Sound (t : MoulinHelped.Task G) : Prop where (setup : G.Ok) (task : t.Ok) (wide : System.Platform.numBits = 64)
structure GroupIs (g : group.Group) (t : MoulinHelped.Task G) : Prop where
  (sound : Sound t) (kind : g.kind = kindOf t) (old : nats g.old.val = t.partyList.map G.point) (new : g.new.val = #t.receivers)
  (f : g.f.val = t.f) (newF : g.new_f.val = match t with | .reshare _ _ ρ => G.f ρ | _ => 0) (k : g.k.val = t.slots)
  (holders : nats g.holders.val = placesOf t (t.holders.sort (· ≤ ·))) (joining : nats g.joining.val = t.receiverList.map G.point)

/-- A vector of values or of so many bytes. -/
abbrev Shape := (Bool × ℕ) ⊕ ℕ
def ShapeIs (v : pack.Vector) : Shape → Prop
  | .inl x => FormIs v x | .inr n => OctetsIs v n
def ShapesAre (l : List pack.Vector) (s : List Shape) : Prop := List.Forall₂ ShapeIs l s
/-- The form of party j's entry in the field f of round n + 1. A piece of a deal or of ciphertexts stands for one receiver. -/
def entryShape (t : MoulinHelped.Task G) (n : ℕ) (j : Party G) : MoulinHelped.Field G → List Shape
  | .nonces => [.inr 64] | .ciphertexts .. => [.inr 1568] | .deal b => (dealForm t b).map .inl
  | .sum _ f | .toCoordinator _ f => f.map .inl | f@(.list _) | f@(.echo ..) => (f.entry t j).map .inl | .batched _ x => [.inl x]
  | .octets _ => [.inr (if n = 0 then 192 * t.candidates else if n = 1 then 192 * (t.partners j).length else 64 * t.audits)]
  | .word m => [.inr m] | .image m => [.inl (true, m)] | .clear m => [.inl (false, m)]
  | .packed m => (packing t j m {}).map fun x => .inl x.1
def routeOf : MoulinHelped.Field G → wire.Route
  | .nonces | .list _ => .List | .ciphertexts .. | .deal _ => .Hand | .sum .. => .Sum | .echo .. => .Echo | .batched .. => .Spread
  | .toCoordinator .. | .octets _ => .Tell | .word _ | .image _ | .clear _ => .Word | .packed _ => .Give
/-- The code's field c is the field f of the link l's waiting round. -/
structure FieldIs (l : Link G) (c : wire.Field) (f : MoulinHelped.Field G) : Prop where
  route : c.route = routeOf f
  called : match f with
    | .echo w .. | .batched w _ => bytes c.name.val = text w ++ l.picks
    | _ => True
  senders : nats c.from.val = placesOf l.task (f.senders l.task)
  entry : List.Forall₂ (fun e j => ShapesAre e.val (entryShape l.task l.n j f)) c.entry.val (partyList l.task)
  targets : List.Forall₂ (fun e j => nats e.val = placesOf l.task (f.targets l.task j)) c.to.val (partyList l.task)
  given : List.Forall₂ (fun e j => ShapesAre e.val (match f with | .packed _ => (f.pieceAt l.task j).1.map .inl | _ => []))
    c.given.val (partyList l.task)
def FieldsAre (l : Link G) (cs : List wire.Field) : Prop := List.Forall₂ (FieldIs l) cs l.fields

/-- Fields whose entries stand in the common part one by one, and fields with tags. -/
def isListed : MoulinHelped.Field G → Bool | .nonces | .list _ | .echo .. => true | _ => false
def isTagged : MoulinHelped.Field G → Bool | .echo .. | .batched .. => true | _ => false
/-- The bytes of a form. -/
def shapeSize (s : List Shape) : ℕ := (s.map fun | .inl x => Form.size [x] | .inr n => n).sum
/-- What the lemmas on one field use of a row of fields. -/
structure Fit (l : Link G) (fs : List (MoulinHelped.Field G)) : Prop where
  sound : Sound l.task
  few : fs.length ≤ 8
  senders : ∀ f ∈ fs, (f.senders l.task).Nodup ∧ f.senders l.task ⊆ partyList l.task
  targets : ∀ f ∈ fs, ∀ i, (f.targets l.task i).Nodup ∧ f.targets l.task i ⊆ partyList l.task ∧ i ∉ f.targets l.task i
  small : ∀ f ∈ fs, ∀ j, (entryShape l.task l.n j f).length ≤ 8 ∧ shapeSize (entryShape l.task l.n j f) ≤ 2 ^ 32 ∧
    (f.pieceAt l.task j).1.length ≤ 8 ∧ (f.pieceAt l.task j).1.size + (f.pieceAt l.task j).2 ≤ 2 ^ 32
/-- What the lemmas on the wire use of the fields of a round. roundOk gives it for each round of each session. -/
structure RoundOk (l : Link G) : Prop extends Fit l l.fields where
  nodup : l.fields.Nodup
  /-- Each kind of field that the model finds by its kind stands once at most. -/
  once : ∀ p ∈ ([isListed, (· matches .sum ..), (· matches .word _), (· matches .image _ | .clear _), (· matches .packed _),
    (· matches .batched .. | .deal false), (· matches .batched .. | .deal true), (· matches .word _ | .image _ | .clear _),
    (· matches .toCoordinator .. | .batched ..)] : List (MoulinHelped.Field G → Bool)), (l.fields.filter p).length ≤ 1
  spread : ∀ w x, .batched w x ∈ l.fields → l.task.receivers = ∅ ∧ l.task.slots = 0
  /-- The sums of round 4 of resharing stand as two fields in the code, and have lemmas of their own. -/
  sums : ∀ s f, .sum s f ∈ l.fields → l.task.receivers = ∅
  rounds : l.fields ≠ [] → l.n ≤ l.start + 32
instance {l : Link G} : CoeOut (RoundOk l) (Fit l l.fields) := ⟨RoundOk.toFit⟩
instance {l : Link G} {fs} : CoeOut (Fit l fs) (Sound l.task) := ⟨Fit.sound⟩

/-- Who runs the steps: a party, the coordinator's replay of a party on disclosed keys, or the coordinator's follower,
which holds no point. -/
inductive Role | live | replay | follower deriving DecidableEq
/-- The message (fields, entries) is that of the body b in the state H, which has fixed the counts of the round. The entries
of fields that the party does not send, and all entries of a follower, are free. -/
structure MessageIs (role : Role) (H : Here G) (b : Message G) (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) : Prop where
  fields : FieldsAre H.l m.1.val
  entries : List.Forall₂ (fun (e : alloc.vec.Vec U8) f => role ≠ .follower → H.l.party ∈ f.senders H.l.task →
    bytes e.val = H.entryAt X b f) m.2.val H.l.fields
/-- The channel holds the state H. early says that the session keys stand: a party derives them after its first reply. The code counts rounds from 1 in each
session and phase, and one further past the commit point of a packed batch (skew). -/
structure ChannelIs (role : Role) (early : Bool) (skew : ℕ) (ch : channel.Channel) (H : Here G) : Prop where
  group : GroupIs ch.group H.l.task
  member : H.l.party ∈ partyList H.l.task
  me : ch.me.val = if role = .follower then (partyList H.l.task).length else placeOf H.l.task H.l.party
  session : H.l.n ≠ 0 → bytes ch.session.val = H.l.sid
  view : H.l.n ≠ 0 → bytes ch.view.val = H.l.digest
  round : ch.round.val + H.l.start = H.l.n + 1 + skew
  small : skew ≤ 1
  keys : if role = .live then ch.pair_keys.val.length = 64 * (partyList H.l.task).length ∧
      (∀ j ∈ partyList H.l.task, j ≠ H.l.party → H.keys j ≠ [] → blockAt 64 (placeOf H.l.task j) (bytes ch.pair_keys.val) = H.keys j)
    else ch.pair_keys.val = []
  own : role = .live → H.keys H.l.party = [] → blockAt 64 (placeOf H.l.task H.l.party) (bytes ch.pair_keys.val) = List.replicate 64 0
  runs : role ≠ .follower → early → ch.session_keys.val.length = 64 * (partyList H.l.task).length ∧
    ∀ j ∈ H.l.task.partners H.l.party, blockAt 64 (placeOf H.l.task j) (bytes ch.session_keys.val) = H.runs j
  erased : role = .follower ∨ ¬ early → ch.session_keys.val = []
  tail : ch.tail.val = []
/-- The streams that the party holds are those of its keys, from the first reply on. -/
def Here.Named (H : Here G) : Prop := ∀ j ∈ (partyList H.l.task).erase H.l.party, ∀ u n,
  (H.own.streams j).1 u n = H.arcAt X j H.l.party j u n ∧ (H.own.streams j).2 u n = H.arcAt X j j H.l.party u n
/-- The channel waits for the reply to the last message of H. -/
def Waits (role : Role) (ch : channel.Channel) (H : Here G) : Prop :=
  MessageIs X role H H.l.last (ch.fields, ch.listed) ∧ H.l.fields ≠ []
/-- The party holds a pair key with each other party. -/
def Here.Keyed (H : Here G) : Prop := ∀ j ∈ partyList H.l.task, j ≠ H.l.party → H.keys j ≠ []
/-- What the state H, in which a message has left, must meet for send and take: the step's set of echoes holds the senders
of tags, the symbols of a spread vector are those of the vector, and a party's listed values read back. -/
structure Flies (role : Role) (H : Here G) : Prop where
  ok : RoundOk H.l
  keyed : role = .live → (∃ f ∈ H.l.fields, isTagged f) → H.l.n ≠ 0 ∧ H.Keyed
  echoes : ∀ f ∈ H.l.fields, isTagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ∈ H.echo
  spread : role = .live → ∀ w x, .batched w x ∈ H.l.fields → ∀ j ∈ H.l.task.parties,
    H.l.last.entry j = codeword H.l.task.f (cut (span x) H.l.last.toCoordinator) (G.point j)
/-- The channel takes no further reply. -/
def Closed (ch : channel.Channel) : Prop := ch.fields.val = []

/-- The cut holds the bytes y, and its piece n has the length that sizes gives. -/
def CutIs (c : wire.Cut) (sizes : List ℕ) (y : Bytes) : Prop :=
  bytes c.bytes.val = y ∧ nats c.starts.val = (List.range (sizes.length + 1)).map (fun n => (sizes.take n).sum) ∧ y.length = sizes.sum
/-- The code's reply holds the pieces x that the link l, before the reply, cuts from it. A follower has the common part alone. -/
structure LandedIs (role : Role) (l : Link G) (d : wire.Landed) (x : Cut G) (common : Bytes) : Prop where
  ok : RoundOk l
  fields : FieldsAre l d.fields.val
  shared : CutIs d.common (l.fields.map fun f => sizeOf' (f.common l.task)) common
  cut : ∃ private', l.cut common private' = some x ∧ (role ≠ .follower →
    CutIs d.private (l.fields.map fun f => sizeOf' ((f.sources l.task l.party).map (f.pieceAt l.task ·))) private')
  short : common.length < 2 ^ 32
  bare : role = .follower → CutIs d.private (l.fields.map fun _ => 0) []
/-- Points of both fields. -/
def HoldsBoth (b : alloc.vec.Vec U64 × alloc.vec.Vec U32) (n : ℕ × ℕ) (x : Vals) : Prop := HoldsP b.1.val n.1 x ∧ HoldsQ b.2.val n.2 x
end Refine.Helped
