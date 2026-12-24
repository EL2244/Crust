import Refine.MoulinSealed.Statement.Inner
/-! # The wrapper and the model's process agree around a pair of inner steps -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig) {P V : Type}

/-- The batch s mirrors the live process a, which waits for a reply: the same taggers, hashes, round and due sum. -/
structure Mirrors (a : Proc G) (s : sealed.party.Prepare P) (L H : List (Party G)) : Prop where
  (among : Among R i keys s.inner L H) (tagging : L.toFinset = taggers a.t a.depth) (begun : 1 ≤ a.depth)
  (th : a.th = digest s.inner.early.ch.view) (rid : a.rid = digest s.inner.early.ch.session) (round : s.inner.early.ch.round.val = a.depth + 1)
  (due : Waits s.layer (dueAt R i keys a)) (live : a.live = true) (waits : a.waits = true) (sound : s.failed = false)
/-- The same before the first reply. -/
structure Begins (a : Proc G) (s : sealed.party.Prepare P) (L H : List (Party G)) : Prop where
  (among : Among R i keys s.inner L H) (parties : L.toFinset = a.t.parties) (fresh : a.depth = 0 ∧ a.past = []) (early : s.inner.stage matches .Early _)
  (round : s.inner.early.ch.round.val = 1) (due : Waits s.layer none) (live : a.live = true) (sound : s.failed = false)
/-- The bytes incoming code a reply that passes the outer tests, and the inner round on it has the value q. -/
structure Hands (I : prepare.Program P) (s : sealed.party.Prepare P) (incoming : Slice U8) (r : Broadcast G) (handed : Bool → Party G → Vals)
    (tags : Party G → Sessions.Mac) (sum : Option Mark) (list : Party G → Dig) (q : Outcome (Step (Option sign.Batch)) × prepare.Prepare P) : Prop where
  own : list i = R.asks i keys hedge (.hash (.part handed tags sum))
  inner : letI := R.X.ext; ∃ inner cut tail, Wrapped R (bytes incoming.val) inner handed tags sum list ∧ R.common r = (unframe inner).1 ∧ Cuts incoming cut inner ∧
    bytes tail.val = R.listed.flatMap (fun j => List.ofFn (list j)) ∧ prepare.Prepare.round I (onChannel s.inner { s.inner.early.ch with tail := tail }) cut = .ok q
section
variable (D : Sealed.Form G V) (l : Sessions.Shares G) (a : Proc G) (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Sessions.Mac)
  (list : Party G → Dig)
/-- The model's next hash, its inner step on a reply, and the process after it. -/
def nextHash : Dig := R.asks i keys hedge (.hash (.view a.th r (Sealed.only (taggers a.t a.depth) list)))
def innerStep : Sessions.Out G × Sessions.Memory G := let th := nextHash R i keys hedge a r list
  R.runs i keys hedge (a.inner i D l (R.runs i keys hedge (a.coins i r.sid)) a.th th 0 (.inr (.reply r handed tags)))
def nextProc : Proc G := { a with th := nextHash R i keys hedge a r list, past := r :: a.past, memory := (innerStep R i keys hedge D l a r handed tags list).2 }
end
/-- The inputs of a batch have the same effect on both sides, if the two inner steps agree in kind, in the bytes that they send, in the
identifier and in the place of the commit point. The hashes, the round and the seating follow. -/
structure JoinClaim (I : prepare.Program P) (D : Sealed.Form G V) (l : Sessions.Shares G) : Prop where
  /-- The first reply: the message leaves in the clear, tied to no byte of the model's word, and the batch mirrors the process. The reading
  gives the identifier its value. -/
  begins : letI := R.X.ext; ∀ armed a s L H incoming nonces list m p', Begins R i keys a s L H → R.listed = L → nonces i = a.nonce →
    Hands R i keys hedge I s incoming {} 0 0 none list (.Ok (.Send m), p') →
    R.asks i keys hedge (.hash (.rid a.t (Sealed.only a.t.parties nonces))) = digest p'.early.ch.session →
    ∃ w b, R.runs i keys hedge (a.take i D l armed (.first nonces list)) = some (w, b) ∧ (∀ z, w ≠ .sealed z) ∧ b.first = b.th ∧
      sealed.party.Prepare.round I s incoming ⦃ x => x.1 = .Ok (.Send m) ∧ (b.memory.batch.isSome → b.waits → Mirrors R i keys b x.2 L H) ⦄
  /-- A first reply with a false own hash, or with a changed own nonce on which the inner round fails. The nonces are tied to no byte
  of the reply, so the second case takes each first reply on which the inner round fails. -/
  drops : letI := R.X.ext; ∀ armed a s L H (incoming : Slice U8) nonces list, Begins R i keys a s L H → R.listed = L →
    ((∃ inner, Wrapped R (bytes incoming.val) inner 0 0 none list) ∧ list i ≠ R.asks i keys hedge (.hash (.part 0 0 none)) ∨
      nonces i ≠ a.nonce ∧ ∃ e p', Hands R i keys hedge I s incoming {} 0 0 none list (.Err e, p')) →
    R.runs i keys hedge (a.take i D l armed (.first nonces list)) = some (.nothing, { a with live := false }) ∧
      sealed.party.Prepare.round I s incoming ⦃ x => (∃ e, x.1 = .Err e) ∧ x.2.failed = true ∧ Over x.2.inner ⦄
  /-- A later reply that fails an outer test. -/
  refuses : letI := R.X.ext; ∀ armed a s L H (incoming : Slice U8) inner r handed tags sum list, Mirrors R i keys a s L H → R.listed = L →
    Wrapped R (bytes incoming.val) inner handed tags sum list → sum.isSome = (dueAt R i keys a).isSome →
    list i ≠ R.asks i keys hedge (.hash (.part handed tags sum)) ∨ sum ≠ dueAt R i keys a →
    R.runs i keys hedge (a.take i D l armed (.reply r handed tags sum list)) = some (.nothing, { a with live := false }) ∧
      sealed.party.Prepare.round I s incoming ⦃ x => (∃ e, x.1 = .Err e) ∧ x.2.failed = true ∧ Over x.2.inner ⦄
  /-- A reply on which both inner steps send. -/
  seals : letI := R.X.ext; ∀ armed a s L H incoming r handed tags list q m u,
    let y := innerStep R i keys hedge D l a r handed tags list; let b := nextProc R i keys hedge D l a r handed tags list
    let last := i ∉ a.t.signers ∧ commits y.2
    Mirrors R i keys a s L H → R.listed = L → Hands R i keys hedge I s incoming r handed tags (dueAt R i keys a) list q → r.request.1 = [] →
    y.1.1 = .sent u → q.1 = .Ok (if last then .Done none m else .Send m) → bytes m.val = b.bytes i D u (R.asks i keys hedge (.seeds a.source a.first)) y.1.2 →
    y.2.batch.isSome → (after s.inner L H).toFinset = taggers b.t b.depth →
    sealed.party.Prepare.round I s incoming ⦃ x => ∃ z out,
      R.runs i keys hedge (a.take i D l armed (.reply r handed tags (dueAt R i keys a) list)) = some (.sealed z, { b with live := ¬ last }) ∧
      x.1 = .Ok (if last then .Done none out else .Send out) ∧ bytes out.val = closedBytes z ∧
      if last then x.2.failed = true ∧ Over x.2.inner else b.waits → Mirrors R i keys b x.2 (after s.inner L H) H ⦄
  /-- A reply on which both inner steps fail or complain. The code may complain where the model says nothing. -/
  aborts : letI := R.X.ext; ∀ armed a s L H incoming r handed tags list e p', let y := innerStep R i keys hedge D l a r handed tags list
    Mirrors R i keys a s L H → R.listed = L → Hands R i keys hedge I s incoming r handed tags (dueAt R i keys a) list (.Err e, p') →
    (r.request.1 ≠ [] ∨ match y.1.1 with | .sent _ => False | .complaint j => Names e (.complaint j) | _ => ¬ ready y.2) →
    (∃ w b, R.runs i keys hedge (a.take i D l armed (.reply r handed tags (dueAt R i keys a) list)) = some (w, b) ∧ b.live = false ∧
      (w = .nothing ∨ ∃ j, w = .complaint j ∧ Names e w)) ∧
      sealed.party.Prepare.round I s incoming ⦃ x => x.1 = .Err e ∧ x.2.failed = true ∧ Over x.2.inner ⦄
  /-- The last reply: nothing is sent, and the ready batch holds the model's hash, from which online phases start. -/
  ready : letI := R.X.ext; ∀ armed a s L H incoming r handed tags list t m p',
    let y := innerStep R i keys hedge D l a r handed tags list; let b := nextProc R i keys hedge D l a r handed tags list
    Mirrors R i keys a s L H → R.listed = L → Hands R i keys hedge I s incoming r handed tags (dueAt R i keys a) list (.Ok (.Done (some t) m), p') →
    r.request.1 = [] → (∀ u, y.1.1 ≠ .sent u) → (∀ j, y.1.1 ≠ .complaint j) → ready y.2 →
    R.runs i keys hedge (a.take i D l armed (.reply r handed tags (dueAt R i keys a) list)) = some (.nothing, b) ∧ m.val = [] ∧
      digest t.ch.view = b.th ∧ digest t.ch.session = b.rid ∧ sealed.party.Prepare.round I s incoming ⦃ x => x.1 = .Ok (.Done (some t) m) ∧ x.2.failed = true ⦄
  /-- Handed tags. -/
  handed : letI := R.X.ext; ∀ armed a s L H (tags : Slice U8) marks, Mirrors R i keys a s L H → 2 ≤ a.depth →
    bytes tags.val = (others L.toFinset i).flatMap (fun j => List.ofFn (marks j)) → sealed.party.Prepare.handed I s tags ⦃ e =>
      ∃ w, R.runs i keys hedge (a.take i D l armed (.handed marks)) = some (w, { a with live := false }) ∧ Names e w ⦄
  /-- The end before the first reply: nothing is said. -/
  unbegun : letI := R.X.ext; ∀ armed a s L H rest, Begins R i keys a s L H → s.inner.early.ch.rest = .ok rest →
    R.runs i keys hedge (a.take i D l armed .stop) = none ∧ sealed.party.Prepare.disclose I s ⦃ x => x = none ⦄
  /-- The end after the first reply and before the commit point, if both sides disclose the same bytes. -/
  stops : letI := R.X.ext; ∀ armed a s L H rest (m : Octets), let ask := R.asks i keys hedge
    Mirrors R i keys a s L H → L.toFinset = a.t.parties → ¬ ((a.memory.phases 0).isSome ∨ commits a.memory) → s.inner.early.ch.rest = .ok rest →
    prepare.Prepare.disclose I s.inner = .ok (some m) → 48 + m.val.length ≤ 2 ^ 25 →
    bytes m.val = disclosure ((places a.t i).map (ask (.seeds a.source a.first))) ((partners a.t i).map fun j => ask (.runKey j a.rid)) →
    ∃ z, R.runs i keys hedge (a.take i D l armed .stop) = some (.sealed z, { a with live := false }) ∧
      sealed.party.Prepare.disclose I s ⦃ x => x.map (bytes ·.val) = some (closedBytes z) ⦄
  /-- The end where both sides have passed the commit point: nothing is said. -/
  late : letI := R.X.ext; ∀ armed a s L H rest, Mirrors R i keys a s L H → (a.memory.phases 0).isSome ∨ commits a.memory →
    ¬ s.inner.stage matches .Early _ → s.inner.early.ch.rest = .ok rest →
    R.runs i keys hedge (a.take i D l armed .stop) = none ∧ sealed.party.Prepare.disclose I s ⦃ x => x = none ⦄
end Refine.MoulinSealed
