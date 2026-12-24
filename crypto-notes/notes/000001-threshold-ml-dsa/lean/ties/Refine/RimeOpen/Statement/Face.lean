import Refine.RimeOpen.Statement.Fair
import Refine.Rime.Statement.Host
/-! # The face of the open form

The public OpenSigner and OpenCoordinator stand in open_link.rs and link.rs. They wrap the calls of Statement/Calls and Statement/Judge, here named
inner. The claims say that each public call returns on all incoming bytes that leave room, at states that the crate made, and they fix its whole result
by that of the inner call: which tests come first, which bytes go in, which head goes on, and what the coordinator keeps. The coordinator keeps the list
of parties, the handles that wait, the reply that is due from each signer, and at most one batch.

This file carries no bound. Statement/Framed carries the bound on forgery to the public calls of the signer, and no game runs those of the coordinator. The table is the tie's own
and is joined to no model of the list. No claim gives a chance that two heads meet, and none says that a head shows its sender.
The clauses on sparing take a batch in which Fair seats the signer, and Statement/FaceRun states the sparing for whole runs of public calls, on premises of its own.
The timer is the host's: an empty reply to a request says that it ended. No claim bounds how long a batch stays open or how often a party is named. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α β : Type}
abbrev Text := alloc.vec.Vec U8

/-! ## The signer -/
/-- The inner call returns. The result r is its refusal, or P holds of its value. -/
def Wrapped (inner : Result (Res α)) (r : Res β) (P : α → Prop) : Prop :=
  ∃ r₀, inner = ok r₀ ∧ match r₀ with | .Err e => r = .Err e | .Ok z => P z
variable [X : rime.Ext] (O : Oracles φ κ) (g : Group (G φ κ))
/-- The claims on the signer x, which holds the share a of the group g. A state is one that R relates to the model, or one of another key or party. -/
structure SignerFace (R : Links φ κ) (x : OpenSigner) (a : Held (G φ κ)) : Prop where
  shows : x.group = session.Signer.group x.x ∧ x.party = session.Signer.party x.x ∧
    (∀ f, x.acknowledge f = confirm.Signer.acknowledge x.x f) ∧
    (∀ r : open_link.OpenRequest, r.signers = open.OpenRequest.impl.signers r.q ∧ r.ctx = open.OpenRequest.context r.q ∧
      r.msg = open.OpenRequest.message r.q) ∧ ∀ p : open_link.OpenPair, p.request = ok p.r
  offer : ∀ (q : Slice U8) f, x.offer q f ⦃ r => if q.length ≠ 32 then Refuses r .malformed else
    Wrapped (open.Signer.open_offer x.x f) r fun z =>
      Gives r fun w => w.1 = z.1 ∧ bytes w.2.val = Host.head O g.gid (number a.i) .Offer (bytes q.val) ++ bytes z.2.val ⦄
  commit : ∀ c (q : Slice U8) f, (∃ o, R.offer g a c o) ∨ ¬ owns c.owner g a → x.commit c q f ⦃ r =>
    Wrapped (open.Signer.open_commit x.x c q f) r fun z => Gives r fun w => w.1 = z.1 ∧ w.2.1 = z.2.1 ∧
      bytes w.2.2.val = Host.head O g.gid (number a.i) .Commit (bytes q.val) ++ bytes z.2.2.val ⦄
  /-- The calls that read a request form the head on its bytes, and the state keeps it until the approval. -/
  read : ∀ c (q : Slice U8), (∃ k, R.committed g a c k) ∨ ¬ owns c.owner g a → Room q.length →
    x.read_reveal c q ⦃ r => Wrapped (open.Signer.read_open_reveal x.x c q) r fun z =>
      Gives r fun w => w.q = z ∧ bytes w.head.val = Host.head O g.gid (number a.i) .Reveal (bytes q.val) ⦄ ∧
    x.read_pair c q ⦃ r => Wrapped (open.Signer.read_open_pair x.x c q) r fun z =>
      Gives r fun w => w.r.q = z.1 ∧ w.other = z.2 ∧ bytes w.r.head.val = Host.head O g.gid (number a.i) .Pair (bytes q.val) ⦄
  reveal : ∀ (y : open_link.OpenRequest) id s c m, (∃ k u pick cms padded ctx M, R.request g a y.q k (.reveal u pick cms padded ctx M)) ∨ ¬ owns y.q.c.owner g a →
    x.reveal y id s c m ⦃ r => Wrapped (open.Signer.open_reveal x.x y.q id s c m) r fun z =>
      Gives r fun w => w.1 = z.1 ∧ w.2.val = y.head.val ++ z.2.val ⦄ ∧
    ∀ other, x.reveal_and_sign ⟨y, other⟩ id s c m ⦃ r => Wrapped (open.Signer.open_reveal_and_sign x.x y.q id s c m other.deref) r fun z =>
      Gives r fun w => w.val = y.head.val ++ z.val ⦄
  sign : ∀ w (q : Slice U8), (∃ k cn, R.revealed g a w k cn) ∨ ¬ owns w.c.owner g a → x.sign w q ⦃ r =>
    Wrapped (open.Signer.open_sign x.x w q) r fun z =>
      Gives r fun v => bytes v.val = Host.head O g.gid (number a.i) .Sign (bytes q.val) ++ bytes z.val ⦄

/-! ## What the coordinator keeps -/
/-- For a signer: a request whose reply is due, or a value that stands in place of a reply. -/
inductive Wait | due (step : host.Step) (q : Bytes) | held (v : Bytes)
/-- The request that goes out, which is empty if no reply is due. -/
def Wait.request : Wait → Bytes | .due _ q => q | .held _ => []
/-- The list, the handle of each party (empty if none waits), the parties whose handles were dropped since the last offers, the
suspects of the last end, what stands for each signer, the open batch, and the counts of the last batch. -/
structure Table (ℓ : Line) where
  (order : List (Fin ℓ.n)) (handle : Fin ℓ.n → Bytes) (gone suspects : Finset (Fin ℓ.n)) (waits : Option (Fin ℓ.n → Wait))
  (batch : Option OpenSession) (counts : U64 × U64)
/-- The parties that a word names. -/
def parts (ℓ : Line) (s : U16) : Finset (Fin ℓ.n) := Finset.univ.filter fun j => s.val.testBit j.val
namespace Table
variable (u : Table ℓ)
/-- The first T parties of the list sign. Requests and replies stand in their rising order. -/
def signers : Finset (Fin ℓ.n) := (u.order.take ℓ.t).toFinset
def slot (v : List Text) (j : Fin ℓ.n) : Bytes := entry v (listOf u.signers) j
def Lists (v : List Text) (f : Fin ℓ.n → Bytes) : Prop := Each v (listOf u.signers) f
/-- The bytes b hold a value behind the head of the reply that is due from j. -/
def Answers (j : Fin ℓ.n) (b : Bytes) : Prop :=
  j ∈ u.signers ∧ ∃ w ∈ u.waits, ∃ step q, w j = .due step q ∧ 64 < b.length ∧ Host.head O g.gid (j.val + 1) step q <+: b
/-- There is a reply for each entry, and each is empty or answers. -/
def Fits (v : List Text) : Prop := v.length = (if u.waits.isSome then ℓ.t else 0) ∧ ∀ j ∈ u.signers, u.slot v j = [] ∨ u.Answers O g j (u.slot v j)
/-- The value of signer j: the bytes after the head, or the value that is held. -/
def value (v : List Text) (j : Fin ℓ.n) : Bytes := u.waits.elim [] fun w => match w j with | .due .. => (u.slot v j).drop 64 | .held x => x
/-- The strings w hold the values f, or nothing if there is no entry. -/
def Holds (w : Slice Text) (f : Fin ℓ.n → Bytes) : Prop := if u.waits.isSome then u.Lists w.val f else w.val = []
/-- The signers' handles become the values f that have 64 bytes, but for parties whose handles were dropped. -/
def keep (f : Fin ℓ.n → Bytes) : Table ℓ :=
  { u with handle := fun j => if j ∈ u.signers then (if j ∉ u.gone ∧ (f j).length = 64 then f j else []) else u.handle j }
def forget (P : Finset (Fin ℓ.n)) : Table ℓ := { u with gone := u.gone ∪ P, handle := fun j => if j ∈ P then [] else u.handle j }
/-- The end of a batch or of its offers. The named parties go to the end of the list in their order, and lose their handles. -/
def ended (convicted suspects : Finset (Fin ℓ.n)) : Table ℓ := let P := convicted ∪ suspects
  { u.forget P with order := u.order.filter (· ∉ P) ++ u.order.filter (· ∈ P), waits := none, suspects := suspects }
/-- What a refusal e leaves, where s are the suspects. -/
def failed (e : rime.Abort) (s : Finset (Fin ℓ.n)) : Table ℓ := match e with
  | .Party j => u.ended (Finset.univ.filter fun i => i.val + 1 = j.val) ∅ | .Nobody => u.ended ∅ s | _ => u
/-- Two signers: Reveal is due from own, which is party i, and from j on the request q, and b is empty or answers for i. -/
def Early (own : U16) (b : Bytes) (i j : Fin ℓ.n) (q : Bytes) : Prop := u.batch.isSome ∧ u.signers = {i, j} ∧ i ≠ j ∧ own.val = i.val + 1 ∧
  (∃ w ∈ u.waits, (∃ q', w i = .due .Reveal q') ∧ w j = .due .Reveal q) ∧ (b = [] ∨ u.Answers O g i b)
/-- The reply that is due from j holds Reveal and Sign. -/
def Peer (j : Fin ℓ.n) : Prop := j ∈ u.signers ∧ ∃ w ∈ u.waits, ∃ q, w j = .due .Pair q
end Table

/-! ## The coordinator -/
section
variable (F : OpenCoordinator → Table ℓ → Prop) (k : OpenCoordinator) (u : Table ℓ)
/-- The batch x is closed: its counts are kept, and k holds the table u with no batch. -/
def Closed (x : OpenSession) : Prop := ∃ c, OpenSession.attempts x = ok c ∧ F k { u with batch := none, counts := c }
/-- A refusal e at the session x. A conviction and Abort::Nobody end the batch, and another refusal leaves it open. -/
def Failed (e : rime.Abort) (x : OpenSession) : Prop := if e matches .Party _ ∨ e = .Nobody
  then ∃ s, OpenSession.suspects x = ok s ∧ Closed F k (u.failed e (parts ℓ s)) x else F k { u with batch := some x }
/-- The inner call returns. The result r is its refusal, after which k is as Failed says, or P holds of its value and session. -/
def Inner (inner : Result (Res α × OpenSession)) (r : Res β) (P : α → OpenSession → Prop) : Prop :=
  ∃ r₀ x, inner = ok (r₀, x) ∧ match r₀ with | .Err e => r = .Err e ∧ Failed F k u e x | .Ok z => P z x
/-- A call on the replies v. With no open batch, or with a reply that neither answers nor is empty, it refuses and changes nothing. -/
def Turn (v : Slice Text) (r : Res β) (k' : OpenCoordinator) (P : OpenSession → Prop) : Prop :=
  if u.batch = none ∨ ¬ u.Fits O g v.val then Refuses r .refused ∧ k' = k else ∀ x ∈ u.batch, P x
end
/-- The claims on the coordinator of the group y, where J relates sessions to the records of Judges, and F relates the coordinator to its table. -/
structure DeskFace (J : OpenSession → Record φ κ → Prop) (F : OpenCoordinator → Table ℓ → Prop) (y : group.Group) : Prop where
  new : ∀ order : Slice U16, OpenCoordinator.new y order ⦃ r =>
    ((∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → nats order.val ≠ l.map (·.val + 1)) → Refuses r .refused) ∧
    ∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → nats order.val = l.map (·.val + 1) →
      Gives r (F · ⟨l, fun _ => [], ∅, ∅, none, none, (0#u64, 0#u64)⟩) ⦄
  /-- The list holds each party once, the open batch is a session of Judges on the first T parties, and with no batch only handles and empty values are held. -/
  sound : ∀ k u, F k u → u.order.Perm (List.finRange _) ∧ (∀ j, u.handle j = [] ∨ (u.handle j).length = 64) ∧
    (∀ x ∈ u.batch, ∃ t, J x t ∧ t.S.1 = u.signers) ∧
    (u.batch = none → ∀ w ∈ u.waits, ∀ j ∈ u.signers, ∀ z, w j = .held z → z = [] ∨ z.length = 64)
  shows : ∀ k u, F k u → k.order ⦃ o => nats o.val = u.order.map (·.val + 1) ⦄ ∧ k.signers ⦃ s => s.val = setNo u.signers ⦄ ∧
    k.is_open = ok u.batch.isSome ∧ k.suspects ⦃ s => s.val = setNo u.suspects ⦄ ∧ k.attempts = ok u.counts ∧
    ∀ (j : U16) (b : Slice U8), k.answers y j b ⦃ a => a = true ↔ ∃ i : Fin ℓ.n, j.val = i.val + 1 ∧ u.Answers O g i (bytes b.val) ⦄
  /-- Between offer and begin, a signer whose channel has closed gives no handle. -/
  forget : ∀ k u s, F k u → k.forget s ⦃ k' => F k' { u.forget (parts ℓ s) with
    waits := if u.batch.isSome then u.waits else u.waits.map fun w j => if j ∈ parts ℓ s then .held [] else w j } ⦄
  /-- A round of offers ends only by begin. -/
  offer : ∀ k u (names : Slice (Array U8 32#usize)), F k u → k.offer y names ⦃ r k' =>
    if u.batch.isSome ∨ u.waits.isSome ∨ names.length ≠ ℓ.t then Refuses r .refused ∧ k' = k else
      let w (j : Fin ℓ.n) : Wait := if u.handle j = [] then .due .Offer ((names.val.map key).getD ((listOf u.signers).idxOf j) 0).bytes else .held (u.handle j)
      Gives r (fun out => u.Lists out.val fun j => (w j).request) ∧ F k' { u with waits := some w, gone := ∅ } ⦄
  /-- A batch spends the handles of its signers. On a conviction or Abort::Nobody the handles that came are kept, and on Abort::Nobody signers with none are the suspects. -/
  begin : ∀ k u (v : Slice Text) salts, F k u → (∀ b ∈ v.val, Room b.val.length) → k.begin y v salts ⦃ r k' =>
    if u.batch.isSome ∨ ¬ u.Fits O g v.val then Refuses r .refused ∧ k' = k else
      ∃ w s r₀, u.Holds w (u.value v.val) ∧ (s : U16).val = setNo u.signers ∧ OpenSession.begin y s w salts = ok r₀ ∧ match r₀ with
        | .Ok z => r = .Ok z.2 ∧ F k' { u.keep fun _ => [] with waits := some fun j => .due .Commit (u.slot z.2.val j), batch := some z.1 }
        | .Err .Refused => r = .Err .Refused ∧ k' = k
        | .Err e => r = .Err e ∧ F k' ((u.keep (u.value v.val)).failed e (u.signers.filter fun j => u.value v.val j = [])) ⦄
  committed : ∀ k u v, F k u → k.committed y v ⦃ r k' => Turn O g k u v r k' fun x => ∃ w, u.Holds w (u.value v.val) ∧
    Inner F k' u (OpenSession.committed x y w) r fun out x' =>
      r = .Ok () ∧ F k' { u.keep (u.slot out.val) with waits := none, batch := some x' } ⦄
  reveal : ∀ k u ctx (msg : Slice U8) aud, F k u → Room (msg.length + 2 ^ 22) → k.reveal y ctx msg aud ⦃ r k' =>
    if u.batch = none then Refuses r .refused ∧ k' = k else ∀ x ∈ u.batch, Inner F k' u (OpenSession.reveal x y ctx msg aud) r fun out x' =>
      r = .Ok out ∧ F k' { u with waits := some fun j => .due .Reveal (u.slot out.val j), batch := some x' } ⦄
  /-- Two signers: the value of own is held for revealed, and the peer's reply is due on the new request. -/
  pair : ∀ k u (own : U16) (b : Slice U8), F k u → k.request_pair y own b ⦃ r k' =>
    ((∀ i j q, ¬ u.Early O g own (bytes b.val) i j q) → Refuses r .refused ∧ k' = k) ∧
    ∀ i j q, u.Early O g own (bytes b.val) i j q → ∀ x ∈ u.batch, ∃ q' c : Slice U8, bytes q'.val = q ∧ Room q'.length ∧ c.val = b.val.drop 64 ∧
      Inner F k' u (host.OpenSession.request_pair x y own q' c) r fun out x' => r = .Ok out ∧
        F k' { u with waits := some fun l => if l = i then .held (bytes c.val) else .due .Pair (bytes out.val), batch := some x' } ⦄
  /-- The peer's value is cut into its Reveal value of 4,867 bytes and its Sign value, which is held for signed. -/
  revealed : ∀ k u v, F k u → k.revealed y v ⦃ r k' => Turn O g k u v r k' fun x =>
    ((∀ j, ¬ u.Peer j) → ∃ w, u.Holds w (u.value v.val) ∧ Inner F k' u (OpenSession.revealed x y w) r fun out x' =>
      Gives r (·.val = out.val) ∧ F k' { u with waits := some fun j => .due .Sign (u.slot out.val j), batch := some x' }) ∧
    ∀ j, u.Peer j → let b := u.value v.val j
      if 0 < b.length ∧ b.length < 4867 then ∃ l : U16, l.val = j.val + 1 ∧ r = .Err (.Party l) ∧ Failed F k' u (.Party l) x else
      ∃ w, u.Holds w (Function.update (u.value v.val) j (b.take 4867)) ∧ Inner F k' u (OpenSession.revealed x y w) r fun out x' =>
        Gives r (fun z => u.Lists z.val (Function.update (u.slot out.val) j [])) ∧
        F k' { u with waits := some fun l => if l = j then .held (b.drop 4867) else .due .Sign (u.slot out.val l), batch := some x' } ⦄
  /-- The batch ends. With no signature, the suspects of the session are named. -/
  signed : ∀ k u v, F k u → k.signed y v ⦃ r k' => Turn O g k u v r k' fun x => ∃ w, u.Holds w (u.value v.val) ∧
    Inner F k' u (OpenSession.signed x y w) r fun sig x' => r = .Ok sig ∧
      ∃ s, OpenSession.suspects x' = ok s ∧ Closed F k' (u.ended ∅ (if sig.isSome then ∅ else parts ℓ s)) x' ⦄
  /-- A call with the group of another key is refused, and changes nothing. -/
  foreign : ∀ k u (y' : group.Group) names v salts ctx msg aud own b, F k u → dig y'.gid ≠ g.gid →
    k.answers y' own b ⦃ a => a = false ⦄ ∧ k.offer y' names ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.begin y' v salts ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧ k.committed y' v ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.request_pair y' own b ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧ k.revealed y' v ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.signed y' v ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.reveal y' ctx msg aud ⦃ r k' => Refuses r .refused ∧ k' = k ⦄

/-! ## Whom the public calls spare -/
/-- If the bytes from party i answer, they hold the value m. If a value is held for i, it is m. -/
def Table.Brings (u : Table ℓ) (v : List Text) (i : Fin ℓ.n) (m : Bytes) : Prop :=
  ∀ w ∈ u.waits, match w i with | .due .. => u.Answers O g i (u.slot v i) → (u.slot v i).drop 64 = m | .held z => z = m
/-- At a batch whose session is one of which Fair speaks, and where bytes under the head that is due and held values are the replies of party i, no public call
convicts it, whatever other bytes come from it and whatever the others send. No clause here carries these premises from one call to the next. -/
structure FaceSpares (F : OpenCoordinator → Table ℓ → Prop) (x : session.Signer) (y : group.Group) (i : Fin ℓ.n) (S : SignerSet (G φ κ)) : Prop where
  begin : ∀ k u o h (v : Slice Text) salts, F k u → u.signers = S.1 → (∀ b ∈ v.val, Room b.val.length) → Offered x o h →
    (u.Answers O g i (u.slot v.val i) → (u.slot v.val i).drop 64 = h) → k.begin y v salts ⦃ r _ => Spared r i ⦄
  committed : ∀ k u z c m (v : Slice Text), F k u → u.signers = S.1 → u.batch = some z → Seated x y i S z (.commit c m) → u.Brings O g v.val i m →
    k.committed y v ⦃ r _ => Spared r i ⦄
  beside : ∀ k u z w m l (b : Slice U8), F k u → u.signers = S.1 → u.batch = some z → Seated x y i S z w →
    ((l : U16).val = i.val + 1 → u.Answers O g i (bytes b.val) → ∃ w', w = .reveal w' m ∧ (bytes b.val).drop 64 = m) →
    k.request_pair y l b ⦃ r _ => Spared r i ⦄
  revealed : ∀ k u z w m (v : Slice Text), F k u → u.signers = S.1 → u.batch = some z → Seated x y i S z (.reveal w m) → ¬ u.Peer i →
    u.Brings O g v.val i m → k.revealed y v ⦃ r _ => Spared r i ⦄
  paired : ∀ k u z own m m' (v : Slice Text), F k u → u.signers = S.1 → u.batch = some z → Seated x y i S z (.both own m m') → u.Peer i →
    u.Brings O g v.val i (m ++ m') → k.revealed y v ⦃ r _ => Spared r i ⦄
  signed : ∀ k u z m (v : Slice Text), F k u → u.signers = S.1 → u.batch = some z → Seated x y i S z (.sign m) → u.Brings O g v.val i m →
    k.signed y v ⦃ r _ => Spared r i ⦄
  /-- A signer that has no reply is spared if no bytes from it answer and no value is held for it. -/
  mute : ∀ k u z a (v : Slice Text), F k u → u.signers = S.1 → u.batch = some z → Begun y i S z a → u.Brings O g v.val i [] →
    k.committed y v ⦃ r _ => Spared r i ⦄ ∧ k.revealed y v ⦃ r _ => Spared r i ⦄ ∧ k.signed y v ⦃ r _ => Spared r i ⦄
  unasked : ∀ k u z a (l : U16) (b : Slice U8), F k u → u.batch = some z → Begun y i S z a →
    (l.val = i.val + 1 → ¬ u.Answers O g i (bytes b.val)) → k.request_pair y l b ⦃ r _ => Spared r i ⦄

omit X
/-- **The public calls wrap the inner ones**, under all relations for which the claims of Refines hold. -/
def Faces : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ), Computes φ O →
  ∀ (p : Description (G φ κ)) (d : Slice U8) (R : KeyLinks φ κ), Keys O p d R →
    (∀ S (x : OpenSigner) g a, R.signer x.x g a → Signs O S x.x g a → SignerFace O g S x a) ∧
    ∀ y g J, R.group y g → Judges O g J y → ∃ F, DeskFace O g J F y ∧ ∀ x i S, Fair x y i S → FaceSpares O g F x y i S
end Rime.Tie.OpenTie
