import Refine.GraupelReshare.Statement.Calls
/-! # A participant of the crate takes the model's steps

A Rust state holds one run of a machine c with its key store g. Each claim takes any state under its relation and any
incoming bytes. On bytes that encode a message of the model, the call gives the reply, the state and the keys of
greet or advance, or the abort that names the failed test. On all other bytes it gives the abort for malformed input,
or in round 4 that for a false tag, as unread says, or in round 7 that for a bad task if the machine holds a share.
The claims compare values. They do not show in which order a call
forms them, such as the test of tags before the first stream in round 4.
In f x ⦃ r => P r ⦄ the call f x returns some r for which P r holds, so it neither panics nor runs forever. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open graupel (Abort)

/-- The calls, the line of committees with their keys, and the loaded table. Each threshold is 2 or more, as the crate
asks, while the model also admits 1. -/
structure Setting where
  {E : Evaluator} {L : Line} {Eng : Type}
  (X : graupel_reshare.Ext) (M : Mlkem) (F : Prims E L Capsule) (W : (z : Oracles) → z.Ans)
  (ek : Seat L → Capsule)
  (kems : Kems X M) (hashes : Hashes X fun x => F.hash (.inr x)) (weighs : Weighs X W) (prfs : Prfs X F.prf)
  (sizes : ∀ r : L.Place, 2 ≤ L.t r ∧ L.t r ≤ L.n r ∧ L.n r ≤ 128)
  (valid : ∀ s : Seat L, s.2.val < L.n s.1 → M.valid (ek s))
  (apart : ∀ s s' : Seat L, s.2.val < L.n s.1 → s'.2.val < L.n s'.1 → ek s = ek s' → s = s')
  (table : Table) (loaded : graupel.table.Table Eng) (ring : IsRing loaded.ring)
  (zero : ∀ z : Fin 3, ∃ c ∈ loaded.zero_rows.val[z.val]?, HoldsCiphertext c (zeroRow table z))
  (key_id : ∀ (g : graupel.key.GroupKey) x, bytes g.public_key.val = table.pk.encode → g.table = loaded.hash →
    bytes x.val = groupBytes g → X.hash_key_id x ⦃ d =>
      dig d = F.hash (.inr (.group table.toPublished g.threshold.val g.parties.val (dig g.handle))) ⦄)

/-- The old signers and the new parties of a request. -/
def members {L : Line} (q : Request L) : Finset Number := {k | q.Old k ∨ q.New k}
/-- GroupKey::id gives h. -/
def Named (X : graupel.Ext) (g : graupel.key.GroupKey) (h : Digest) : Prop :=
  ∀ x : Slice U8, bytes x.val = groupBytes g → X.hash_key_id x ⦃ d => dig d = h ⦄

/-- What a new party keeps for the mark, as bytes: handle, number, count, tags sent and tags expected. Each number can be read. -/
def keptBytes (x : graupel_reshare.NewStored) : Bytes :=
  bytes x.handle.val ++ [byte x.party, .ofNat 256 (x.sent.val.length / 32)] ++ bytes x.sent.val.val ++ bytes x.expected.val.val
def KeptOk (x : graupel_reshare.NewStored) : Prop := ∃ n < 256, 0 < n ∧ x.sent.val.length = 32 * n ∧ x.expected.val.length = 32 * n

/-- One of the names, in the form of graupel::mark::name, has the hash d of a committee and the number of party i. -/
def Taken (y : Slice (Str 129#usize)) (d : Digest) (i : Party) : Prop :=
  ∃ n ∈ y.val, Are ((n.val.drop 64).take 64) d ∧ ∃ p ∈ n.val[128]?, Names p i

namespace Setting
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
/-- The hash of committee r, as the set-up gives it to each machine. -/
def named (r : C.L.Place) : Digest := C.F.hash (.inr (roster (kem := C.M.kem) C.ek r))
/-- A step of machine c on its key store, with the string fresh where it draws. -/
def run {α : Type} (p : Steps C.E C.L Capsule α) (fresh : Seed := 0) : α × Reshare.Ring C.M.kem :=
  value C.W fresh (p.serve (answer (kem := C.M.kem) C.F C.ek c.seat.2) g)

/-! ## Rust values as values of the model -/
/-- The stored share is that of machine c, with the keys of g. -/
def Keeps (k : graupel.key.KeyShare) : Prop := ∃ s ∈ c.held, ShareOk k ∧ Named C.X.toExt k.group s.secrets.handle ∧
  Names k.party c.seat.2 ∧ Limbs 15360 k.share.val.val (coefficient s.secrets.share) ∧
  (∀ j : Party, j.val < k.group.parties.val → j ≠ c.seat.2 → Are ((k.pair_keys.val.val.drop (32 * j)).take 32) (g.held j)) ∧
  Are k.coin_key.val.val (g.held c.seat.2)
/-- The caller's list of names is true for machine c as a party of committee a: it names this place exactly if the machine
holds a share. It may hold any other names. -/
def Stands (y : Slice (Str 129#usize)) (a : C.L.Place) : Prop := Taken y (C.named a) c.seat.2 ↔ c.held.isSome
/-- The request is admitted, and names the group key with the identifier h. -/
def Admitted (k : graupel.key.GroupKey) (h : Digest) (q : Request C.L) : Prop :=
  q.Admits ∧ q.handle = h ∧ k.threshold.val = C.L.t q.old ∧ k.parties.val = C.L.n q.old
/-- The key of the coins of participant me. -/
def coin (me : Number) : Key := if me.val < 128 then g.held c.seat.2 else g.hk
/-- The key that a run keeps for participant k. -/
def keyAt (x : graupel_reshare.Run) (q : Request C.L) (k : Number) : List U8 :=
  (x.keys.val.val.drop (32 * #{j ∈ members q | j < k})).take 32
def HoldsRun (x : graupel_reshare.Run) (o : Role C.L) : Prop :=
  Seats C.ek x.task.old o.q.old ∧ Seats C.ek x.task.new o.q.new ∧ bytes x.task.signers.val = numbers o.q.signers ∧
  o.q.Admits ∧ o.me ∈ members o.q ∧ o.me.party = c.seat.2 ∧ x.place.val = #{j ∈ members o.q | j < o.me} ∧
  nats x.numbers.val = (members o.q).sort.map (·.val + 1) ∧ Are x.lasting.val.val (C.coin c g o.me) ∧
  Are x.fresh.val.val o.fresh ∧ x.keys.val.val.length = 32 * #(members o.q) ∧
  ∀ k ∈ members o.q, k ≠ o.me → ¬ o.q.Keyed o.me k → Are (C.keyAt x o.q k) (g.held k.party)
/-- After round 1: the capsules that were sent, with their secrets. -/
def Greeted (x : graupel_reshare.Run) (host : Str 64#usize) (sent secrets : List U8) (o : Role C.L) (tid nonce : Digest) : Prop :=
  let mine (k : Number) := if o.q.Keyed o.me k then g.sent r k else none
  C.HoldsRun c g x o ∧ dig x.task.id = tid ∧ nonce = C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .nonce tid) ∧
  Are host.val g.dk ∧ On (o.q.Keyed o.me) mine ∧ bytes sent = row ((entries mine).map (·.1)) ∧
  bytes secrets = row ((entries mine).map (·.2))
/-- From round 2 on: the identifier of the run, and its keys. -/
def Joined (x : graupel_reshare.Run) (o : Role C.L) (rid : Digest) : Prop :=
  C.HoldsRun c g x o ∧ dig x.id = rid ∧ ∀ k, o.q.Keyed o.me k → Are (C.keyAt x o.q k) (g.made r k)
/-- An old signer's share. -/
def Deals (share : List U32) (o : Role C.L) : Prop :=
  o.me.val < 128 ∧ Limbs 15360 share (coefficient (c.held.elim 0 (·.secrets.share)))
/-- A new party, and the key that moves to it. -/
def Takes (k : graupel.key.GroupKey) (o : Role C.L) : Prop :=
  128 ≤ o.me.val ∧ bytes k.public_key.val = C.table.pk.encode ∧ k.table = C.loaded.hash

def OldGreeted (x : graupel_reshare.OldGreeted) : Prop := ∃ o tid nonce, c.runs r = .greeted o tid nonce ∧
  C.Greeted c g r x.run x.host.val x.sent.val x.secrets.val.val o tid nonce ∧ C.Deals c x.share.val.val o
def OldJoined (x : graupel_reshare.OldJoined) : Prop := ∃ o rid, c.runs r = .joined o rid ∧
  C.Joined c g r x.run o rid ∧ C.Deals c x.share.val.val o
def NewGreeted (x : graupel_reshare.NewGreeted) : Prop := ∃ o tid nonce, c.runs r = .greeted o tid nonce ∧
  C.Greeted c g r x.run x.host.val x.sent.val x.secrets.val.val o tid nonce ∧ C.Takes x.group o
def NewJoined (x : graupel_reshare.NewJoined) : Prop := ∃ o rid, c.runs r = .joined o rid ∧
  C.Joined c g r x.run o rid ∧ C.Takes x.group o
def NewAdded (x : graupel_reshare.NewAdded) : Prop := ∃ o rid p b, c.runs r = .added o rid p b ∧
  C.Joined c g r x.run o rid ∧ C.Takes x.group o ∧ Limbs 15400 x.point.val.val (flat p) ∧
  b = C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .bytes rid)
def NewWeighed (x : graupel_reshare.NewWeighed) : Prop := ∃ o rid view p w, c.runs r = .weighed o rid view p w ∧
  C.Joined c g r x.run o rid ∧ C.Takes x.group o ∧ Limbs 15400 x.point.val.val (flat p) ∧ dig x.view = view ∧
  ints x.weights.val = (List.ofFn w).flatMap List.ofFn
def NewListed (x : graupel_reshare.NewListed) : Prop := ∃ o rid view share v, c.runs r = .listed o rid view share v ∧
  C.Joined c g r x.run o rid ∧ C.Takes x.group o ∧ Limbs 15360 x.share.val.val (coefficient share) ∧ dig x.view = view ∧
  bytes x.list.val = listBytes v

/-! ## The claims -/
/-- **Round 1 at an old signer.** The share must have been stored with the old committee, which lists the host's key. -/
def StartsOld : Prop := c.names = C.named → ∀ k (host : Str 64#usize) old new (x : Slice U8) (seed : Str 48#usize) b s, C.Keeps c g k →
  s ∈ c.held → Are host.val g.dk → Seats C.ek old c.seat.1 → Seats C.ek new b →
  (∀ h S, let q : Request C.L := ⟨c.seat.1, h, S, b⟩
    let Fits := C.Admitted k.group s.secrets.handle q ∧ c.role q = some (oldNo c.seat.2) ∧
      dig k.committee = C.named c.seat.1 ∧ k.order.val = c.seat.1.val ∧ C.ek c.seat = C.M.ek g.dk
    let y := C.run c g (greet c r q (oldNo c.seat.2)) (fixed 48 seed.val)
    bytes x.val = taskOf C.named q → @graupel_reshare.start_old C.X k host old new x seed ⦃ out => match out with
      | .Ok (st, m) => Fits ∧ said y.1.1 = some (bytes m.val) ∧ C.OldGreeted y.1.2 y.2 r st
      | .Err e => e = .BadTask ∧ ¬ Fits ⦄) ∧
  ((∀ h S, bytes x.val ≠ taskOf C.named ⟨c.seat.1, h, S, b⟩) →
    @graupel_reshare.start_old C.X k host old new x seed ⦃ out => out = .Err .BadTask ⦄)

/-- **Round 1 at a new party.** On a true list of names it refuses if the machine holds a share, as the model does. -/
def StartsNew : Prop := c.names = C.named → ∀ (host : Str 64#usize) (lasting : Str 32#usize) (index : U8) names k old new
    (x : Slice U8) (seed : Str 48#usize) a id, Are host.val g.dk → Are lasting.val g.hk → Named C.X.toExt k id →
  bytes k.public_key.val = C.table.pk.encode → C.Stands c names c.seat.1 → Seats C.ek old a → Seats C.ek new c.seat.1 →
  let call := @graupel_reshare.start_new C.X _ host lasting index names k C.loaded old new x seed
  (k.table ≠ C.loaded.hash → call ⦃ out => out = .Err .WrongTable ⦄) ∧ (k.table = C.loaded.hash →
    (∀ h S, let q : Request C.L := ⟨a, h, S, c.seat.1⟩
      let Fits := C.Admitted k id q ∧ c.role q = some (newNo c.seat.2) ∧ C.ek c.seat = C.M.ek g.dk
      let y := C.run c g (greet c r q (newNo c.seat.2)) (fixed 48 seed.val)
      Names index c.seat.2 → bytes x.val = taskOf C.named q → call ⦃ out => match out with
        | .Ok (st, m) => Fits ∧ said y.1.1 = some (bytes m.val) ∧ C.NewGreeted y.1.2 y.2 r st ∧ st.group = k
        | .Err e => e = .BadTask ∧ ¬ Fits ⦄) ∧
    ((∀ h S, bytes x.val ≠ taskOf C.named ⟨a, h, S, c.seat.1⟩) ∨ index.val = 0 ∨ 128 < index.val →
      call ⦃ out => out = .Err .BadTask ⦄))

/-- A step on a message that Fits describes: the call gives the model's reply and a state under Next, or the abort
that kind names, where the model drops the run. Other bytes give the abort other, which is that for malformed input
unless a claim names another. -/
def Advances {σ : Type} (call : Result (core.result.Result σ Abort)) (Fits : Msg Capsule → Prop) (sent : σ → List U8)
    (Next : Core C.E C.L → Reshare.Ring C.M.kem → σ → Prop) (kind : Msg Capsule → Abort)
    (other : Abort := .Malformed) : Prop :=
  (∀ m, Fits m → let y := C.run c g (advance c r m)
    call ⦃ out => match out with
      | .Ok z => said y.1.1 = some (bytes (sent z)) ∧ Next y.1.2 y.2 z
      | .Err e => y.1.1 = .dropped ∧ e = kind m ⦄) ∧
  ((∀ m, ¬ Fits m) → call ⦃ out => out = .Err other ⦄)
/-- The request and the number of run r. -/
def role : Option (Role C.L) := match c.runs r with
  | .idle => none
  | .greeted o .. | .joined o _ | .added o .. | .weighed o .. | .listed o .. => some o
/-- The bytes x are a message that has the shape due in run r. -/
def Encodes (x : Bytes) (m : Msg Capsule) : Prop := ∃ o ∈ C.role c r, match m with
  | .greetings u caps => On (· ∈ members o.q) u ∧ On (o.q.Keyed o.me) caps ∧ x = row (entries u) ++ row (entries caps)
  | .tags t => On (fun k => (o.q.New k ∨ o.q.Old k ∧ o.me.val < 128) ∧ k ≠ o.me) t ∧ x = row (entries t)
  | .points p t => On (fun k => o.q.Old k ∧ k ≠ o.me) t ∧
      On (fun j => j ∈ o.q.signers ∧ o.me.party ∉ Reshare.low (C.L.t o.q.new)) p ∧ x = row (entries t) ++ pointsBytes p
  | .bytes b => On (·.val < C.L.n o.q.new) b ∧ x = row (entries b)
  | .lists l => On (·.val < C.L.n o.q.new) l ∧ x = listsBytes l

/-- **Round 2.** -/
def Joins : Prop :=
  (∀ st (x : Slice U8), C.OldGreeted c g r st → C.Advances c g r (@graupel_reshare.OldGreeted.join C.X st x)
    (fun m => (∃ u caps, m = .greetings u caps) ∧ C.Encodes c r (bytes x.val) m) (·.2.val)
    (fun c' g' z => C.OldJoined c' g' r z.1) fun _ => .OwnEntryChanged) ∧
  ∀ st (x : Slice U8), C.NewGreeted c g r st → C.Advances c g r (@graupel_reshare.NewGreeted.join C.X st x)
    (fun m => (∃ u caps, m = .greetings u caps) ∧ C.Encodes c r (bytes x.val) m) (·.2.val)
    (fun c' g' z => C.NewJoined c' g' r z.1 ∧ z.1.group = st.group) fun _ => .OwnEntryChanged
/-- **Round 3.** The message holds a tag for each new party, and then the points under their pads. The call takes the
state, and the model ends the run with its keys as they were. -/
def Hands : Prop := ∀ st (x : Slice U8), C.OldJoined c g r st →
  C.Advances c g r (@graupel_reshare.OldJoined.deal C.X st C.loaded.ring x)
    (fun m => (∃ t, m = .tags t) ∧ C.Encodes c r (bytes x.val) m) (·.val)
    (fun c' g' _ => c' = c.put r .idle ∧ g' = g) fun _ => .BadTag
/-- The abort of round 4 on bytes that encode no message. The code tests the length, then the tags, and reads the points
last. So bytes of the due length with a point out of range fail at the tags if these are false, and the kind of the
abort shows whether they hold. A tag has 32 bytes, and a point 323,400, which is 21 for each of its 15,400 values. -/
def unread (x : Bytes) : Abort := match c.runs r with
  | .joined o rid =>
    let due (k : Number) := if o.q.Old k then some (C.F.prf (g.made r k) (.tag (o.tagIn rid .dealt rid k k))) else none
    if x.length = (32 + if o.me.party ∈ Reshare.low (C.L.t o.q.new) then 0 else 323400) * #o.q.signers ∧
      x.take (32 * #o.q.signers) ≠ row (entries due) then .BadTag else .Malformed
  | _ => .Malformed
/-- **Round 4.** The party adds its points only if each old signer's tag on the dealing holds. -/
def Adds : Prop := ∀ st (x : Slice U8), C.NewJoined c g r st →
  C.Advances c g r (@graupel_reshare.NewJoined.add C.X st C.loaded.ring x)
    (fun m => (∃ p t, m = .points p t) ∧ C.Encodes c r (bytes x.val) m) (·.2.val)
    (fun c' g' z => C.NewAdded c' g' r z.1 ∧ z.1.group = st.group) (fun _ => .BadTag) (C.unread c g r (bytes x.val))
/-- **Round 5.** -/
def Weighs : Prop := ∀ st (x : Slice U8), C.NewAdded c g r st →
  C.Advances c g r (@graupel_reshare.NewAdded.weigh C.X st x)
    (fun m => (∃ b, m = .bytes b) ∧ C.Encodes c r (bytes x.val) m) (·.2.val)
    (fun c' g' z => C.NewWeighed c' g' r z.1 ∧ z.1.group = st.group) fun _ => .OwnEntryChanged
/-- **Round 6.** Another table than the key's is refused first. -/
def Lists : Prop := ∀ st (x : Slice U8),
  (∀ tb : graupel.table.Table C.Eng, tb.hash ≠ st.group.table →
    @graupel_reshare.NewWeighed.list C.X _ st tb x ⦃ out => out = .Err .WrongTable ⦄) ∧
  (C.NewWeighed c g r st → C.Advances c g r (@graupel_reshare.NewWeighed.list C.X _ st C.loaded x)
    (fun m => (∃ t, m = .tags t) ∧ C.Encodes c r (bytes x.val) m) (·.2.val)
    (fun c' g' z => C.NewListed c' g' r z.1 ∧ z.1.group = st.group) fun _ => .BadTag)
/-- The first test of round 7 on the lists that fails. -/
def failed : Msg Capsule → Abort := fun m => match c.runs r, m with
  | .listed o _ _ _ v, .lists l => 
    let T := C.L.t o.q.new
    let at' (a : ZQ) := ∑ j with j.val < T, basis point {j | j.val < T} a j • (l j).getD 0
    if l o.me.party ≠ some v then .OwnEntryChanged
    else if ∃ k : Party, k.val < C.L.n o.q.new ∧ (l k).getD 0 ≠ at' (point k) then .SharesInconsistent else .SharesFalse
  | _, _ => .Malformed
/-- **Round 7.** On a true list of names a machine that holds a share refuses all bytes. The new share has the new sizes
and committee, and no mark. The party keeps its handle and number, the tags that it sent, and those that the other new parties owe it. -/
def Stores : Prop := ∀ st names (x : Slice U8) o, C.NewListed c g r st → C.Stands c names o.q.new → o ∈ C.role c r →
  C.Advances c g r (@graupel_reshare.NewListed.store C.X st C.loaded.ring names x)
    (fun m => (∃ l, m = .lists l) ∧ C.Encodes c r (bytes x.val) m) (·.2.2.val.val)
    (fun c' g' (k, kept, m) => C.Keeps c' g' k ∧ k.group.threshold.val = C.L.t o.q.new ∧
      k.group.parties.val = C.L.n o.q.new ∧ k.group.public_key = st.group.public_key ∧ k.group.table = st.group.table ∧
      k.order.val = o.q.new.val ∧ dig k.committee = C.named o.q.new ∧ k.origin = st.group.handle ∧ k.mark = false ∧
      (∀ l, C.Encodes c r (bytes x.val) (.lists l) → dig k.group.handle = C.F.hash (.inr (.handle (dig st.view) l))) ∧
      (kept.handle = k.group.handle ∧ kept.party = k.party) ∧ kept.sent = m ∧ KeptOk kept ∧ kept.expected.val.length = 32 * (C.L.n o.q.new - 1) ∧
      bytes kept.expected.val.val = row (entries fun j =>
        if o.q.New j ∧ j ≠ o.me then
          some (C.F.prf (g.made r j) (.tag (o.tagIn (dig st.run.id) .stored (dig kept.handle) j j))) else none))
    (fun m => if c.held.isSome then .BadTask else C.failed c r m) (if c.held.isSome then .BadTask else .Malformed)
end Setting

/-- A committee within the sizes, whose keys pass the crate's test (the checks of FIPS 203 and the test for blank keys). -/
def Sound (M : Mlkem) (x : graupel_reshare.Committee) : Prop :=
  2 ≤ x.threshold.val ∧ x.threshold.val ≤ x.keys.length ∧ x.keys.length ≤ 128 ∧ ∀ k ∈ x.keys.val, ∃ ek, Are k.val ek ∧ M.valid ek
/-- **Committees** that are not sound, in which a key stands twice, or whose order number does not rise start no run. The claim covers up to 1,024 keys of up to
4,096 bytes in a committee, and at the coordinator up to 65,536 bytes of signers. -/
def Setting.RefusesCommittees (C : Setting) : Prop := ∀ (old new : graupel_reshare.Committee) (x : Slice U8) host seed,
  (∀ y ∈ [old, new], y.keys.length ≤ 2 ^ 10 ∧ ∀ k ∈ y.keys.val, k.length ≤ 2 ^ 12) →
  ¬ (Sound C.M old ∧ Sound C.M new ∧ (old.keys.val ++ new.keys.val).Nodup ∧ old.order.val < new.order.val) →
  (∀ k id, Named C.X.toExt k.group id →
    @graupel_reshare.start_old C.X k host old new x seed ⦃ out => out = .Err .BadTask ⦄) ∧
  (∀ lasting index names k id, Named C.X.toExt k id → k.table = C.loaded.hash →
    @graupel_reshare.start_new C.X _ host lasting index names k C.loaded old new x seed ⦃ out => out = .Err .BadTask ⦄) ∧
  ∀ k id, Named C.X.toExt k id → x.length ≤ 2 ^ 16 →
    @graupel_reshare.Coordinator.start C.X k old new x ⦃ out => out = .Err .BadTask ⦄
/-- **The mark** is set on a share of the record's handle, number and size once the expected tags come, unless their last 16 bytes are zero
(by hand, a chance of 2 ^ -128 for each new party of an honest run, which no claim counts). A refusal leaves the share as it was. The call
does not compare committee, order, public key or table, and the test of the number stops mix-ups and no writer. -/
def Marks : Prop :=
  (∀ x, KeptOk x → graupel_reshare.NewStored.encode x ⦃ y => bytes y.val.val = keptBytes x ⦄) ∧
  (∀ y : Slice U8, graupel_reshare.NewStored.decode y ⦃ out => match out with
    | .Ok x => KeptOk x ∧ keptBytes x = bytes y.val
    | .Err e => e = .Malformed ∧ ∀ x, KeptOk x → keptBytes x ≠ bytes y.val ⦄) ∧
  (∀ x, graupel_reshare.NewStored.impl.sent x ⦃ y => y.val = x.sent.val.val ⦄) ∧
  ∀ x k (y : Slice U8), Sizes k.group → graupel_reshare.NewStored.finish x k y ⦃ out => out =
    if k.group.handle ≠ x.handle ∨ k.party ≠ x.party ∨ x.expected.val.length ≠ 32 * (k.group.parties.val - 1) then (.Err .BadTask, k)
    else if y.length ≠ x.expected.val.length ∨ AllZero (x.expected.val.val.drop (x.expected.val.length - 16)) then (.Err .Malformed, k)
    else if y.val ≠ x.expected.val.val then (.Err .BadTag, k) else (.Ok (), { k with mark := true }) ⦄
/-- A stored share is a share for the steps of signing, with the keys of the key store. -/
def Signs : Prop := ∀ (C : Setting) c g k (S : Refine.Graupel.Setting), C.Keeps c g k → S.X = C.X.toExt →
  (∀ s ∈ c.held, S.p.handle = s.secrets.handle ∧ S.p.share = s.secrets.share) → S.p.id = c.seat.2 → S.p.keys = g.held →
  k.group.threshold.val = S.p.T → k.group.parties.val = S.p.N → bytes k.group.public_key.val = S.p.table.pk.encode →
  S.file = (if k.mark then 255 :: List.ofFn (S.R (reportBytes k)) else []) → S.HoldsShare k

/-- **The test of a place**, which other crates call too. -/
def TestsPlaces : Prop := ∀ y (a : Str 64#usize) p i, Names p i →
  graupel_reshare.place_taken y a p ⦃ b => (b ↔ Taken y (dig a) i) ⦄
/-- Each round of a participant refines the model's step. The refusal of committees and the mark meet a specification of their own, since the model tests
neither the sizes nor the keys of a committee and has no mark. A stored share is a share for signing. -/
def Participants : Prop := (∀ (C : Setting) c g r, c.table = C.table → C.StartsOld c g r ∧ C.StartsNew c g r ∧
  C.Joins c g r ∧ C.Hands c g r ∧ C.Adds c g r ∧ C.Weighs c g r ∧ C.Lists c g r ∧ C.Stores c g r) ∧
  (∀ C : Setting, C.RefusesCommittees) ∧ Marks ∧ Signs
end Refine.GraupelReshare
