import Refine.MoulinSealed.Statement.Reads
/-! # The claims on a party's side of the layer -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)
abbrev Octets := alloc.vec.Vec U8
abbrev Outcome (α : Type) := core.result.Result α Abort
def closed (ch : channel.Channel) : channel.Channel := { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ }
def kindByte : group.Kind → Fin 256 | .KeyGen => 1 | .Plain => 2 | .Reshare => 3 | .Packed => 4

/-- The message m leaves as out, sealed among the taggers on the channel's hash. The layer goes from y to y', and waits for the sum of
their tags. -/
def Seals (ch : channel.Channel) (olds news : List (Party G)) (last : Bool) (m out : Bytes) (y y' : sealed.party.Layer) : Prop :=
  let s := tagging ch olds news
  out = closedBytes (R.asks i keys hedge (.close .view (digest ch.view) s last m)) ∧ Waits y' (some (R.due i keys (digest ch.view) s)) ∧ y'.secret = y.secret
/-- The message m is sealed from round 3 on, and leaves as it is before. -/
def Leaves (ch : channel.Channel) (olds news : List (Party G)) (last : Bool) (m out : Bytes) (y y' : sealed.party.Layer) : Prop :=
  if 3 ≤ ch.round.val then Seals R i keys hedge ch olds news last m out y y' else out = m ∧ y' = y
/-- The tests on the outer part of a reply, in their order: the length, the own hash, the sum. A reply that passes gives the inner reply
and the list of hashes. Bytes that are long enough are wrapped in some reading. -/
inductive Tested (due : Option Mark) (y : Bytes) : Abort ⊕ (Bytes × Bytes) → Prop
  | short : y.length < 64 * R.listed.length + (due.elim [] List.ofFn).length → Tested due y (.inl .Malformed)
  | long {inner handed tags sum list} : Wrapped R y inner handed tags sum list → sum.isSome = due.isSome →
      Tested due y (if list i ≠ R.asks i keys hedge (.hash (.part handed tags sum)) then .inl .OwnEntryChanged else if sum ≠ due then .inl .FalseTag
        else .inr (inner, R.listed.flatMap fun j => List.ofFn (list j)))
/-- The layer y has given up its sum, and the channel is closed or holds the list. -/
def Took (ch : channel.Channel) (y : sealed.party.Layer) (o : Abort ⊕ (Bytes × Bytes)) (r : Outcome Usize × sealed.party.Layer × channel.Channel) : Prop :=
  r.2.1 = { y with due := alloc.vec.Vec.new U8 } ∧ match o with
  | .inl a => r.1 = .Err a ∧ r.2.2 = closed ch
  | .inr (inner, list) => ∃ n tail, r.1 = .Ok n ∧ n.val = inner.length ∧ r.2.2 = { ch with tail := tail } ∧ bytes tail.val = list
/-- The channel has a seating, and the message fits a stream. -/
def Holds (ch : channel.Channel) (olds news : List (Party G)) (m : Octets) : Prop := Seated R ch olds news i keys ∧ 48 + m.val.length ≤ 2 ^ 25
/-- The same from round 3 on, where messages are sealed. -/
def Fits (ch : channel.Channel) (olds news : List (Party G)) (m : Octets) : Prop := 3 ≤ ch.round.val → Holds R i keys ch olds news m
/-- The model's word as an abort. -/
def Names (a : Abort) : Word G → Prop | .complaint j => ∃ b, a = .Complaint b ∧ b.val = G.point j | _ => a = .OutOfTurn

/-- The calls of the layer. -/
structure LayerClaim : Prop where
  /-- The draw gives the model's nonce and then its secret. -/
  draw : letI := R.X.ext; ∀ x s kind joins (key : Slice U8), SourceIs x hedge s → bytes key.val = R.key i → R.purpose = [kindByte kind, if joins then 1 else 0] →
    sealed.Source.draw x kind joins key ⦃ r => bytes (show Octets from r).val =
      List.ofFn (R.asks i keys hedge (.nonce s)) ++ List.ofFn (R.point (.secret (R.point (.draw hedge s)) i s.1)) ⦄
  take : letI := R.X.ext; ∀ ch olds news y due (incoming : Slice U8) o, Seated R ch olds news i keys → R.listed = olds ++ news → Waits y due →
    Tested R i keys hedge due (bytes incoming.val) o → y.take ch incoming ⦃ Took ch y o ⦄
  send : letI := R.X.ext; ∀ ch olds news y due last m, Fits R i keys ch olds news m → Waits y due →
    y.send ch last m ⦃ r => Leaves R i keys hedge ch olds news last (bytes m.val) (bytes r.1.val) y r.2 ⦄
  /-- Handed tags get the answer of the model's process a, if a sum is due and the length is right. -/
  handed : letI := R.X.ext; ∀ ch olds news y due (tags : Slice U8), Seated R ch olds news i keys → Waits y due →
    let l := others (olds ++ news).toFinset i
    (due = none ∨ tags.val.length ≠ 48 * l.length → y.handed ch tags ⦃ r => r = .OutOfTurn ⦄) ∧
    ∀ (a : Proc G) marks, due ≠ none → a.th = digest ch.view → taggers a.t a.depth = (olds ++ news).toFinset →
      bytes tags.val = l.flatMap (fun j => List.ofFn (marks j)) →
      y.handed ch tags ⦃ r => ∃ w, R.runs i keys hedge (a.handed i marks) = some (w, { a with live := false }) ∧ Names r w ⦄
  /-- A party with no inner step left moves the hash on and seals an empty message. -/
  idle : letI := R.X.ext; ∀ ch olds news y due last (incoming : Slice U8) o, Seated R ch olds news i keys → R.listed = olds ++ news →
    Waits y (some due) → ch.round.val < 2 ^ 32 → Tested R i keys hedge (some due) (bytes incoming.val) o → y.idle ch last incoming ⦃ r => match o with
      | .inl a => r.1 = .Err a ∧ r.2.2 = closed ch ∧ Waits r.2.1 none
      | .inr (inner, list) => ∃ out, r.1 = .Ok out ∧ r.2.2 = { ch with tail := r.2.2.tail, view := r.2.2.view, round := r.2.2.round } ∧
          bytes r.2.2.tail.val = list ∧ r.2.2.round.val = ch.round.val + 1 ∧ digest r.2.2.view = R.X.hashOf "view" [bytes ch.view.val, (unframe inner).1, list] ∧ Seals R i keys hedge r.2.2 olds news last [] (bytes out.val) y r.2.1 ⦄
  idleEarly : letI := R.X.ext; ∀ ch y last incoming, Waits y none → y.idle ch last incoming ⦃ r => r = (.Err .OutOfTurn, y, ch) ⦄
  /-- The hash after a reply that the inner test accepts is the model's, on the common part and the list. -/
  chains : letI := R.X.ext; ∀ ch ch' incoming landed (c : Slice U8) r list, channel.Channel.test ch incoming = .ok (.Ok landed, ch') → landed.common.all = .ok c →
    bytes c.val = R.common r → bytes ch'.tail.val = R.listed.flatMap (fun j => List.ofFn (list j)) → R.listed ≠ [] → ch'.round.val < 2 ^ 32 →
    ch.take incoming ⦃ q => q.1 = .Ok landed ∧ q.2 = { ch' with view := q.2.view, round := q.2.round } ∧ q.2.round.val = ch'.round.val + 1 ∧
      digest q.2.view = R.asks i keys hedge (.hash (.view (digest ch'.view) r list)) ⦄ ∧
    ∀ task nonces rid, landed.common.at 0#usize = .ok nonces → committee.Task.session task nonces = .ok rid → ch.open task incoming ⦃ q => q.1 = .Ok landed ∧
      q.2 = { ch' with session := rid, view := q.2.view, round := 2#usize } ∧ digest q.2.view = R.asks i keys hedge (.hash (.view (digest rid) r list)) ⦄
  /-- In a batch a rounding party takes the model's seeds on the first hash, and the draw goes. -/
  seeds : letI := R.X.ext; ∀ (P : Type) (I : prepare.Program P) (p : prepare.Prepare P) olds news s rounders n, Seated R p.early.ch olds news i keys →
    p.early.ch.group.rounders = .ok rounders → rounding.candidates p.early.task = .ok n → n.val ≤ 64 →
    bytes (show Octets from p.draw).val = List.ofFn (R.asks i keys hedge (.nonce s)) ++ List.ofFn (R.point (.secret (R.point (.draw hedge s)) i s.1)) →
    prepare.Prepare.draw_seeds I p ⦃ q => q = { p with early := { p.early with seeds := q.early.seeds }, late := q.late, draw := alloc.vec.Vec.new U8 } ∧
      bytes (show Octets from q.early.seeds).val = ((List.finRange 64).filter fun c => p.early.ch.me ∈ rounders.val ∧ c.val < n.val).flatMap fun c =>
        List.ofFn (R.asks i keys hedge (.seeds s (digest p.early.ch.view)) c) ⦄
  /-- In key generation the seed of the wide masks is the first seed on the hash after round 23, and the secret goes. -/
  wide : letI := R.X.ext; ∀ ch olds news y due sv (inner : Slice U8), Seated R ch olds news i keys → Waits y due → ch.round.val = 23 →
    bytes (show Octets from y.secret).val = List.ofFn sv → ch.tail.val ≠ [] → y.wide_seed ch inner ⦃ r => r.2 = { y with secret := alloc.vec.Vec.new U8 } ∧
      digest r.1 = R.point (.seeds sv (R.X.hashOf "view" [bytes ch.view.val, (unframe (bytes inner.val)).1, bytes ch.tail.val]) i) 0 ⦄
  wideElse : letI := R.X.ext; ∀ ch (y : sealed.party.Layer) inner, ch.round.val ≠ 23 ∨ (show Octets from y.secret).val.length ≠ 64 →
    y.wide_seed ch inner ⦃ r => digest r.1 = 0 ∧ r.2 = y ⦄
  source : ∀ seed h (period : U64), sealed.Source.new seed h period ⦃ x => SourceIs x (digest h) (period.val, digest seed) ⦄
  marks : ∀ t : committee.Task, t.parts.val.length < 2 ^ 16 → sealed.sealed_task t ⦃ r =>
    r = { t with sealed := true, parts := r.parts } ∧ owned r.parts.val = owned t.parts.val ++ [text "sealed"] ⦄
  /-- A sealed task ends with the part sealed, and other bytes are refused. -/
  task : letI := R.X.ext; ∀ (y : Slice U8), sealed.inner_task y ⦃ r => match r with
    | .Ok t => bytes y.val = bytes t.val ++ encode [text "sealed"] | .Err a => a = .Task ∧ ¬ encode [text "sealed"] <:+ bytes y.val ⦄

/-- The nonces are the first piece of the common part of a reply, as the fields of the channel cut it. -/
def FirstPiece (ch : channel.Channel) (inner : Bytes) (nonces : Slice U8) : Prop := bytes nonces.val <+: (unframe inner).1 ∧
  ∃ cut l, bytes cut.val = inner ∧ wire.Landed.cut ch.fields ch.group ch.me cut = .ok (some l) ∧ l.common.at 0#usize = .ok nonces
/-- The inner reply as a slice. -/
def Cuts (incoming cut : Slice U8) (inner : Bytes) : Prop := cut.val = incoming.val.take inner.length
def onChannel {P : Type} (p : prepare.Prepare P) (ch : channel.Channel) : prepare.Prepare P := { p with early := { p.early with ch := ch } }
/-- A batch, for each inner program I. The inner calls are given by their values q. -/
structure BatchClaim {P : Type} (I : prepare.Program P) : Prop where
  /-- The inner batch starts on the sealed task and the draw of the model. -/
  start : letI := R.X.ext; ∀ share task x s (key : Slice U8) t (drawn : Octets) q, SourceIs x hedge s →
    share.public.committee.key share.index = .ok key →
    bytes key.val = R.key i → R.purpose = [kindByte task.group.kind, 0] → sealed.sealed_task task = .ok t →
    bytes drawn.val = List.ofFn (R.asks i keys hedge (.nonce s)) ++ List.ofFn (R.point (.secret (R.point (.draw hedge s)) i s.1)) →
    prepare.Prepare.start_sealed I share t drawn = .ok q → sealed.party.Prepare.start_on I share task x ⦃ r => match q with
      | .Ok (p, m) => ∃ z, r = .Ok (z, m) ∧ z.inner = p ∧ Waits z.layer none ∧ z.failed = false | .Err a => r = .Err a ⦄
  /-- A batch whose flag failed is set takes no reply, whether the layer is on or off. -/
  dead : letI := R.X.ext; ∀ s incoming, s.failed = true → sealed.party.Prepare.round I s incoming = .ok (.Err .OutOfTurn, s)
  /-- A reply that fails an outer test makes the batch fail: the inner call sees a closed channel and no byte of the reply. -/
  refuses : letI := R.X.ext; ∀ s olds news due (incoming : Slice U8) a q, s.failed = false → Seated R s.inner.early.ch olds news i keys →
    R.listed = olds ++ news → Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inl a) →
    prepare.Prepare.round I (onChannel s.inner (closed s.inner.early.ch)) (Std.Array.empty U8).to_slice = .ok q →
    sealed.party.Prepare.round I s incoming ⦃ r => r.1 = .Err a ∧ r.2.inner = q.2 ∧ Waits r.2.layer none ∧ r.2.failed = true ⦄
  /-- A reply that passes goes to the inner call with its list. The inner message leaves, sealed from round 3 on if it fits, and as a last message if the party holds no output. A last step ends the batch. -/
  passes : letI := R.X.ext; ∀ s olds news due (incoming cut : Slice U8) inner (tail : Octets) q olds' news', s.failed = false →
    Seated R s.inner.early.ch olds news i keys → R.listed = olds ++ news → Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inr (inner, bytes tail.val)) → Cuts incoming cut inner →
    prepare.Prepare.round I (onChannel s.inner { s.inner.early.ch with tail := tail }) cut = .ok q →
    let y := { s.layer with due := alloc.vec.Vec.new U8 }
    let leaves (last : Bool) (m out : Octets) (r : sealed.party.Prepare P) :=
      Leaves R i keys hedge q.2.early.ch olds' news' last (bytes m.val) (bytes out.val) y r.layer ∧ r.failed = last
    (∀ m, q.1 = .Ok (.Send m) ∨ q.1 = .Ok (.Done none m) → Fits R i keys q.2.early.ch olds' news' m) →
    sealed.party.Prepare.round I s incoming ⦃ r => r.2.inner = q.2 ∧ match q.1 with
      | .Err a => r.1 = .Err a ∧ r.2.layer = y ∧ r.2.failed = true
      | .Ok (.Send m) => ∃ out, r.1 = .Ok (.Send out) ∧ leaves false m out r.2
      | .Ok (.Done none m) => ∃ out, r.1 = .Ok (.Done none out) ∧ leaves true m out r.2
      | .Ok (.Done (some b) m) => r.1 = .Ok (.Done (some b) m) ∧ r.2.layer = y ∧ r.2.failed = true ⦄
  last : letI := R.X.ext; ∀ s ch olds news due m, Holds R i keys ch olds news m → Waits s.layer due → sealed.party.Prepare.last I s ch m ⦃ r =>
    Seals R i keys hedge ch olds news true (bytes m.val) (bytes r.1.val) s.layer r.2.layer ∧ r.2.inner = s.inner ∧ r.2.failed = s.failed ⦄
  handed : letI := R.X.ext; ∀ s tags, sealed.party.Prepare.handed I s tags = if s.failed then .ok .OutOfTurn else s.layer.handed s.inner.early.ch tags
  /-- With the layer on, the disclosure is sealed among all parties under the tags on failed, and a batch whose flag failed is set discloses nothing. -/
  disclose : letI := R.X.ext; ∀ s olds news q rest, Seated R s.inner.early.ch olds news i keys → s.layer.on = true → s.inner.early.ch.rest = .ok rest →
    prepare.Prepare.disclose I s.inner = .ok q → (∀ m ∈ q, 48 + m.val.length ≤ 2 ^ 25) → sealed.party.Prepare.disclose I s ⦃ r =>
      r.map (bytes ·.val) = if s.failed then none else q.map fun m =>
        closedBytes (R.asks i keys hedge (.close .failed (digest s.inner.early.ch.session) (olds ++ news).toFinset true (bytes m.val))) ⦄

/-- An old party after its last message: the pair keys of the run and the sum of tags are gone. -/
def left (p : reshare.Reshare) (y : sealed.party.Layer) : sealed.party.Reshare :=
  ⟨{ p with ch := { p.ch with pair_keys := alloc.vec.Vec.new U8 } }, { y with due := alloc.vec.Vec.new U8 }⟩
/-- Key generation and resharing take the same outer steps. The model leaves these sessions to its set-up. The inner call of resharing is step, which is round but for the erasure of an old party's pair keys. -/
structure KeyingClaim : Prop where
  keyRefuses : letI := R.X.ext; ∀ (s : sealed.party.KeyGen) olds news due (incoming : Slice U8) a, Seated R s.inner.ch olds news i keys → R.listed = olds ++ news →
    Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inl a) →
    s.round incoming ⦃ r => r.1 = .Err a ∧ r.2.inner = { s.inner with ch := closed s.inner.ch } ∧ Waits r.2.layer none ⦄ ∧ s.confirm incoming ⦃ r => r = .Err a ⦄
  keyPasses : letI := R.X.ext; ∀ (s : sealed.party.KeyGen) olds news due (incoming cut : Slice U8) inner (tail : Octets), Seated R s.inner.ch olds news i keys →
    R.listed = olds ++ news → Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inr (inner, bytes tail.val)) → Cuts incoming cut inner →
    let ch := { s.inner.ch with tail := tail }
    s.confirm incoming = keygen.KeyGen.confirm { s.inner with ch := ch } cut ∧
    ∀ seed y q, sealed.party.Layer.wide_seed { s.layer with due := alloc.vec.Vec.new U8 } ch cut = .ok (seed, y) →
      keygen.KeyGen.round { s.inner with ch := ch } cut seed = .ok q →
      (∀ m, (q.1 = .Ok (.Send m) ∨ ∃ x, q.1 = .Ok (.Done x m)) → Fits R i keys q.2.ch olds news m) → s.round incoming ⦃ r => r.2.inner = q.2 ∧ match q.1 with
        | .Err a => r.1 = .Err a ∧ r.2.layer = y
        | .Ok (.Send m) => ∃ out, r.1 = .Ok (.Send out) ∧ Leaves R i keys hedge q.2.ch olds news false (bytes m.val) (bytes out.val) y r.2.layer
        | .Ok (.Done x m) => ∃ out, r.1 = .Ok (.Done x out) ∧ Leaves R i keys hedge q.2.ch olds news false (bytes m.val) (bytes out.val) y r.2.layer ⦄
  moveRefuses : letI := R.X.ext; ∀ (s : sealed.party.Reshare) olds news due (incoming : Slice U8) a, Seated R s.inner.ch olds news i keys → R.listed = olds ++ news →
    Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inl a) →
    s.round incoming ⦃ r => r.1 = .Err a ∧ r.2.inner = { s.inner with ch := closed s.inner.ch } ∧ Waits r.2.layer none ⦄ ∧ s.confirm incoming ⦃ r => r = .Err a ⦄
  movePasses : letI := R.X.ext; ∀ (s : sealed.party.Reshare) olds news due (incoming cut : Slice U8) inner (tail : Octets), Seated R s.inner.ch olds news i keys →
    R.listed = olds ++ news → Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inr (inner, bytes tail.val)) → Cuts incoming cut inner →
    let ch := { s.inner.ch with tail := tail }; let y := { s.layer with due := alloc.vec.Vec.new U8 }
    s.confirm incoming = reshare.Reshare.confirm { s.inner with ch := ch } cut ∧
    ∀ q, reshare.Reshare.step { s.inner with ch := ch } cut = .ok q →
      (∀ m, (q.1 = .Ok (.Send m) ∨ ∃ x, q.1 = .Ok (.Done x m)) → Fits R i keys q.2.ch olds news m) → s.round incoming ⦃ r => match q.1 with
        | .Err a => r = (.Err a, ⟨q.2, y⟩)
        | .Ok (.Send m) => ∃ out z, r = (.Ok (.Send out), ⟨q.2, z⟩) ∧ Leaves R i keys hedge q.2.ch olds news false (bytes m.val) (bytes out.val) y z
        | .Ok (.Done (some x) m) => ∃ out z, r = (.Ok (.Done (some x) out), ⟨q.2, z⟩) ∧ Leaves R i keys hedge q.2.ch olds news false (bytes m.val) (bytes out.val) y z
        | .Ok (.Done none m) => ∃ out z, r = (.Ok (.Done none out), left q.2 z) ∧ Leaves R i keys hedge q.2.ch olds news true (bytes m.val) (bytes out.val) y z ⦄

/-- The sum of tags that the model's process a expects in its next reply. -/
def dueAt (a : Proc G) : Option Mark := if a.depth = 1 then none else some (R.due i keys a.th (taggers a.t a.depth))
/-- The model's process takes its first reply, a later reply and an end by the same tests, hashes and sealing, around its own inner step. -/
structure ModelClaim {V : Type} (D : Sealed.Form G V) (l : Sessions.Shares G) (a : Proc G) : Prop where
  begins : ∀ nonces list, let ask := R.asks i keys hedge; let rid := ask (.hash (.rid a.t (Sealed.only a.t.parties nonces)))
    if list i ≠ ask (.hash (.part 0 0 none)) ∨ nonces i ≠ a.nonce then R.runs i keys hedge (a.begin i D l nonces list) = some (.nothing, { a with live := false })
    else ∃ w b, R.runs i keys hedge (a.begin i D l nonces list) = some (w, b) ∧ b.rid = rid ∧ b.th = ask (.hash (.view rid {} (Sealed.only a.t.parties list))) ∧
      b.first = b.th ∧ ∀ z, w ≠ .sealed z
  replies : ∀ r handed tags sum list, let ask := R.asks i keys hedge
    R.runs i keys hedge (a.reply i D l r handed tags sum list) =
      if list i ≠ ask (.hash (.part handed tags sum)) ∨ sum ≠ dueAt R i keys a ∨ r.request.1 ≠ [] then some (.nothing, { a with live := false }) else
      let th := ask (.hash (.view a.th r (Sealed.only (taggers a.t a.depth) list)))
      let y := R.runs i keys hedge (a.inner i D l (R.runs i keys hedge (a.coins i r.sid)) a.th th 0 (.inr (.reply r handed tags)))
      let b := { a with th := th, past := r :: a.past, memory := y.2 }
      match y.1.1 with
      | .sent m => let last := i ∉ a.t.signers ∧ commits y.2
        some (.sealed (ask (.close .view th (taggers b.t b.depth) last (b.bytes i D m (ask (.seeds a.source a.first)) y.1.2))), { b with live := ¬ last })
      | .complaint j => some (.complaint j, { b with live := false })
      | _ => some (.nothing, if ready y.2 then b else { b with live := false })
  stops : let ask := R.asks i keys hedge
    R.runs i keys hedge (a.stop i) = if (a.memory.phases 0).isSome ∨ commits a.memory then none else
      some (.sealed (ask (.close .failed a.rid a.t.parties true (disclosure ((places a.t i).map (ask (.seeds a.source a.first)))
        ((partners a.t i).map fun j => ask (.runKey j a.rid))))), { a with live := false })
/-- A point names listed parties, a period below 2^64 and parts below 2^60 bytes. -/
def Small : Point G → Prop
  | .draw _ s => s.1 < 2 ^ 64 | .nonce _ j p | .secret _ j p => j ∈ R.listed ∧ p < 2 ^ 64 | .seeds _ _ j | .cover _ _ _ j => j ∈ R.listed
  | .keyed _ (.mark _ a b _) | .markHash _ a b _ => a ∈ R.listed ∧ b ∈ R.listed
  | .hash (.part h t _) => (R.own h t).length < 2 ^ 60 | .hash (.view _ r _) => (R.common r).length < 2 ^ 60 | _ => True
/-- Two points are equal, up to the bytes that code the parts of replies. A private part with a sum of tags is not kept apart from a
longer one with none. -/
def Alike : Point G → Point G → Prop
  | .hash (.part h t s), .hash (.part h' t' s') => s.isSome = s'.isSome → R.own h t = R.own h' t' ∧ s = s'
  | .hash (.view v r l), .hash (.view v' r' l') => v = v' ∧ R.common r = R.common r' ∧ ∀ j ∈ R.listed, l j = l' j
  | x, y => x = y
/-- The listed parties have distinct numbers below 2^16 and distinct keys. -/
def Distinct : Prop := (∀ j ∈ R.listed, R.number j < 2 ^ 16 ∧ (R.key j).length < 2 ^ 60 ∧ ∀ j' ∈ R.listed, R.number j = R.number j' ∨ R.key j = R.key j' → j = j') ∧
  R.purpose.length = 2 ∧ R.listed.length ≤ 256
/-- Two points of the layer read two inputs. -/
def Apart : Prop := Distinct R → ∀ x y, Small R x → Small R y → R.input x ≠ none → R.input x = R.input y → Alike R x y
end Refine.MoulinSealed
