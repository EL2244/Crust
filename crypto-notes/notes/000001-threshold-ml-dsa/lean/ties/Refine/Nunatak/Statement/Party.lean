import Refine.Nunatak.Statement.Wire
import Rust.Nunatak.Funs.Party
/-!
# A party's signing calls refine the model's steps

Each call of a party, on all incoming bytes, returns the reply or the abort that its program in Statement.Wire gives when
Protocol.parties answers its steps, and the relation between the party, its notes and the model's state holds again. Here each
step takes the message that the bytes name, as the model does for a corrupt sender, so the claims need no premise on the other
parties or on the MAC. The values that the party expands from its pair keys are those of the model's records.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)


/-! ## The outside calls -/

/-- The MAC, and the values that signing expands from a pair key, a batch's name and a number. -/
structure Oracles where
  (mac : Mac) (nonce : Bytes → Bytes → ℕ → NoncePiece) (attempt : Bytes → Bytes → ℕ → AttemptPiece)
  (eta : Bytes → Bytes → ℕ → Eta) (etaKey : Bytes → Bytes → ℕ → GF × GF) (masks : Bytes → Bytes → ℕ → Tag × Tag)
  (chi : Bytes → Bytes → Chi) (keyMasks : Bytes → Bytes → Fin 256 → Tag) (link : Bytes → Bytes → Fin 32 → Fin 256)
/-- The calls of src/hash.rs that signing makes return these values. -/
structure Runs [nunatak.Ext] (O : Oracles) : Prop where
  mac : Macs O.mac
  nonce : ∀ k s n, nunatak.hash.nonce_piece k s n ⦃ r => IsNonce ⟨r.1, r.2⟩ (O.nonce (bytes k.val) (bytes s.val) n.val) ⦄
  attempt : ∀ k s n, nunatak.hash.attempt_piece k s n ⦃ r =>
    IsAttempt ⟨r.1, r.2.1, r.2.2⟩ (O.attempt (bytes k.val) (bytes s.val) n.val) ⦄
  eta : ∀ k s n, nunatak.hash.eta k s n ⦃ r => Below 16 r.val (O.eta (bytes k.val) (bytes s.val) n.val) ⦄
  masks : ∀ k s n, nunatak.hash.tag_masks k s n ⦃ r => IsTag r.1 (O.masks (bytes k.val) (bytes s.val) n.val).1 ∧
    IsTag r.2 (O.masks (bytes k.val) (bytes s.val) n.val).2 ⦄
  chi : ∀ k s, nunatak.hash.chi k s ⦃ r => IsChi ⟨r⟩ (O.chi (bytes k.val) (bytes s.val)) ⦄
  keyMasks : ∀ k s, nunatak.hash.key_masks k s ⦃ r => IsTags r.val (O.keyMasks (bytes k.val) (bytes s.val)) ⦄
  etaKey : ∀ k s n, nunatak.hash.eta_key k s n ⦃ r =>
    (fieldAt (bytes r.1.val) 0, fieldAt (bytes r.2.val) 0) = O.etaKey (bytes k.val) (bytes s.val) n.val ⦄
  link : ∀ k s, nunatak.hash.online_mac_key k s ⦃ r => bytes r.val = .ofFn (O.link (bytes k.val) (bytes s.val)) ⦄

/-! ## The relation -/

/-- The key of a run: ρ and A, the secret, its pieces, and the pair keys, each listed by the party that lacks it. -/
structure Keys where (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (pair : Party → Bytes)
/-- The attempt and the signer that a step is for. -/
def stepOf : Protocol.Ask etaMac → Option (ℕ × Signer)
  | .step1 j _ | .step3 j _ | .step5 j _ => some (j, 0)
  | .step2 j _ _ | .step4 j _ | .close j | .skip j _ => some (j, 1)
  | _ => none
/-- The model's parties, where the other signer of each step counts as corrupt, so that the step takes the named message. -/
def alone (K : Keys) (x : world.Q ⊕ Protocol.Ask etaMac) (st : Protocol.State etaMac) :
    world.Prog (Two world.R Protocol.Ask.Reply x × Protocol.State etaMac) :=
  let peer := (x.elim (fun _ => none) stepOf).bind fun (j, i) => (st.find j).map fun r => r.2.roles (roleOf i.rev)
  @Protocol.parties _ EarlyRule.specified world ⟨peer.getD 0, true⟩ K.a K.s K.piece x st
def IsRoles (r : nunatak.Roles) (ρ : Roles) : Prop := r.dealer.val = ρ 0 ∧ r.first.val = ρ 1 ∧ r.second.val = ρ 2
/-- The public part of the party's marks. -/
def marks (x : nunatak.party.Party) : List (Bytes × nunatak.Roles) × List NonceNote × List AttemptNote :=
  (x.batches.val.map fun b => (bytes b.sid.val, b.roles),
    x.nonces.val.map fun n => ⟨oldName n.name, n.roles, n.spent, n.busy⟩,
    x.attempts.val.map fun t => ⟨t.batch.val, t.number.val, t.nonce.val, t.used⟩)
/-- The batch in work names its old nonces at E₁ from round 0 on, and at E₂ from its first body on. It drops them if it ends
after a body, or at E₁ with no answer to round 0. -/
def workOf : nunatak.party.Preparing → Work
  | .Begun plan _ | .Running plan _ => ⟨plan.old.val.map oldName, some plan, true, plan.roles⟩
  | .Asked plan _ => ⟨plan.old.val.map oldName, none, true, plan.roles⟩
  | .Joined plan .. => ⟨[], none, false, plan.roles⟩
def working (x : nunatak.party.Party) : Option Work := x.preparing.map workOf

variable (O : Oracles) (K : Keys) (p : Party)
/-- The party is signer i of the model's batch B, named sid. Its key tags are the dealer's, and the keys that check the other
signer and the key of the link come from its pair keys. -/
structure HasBatch (link : Bytes → Bytes) (b : nunatak.party.Batch) (B : BatchRec) (i : Signer) : Prop where
  roles : IsRoles b.roles B.roles ∧ B.roles (roleOf i) = p
  tags : IsTags b.key_tags.val (B.keyTag i)
  key : B.key i.rev = (O.chi (K.pair (B.roles (roleOf i.rev))) (bytes b.sid.val),
    O.keyMasks (K.pair (B.roles (roleOf i.rev))) (bytes b.sid.val))
  link : link (bytes b.sid.val) = .ofFn (O.link (K.pair (B.roles 0)) (bytes b.sid.val))
/-- The party is signer i of the model's nonce n. -/
structure HasNonce (m : nunatak.party.NonceMark) (n : Protocol.NonceRec) (i : Signer) : Prop where
  roles : IsRoles m.roles n.roles ∧ n.roles (roleOf i) = p
  pieces : ∀ J, J = pieceOf i ∨ J = 2 → n.X J = O.nonce (K.pair (n.roles (lacking J))) (oldName m.name).1 (oldName m.name).2
  rounding : Below 8 m.rounding.val n.g
/-- The mark m and the pair keys give signer i's values of the model's attempt r in the batch named sid. That the party is signer i is a premise in Mirrors and
comes from HasBatch in IsPrepared. -/
structure HasAttempt (sid : Bytes) (m : nunatak.party.AttemptMark) (r : Protocol.AttemptRec etaMac) (i : Signer) : Prop where
  pieces : ∀ J, J = pieceOf i ∨ J = 2 → r.P J = O.attempt (K.pair (r.batch.roles (lacking J))) sid m.number.val
  eta : r.eta i = O.eta (K.pair (r.batch.roles (roleOf i.rev))) sid m.number.val
  key : let k := K.pair (r.batch.roles (roleOf i.rev))
    r.key i.rev = ((O.masks k sid m.number.val).1, (O.masks k sid m.number.val).2, O.etaKey k sid m.number.val)
  masked : Below 16 m.masked.val r.maskedW1
  tags : IsTag m.tags.nonce (r.tag i).1 ∧ IsTag m.tags.commit (r.tag i).2.1 ∧ fieldAt (bytes m.tags.eta.val) 0 = (r.tag i).2.2
/-- A step of the session holds the values of its attempt r on the nonce n. -/
def HasStep (y : nunatak.party.Step) (z : Stage) (msg sid : Bytes) (tr : Std.Array U8 64#usize)
    (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) : Prop :=
  let S : Setting := ⟨K.a, image K.a.2 K.s, K.piece, n, r⟩
  let At (x : nunatak.online.Attempt) (log : Bytes) (b : ℕ) := bytes x.sid.val = sid ∧ x.tr = tr ∧ log.length < msg.length + b
  match y, z with
  | .Started t x, .started u log => t.val = u ∧ At x.at log (2 ^ 10) ∧ IsStarted S x log msg
  | .Opened t x, .opened u log hi => t.val = u ∧ At x.at log (2 ^ 15) ∧ ∃ ch ∈ r.challenge 0, IsOpened S x log msg ch hi
  | .Answered t x, .answered u log => t.val = u ∧ At x.at log (2 ^ 15) ∧ ∃ ch ∈ r.challenge 1, IsAnswered S x log ch
  | _, _ => False
/-- The session, its key, the batches that it has built, and its steps. -/
structure HasSession (x : nunatak.party.Party) (N : Notes) (st : Protocol.State etaMac) (y : nunatak.party.Signing)
    (z : Session) : Prop where
  notes : bytes y.formatted.val = z.msg ∧ y.width.val = z.width ∧ y.roles = z.roles ∧ y.released = z.released ∧
    z.msg.length < 2 ^ 30
  key : nunatak.party.Party.key_held x y.roles = ok y.key
  batches : (y.batches.val.map (·.1)).Nodup ∧ ∀ h ∈ y.batches.val, ∃ b ∈ x.batches.val[h.1.val]?, h.2.sid = b.sid ∧
    h.2.key_tags = b.key_tags ∧
    let own := K.pair (.ofNat 3 (if b.roles.first.val = p then b.roles.second else b.roles.first).val)
    IsChi h.2.chi (O.chi own (bytes b.sid.val)) ∧ IsTags h.2.key_masks.val (O.keyMasks own (bytes b.sid.val)) ∧
    bytes h.2.mac_key.val = N.link (bytes b.sid.val)
  steps : List.Forall₂ (fun s u => (s = .Done ∧ u = .done) ∨ ∃ t ∈ u.attempt,
    ∃ r ∈ st.find (N.names.attempt ((N.party p).id t)), HasStep K s u z.msg ((N.party p).id t).1 x.public.tr r.1 r.2)
    y.steps.val z.steps
/-- The party holds the values of the model's records, and the notes are its marks. -/
structure Mirrors (x : nunatak.party.Party) (N : Notes) (st : Protocol.State etaMac) : Prop where
  number : x.number.val = p
  pieces : ∀ J : Party, J ≠ p → IsPair (x.secret.s1.val[J.val]!).val (x.secret.s2.val[J.val]!).val (K.piece J) ∧
    bytes (x.secret.pair.val[J.val]!).val = K.pair J
  key : IsKey x.public K.a (image K.a.2 K.s) ∧ Below q x.t0.val (modq (low (image K.a.2 K.s)))
  marks : marks x = ((N.party p).batches, (N.party p).nonces, (N.party p).attempts) ∧ x.made.val = (N.party p).made ∧
    working x = (N.party p).working
  batches : ∀ b ∈ x.batches.val, ∃ B ∈ st.batches[N.names.batch (bytes b.sid.val)]?, ∃ i, HasBatch O K p N.link b B i
  nonces : ∀ m ∈ x.nonces.val, ∃ n ∈ st.nonces[N.names.nonce (oldName m.name)]?, ∃ i, HasNonce O K p m n i
  attempts : ∀ t, ∀ m ∈ x.attempts.val[t]?, ∃ b ∈ x.batches.val[m.batch.val]?,
    ∃ r ∈ st.attempts[N.names.attempt ((N.party p).id t)]?, some r.batch = st.batches[N.names.batch (bytes b.sid.val)]? ∧
      ∀ i, r.batch.roles (roleOf i) = p → HasAttempt O K (bytes b.sid.val) m r i
  session : match x.signing, (N.party p).session with
    | some y, some z => HasSession O K p x N st y z
    | none, none => True
    | _, _ => False
/-- An attempt in flight is the live attempt j on its nonce in the model, on the session's message. -/
def Flies (u : Stage) (msg : Bytes) (j : ℕ) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) : Prop :=
  match u with
  | .started .. => n.roles 1 = p ∧ r.message 0 = some msg ∧ n.live 0 = some j ∧ n.spent 0 = false
  | .opened _ _ hi => n.roles 1 = p ∧ r.message 0 = some msg ∧ r.challenge 0 ≠ none ∧ r.topHeard = some hi ∧
      n.live 0 = some j ∧ n.spent 0 = true
  | .answered .. => n.roles 2 = p ∧ r.message 1 = some msg ∧ r.challenge 1 ≠ none ∧ n.live 1 = some j ∧ n.spent 1 = false
  | .done => False
/-- The notes n of the party agree with the model's marks. An unspent nonce is unspent in the model, and serves no attempt there
if it is idle too. An unused attempt has taken no message. The attempts in flight are the live ones. -/
structure Sound (n : Note) (M : Names) (st : Protocol.State etaMac) : Prop where
  names : M.batches.Nodup ∧ (M.nonces.map (·.1)).Nodup ∧ M.attempts.Nodup ∧ M.batches.length = st.batches.length ∧
    M.nonces.map (·.2) = st.nonces.map (·.roles) ∧ M.attempts.length = st.attempts.length
  apart : (n.batches.map (·.1)).Nodup ∧ (n.nonces.map (·.id)).Nodup ∧ ((List.range n.attempts.length).map n.id).Nodup
  counts : n.attempts.length ≤ 2 ^ 27 ∧ n.nonces.length ≤ 2 ^ 27 ∧ n.batches.length ≤ 2 ^ 20
  nonces : ∀ m ∈ n.nonces, ∃ r ∈ st.nonces[M.nonce m.id]?, ∃ i, IsRoles m.roles r.roles ∧ r.roles (roleOf i) = p ∧
    (m.spent = false → r.spent i = false ∧ (m.busy = false → r.live i = none))
  attempts : ∀ t, ∀ a ∈ n.attempts[t]?, ∃ m ∈ n.nonces[a.nonce]?, ∃ r ∈ st.attempts[M.attempt (n.id t)]?,
    n.roles t = some m.roles ∧ r.nonce = M.nonce m.id ∧ IsRoles m.roles r.batch.roles ∧
    (a.used = false → ∀ i, r.batch.roles (roleOf i) = p → r.message i = none)
  session : ∀ z ∈ n.session, Valid z.roles ∧ (if z.width = 0 then z.roles.second else z.roles.first).val = p ∧
    (z.steps.filterMap (·.attempt)).Nodup ∧ z.steps.length ≤ n.attempts.countP (·.used) ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt,
      t < n.attempts.length ∧ n.attempts[t]!.used = true ∧ n.roles t = some z.roles ∧
      ∃ r ∈ st.find (M.attempt (n.id t)), Flies p u z.msg (M.attempt (n.id t)) r.1 r.2
  live : ∀ k, ∀ r ∈ st.nonces[k]?, ∀ i j, r.roles (roleOf i) = p → r.live i = some j → ∃ z ∈ n.session, ∃ u ∈ z.steps,
    ∃ t ∈ u.attempt, j = M.attempt (n.id t) ∧ (st.attempts[j]?).map (·.nonce) = some k
/-- **The relation** between party p of the crate, the notes and the model's state. -/
def Tracks (x : nunatak.party.Party) (N : Notes) (st : Protocol.State etaMac) : Prop :=
  Mirrors O K p x N st ∧ Sound p (N.party p) N.names st

/-! ## The claims -/

/-- The program gives e and the notes N' from the notes N, while the model's steps take st to st'. -/
def Yields {α : Type} (prog : Run α) (N : Notes) (st : Protocol.State etaMac) (e : Except Abort α) (N' : Notes)
    (st' : Protocol.State etaMac) : Prop := (prog.run.run N).serve (alone K) st = .ret ((e, N'), st')
/-- The call's result and state are those of the program. -/
def Follows {α β : Type} (prog : Run β) (N : Notes) (st : Protocol.State etaMac) (rel : α → β → Prop)
    (r : core.result.Result α Abort) (x' : nunatak.party.Party) (more : Notes → Prop) : Prop :=
  ∃ e N' st', Yields K prog N st e N' st' ∧ Gives r e rel ∧ Tracks O K p x' N' st' ∧ more N'
/-- The parts of the state that signing leaves alone. -/
def Same (x x' : nunatak.party.Party) : Prop := x'.pk = x.pk ∧ x'.seal = x.seal ∧ x'.secret = x.secret ∧ x'.seen = x.seen
/-- The bytes of a finished batch for signer i: the key tags, and for each attempt its tags on η, ξ and ξ'. -/
def dealtTags (i : Signer) (B : BatchRec) (rs : List (Protocol.AttemptRec etaMac)) : Bytes :=
  (List.ofFn fun k => tagBytes (B.keyTag i k)).flatten ++
    rs.flatMap fun r => fieldBytes (r.tag i).2.2 ++ tagBytes (r.tag i).1 ++ tagBytes (r.tag i).2.1
/-- A finished batch, as the engine hands it to signer i: the model's batch B under a name that the party does not hold yet, with
its fresh nonces ns and its attempts rs, on which signer i has taken no step. -/
structure IsPrepared (x : nunatak.party.Party) (N : Notes) (st : Protocol.State etaMac) (y : nunatak.engine.Prepared)
    (i : Signer) (B : BatchRec) (ns : List Protocol.NonceRec) (rs : List (Protocol.AttemptRec etaMac)) : Prop where
  plan : nunatak.engine.Plan.valid y.plan = ok true ∧ bytes y.sid.val ∉ (N.party p).batches.map (·.1) ∧
    (∀ m ∈ (N.party p).nonces, m.id.1 ≠ bytes y.sid.val) ∧ x.batches.val.length < 2 ^ 20 ∧
    x.nonces.val.length ≤ 2 ^ 26 ∧ x.attempts.val.length ≤ 2 ^ 26
  batch : st.batches[N.names.batch (bytes y.sid.val)]? = some B ∧
    ∀ tags : alloc.vec.Vec RustTag, IsTags tags.val (B.keyTag i) → HasBatch O K p N.link ⟨y.sid, y.plan.roles, tags⟩ B i
  nonces : ns.length = y.plan.fresh.val ∧ y.rounding.val.length = ns.length ∧ ∀ j : U32, ∀ n ∈ ns[j.val]?,
    st.nonces[N.names.nonce (bytes y.sid.val, j.val)]? = some n ∧ n.spent i = false ∧ n.live i = none ∧
    HasNonce O K p ⟨⟨y.sid, j⟩, y.plan.roles, y.rounding.val[j.val]!, false, false⟩ n i
  attempts : rs.length = y.plan.attempts.val.length ∧ y.masked.val.length = rs.length ∧ ∀ t : U32, ∀ r ∈ rs[t.val]?,
    st.attempts[N.names.attempt (bytes y.sid.val, t.val)]? = some r ∧ r.batch = B ∧ r.message i = none ∧
    r.nonce = N.names.nonce
      (((List.range ns.length).map (bytes y.sid.val, ·) ++ y.plan.old.val.map oldName)[(y.plan.attempts.val[t.val]!).val]!) ∧
    ∀ m : nunatak.party.AttemptMark, m.number = t → m.masked = y.masked.val[t.val]! → IsTag m.tags.nonce (r.tag i).1 →
      IsTag m.tags.commit (r.tag i).2.1 → fieldAt (bytes m.tags.eta.val) 0 = (r.tag i).2.2 →
      HasAttempt O K (bytes y.sid.val) m r i
  tags : bytes y.tags.val = dealtTags i B rs

/-- The approval names the party's key and its two pair keys. -/
def Owns (x : nunatak.party.Party) (a : nunatak.party.Approval) : Prop :=
  a.tr = x.public.tr ∧ ∀ j < 3, j ≠ x.number.val → a.maker.pair.val[j]! = x.secret.pair.val[j]!
/-- **The calls.** Messages to sign have under 2^29 bytes and messages between signers under 2^40, and a party holds under
2^20 batches and at most 2^26 nonces and 2^26 attempts before it keeps a batch. Incoming bytes are otherwise arbitrary. The corruption c only decides which MACs the notes count as forged. -/
structure Calls [nunatak.Ext] (c : Corruption) (x : nunatak.party.Party) (N : Notes) (st : Protocol.State etaMac) : Prop where
  sign : ∀ roles (ctx msg : Slice U8) width, msg.val.length < 2 ^ 29 →
    nunatak.party.Party.sign x roles ctx msg width ⦃ r x' => Same x x' ∧ x'.preparing = x.preparing ∧
      Follows O K p (sign O.mac p roles (bytes ctx.val) (bytes msg.val) width.val) N st (fun y z => bytes y.val = z) r x'
        fun _ => True ⦄
  signing : ∀ reply : Slice U8, reply.val.length < 2 ^ 40 →
    nunatak.party.Party.impl.signing x reply ⦃ r x' => Same x x' ∧ x'.preparing = x.preparing ∧
      Follows O K p (signing O.mac c p (bytes reply.val)) N st (fun y z => match y with
        | .Send m => z = (false, bytes m.val) | .Signature σ => z = (true, bytes σ.val)) r x' fun _ => True ⦄
  cosign : ∀ k (approval : nunatak.party.Approval) (incoming : Slice U8), incoming.val.length < 2 ^ 40 →
    approval.formatted.val.length < 2 ^ 30 →
    (N.approvals p)[k]? = some ((bytes approval.formatted.val, approval.roles), approval.released) →
    nunatak.party.Party.cosign_frame x approval incoming ⦃ r x' approval' => Same x x' ∧ x'.preparing = x.preparing ∧
      approval' = { approval with released := approval'.released } ∧
      Follows O K p (cosignFrame O.mac c p k (Owns x approval) (bytes approval.formatted.val) approval.roles
        (bytes incoming.val)) N st (fun y z => bytes y.val = z) r x'
        fun N' => (N'.approvals p)[k]? = some ((bytes approval.formatted.val, approval.roles), approval'.released) ⦄
  /-- cosign is that call and then forget. -/
  cosignForgets : ∀ approval incoming, nunatak.party.Party.cosign x approval incoming = do
    let (r, x, approval) ← nunatak.party.Party.cosign_frame x approval incoming
    let x ← nunatak.party.Party.forget x
    ok (r, x, approval)
  abandon : nunatak.party.Party.abandon x ⦃ x' => Same x x' ∧ x'.preparing = none ∧
    Follows O K p (abandon p) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄
  discard : ∀ roles, nunatak.party.Party.discard x roles ⦃ x' => Same x x' ∧
    x'.preparing = (if ∃ w ∈ working x, w.roles = roles then none else x.preparing) ∧
    Follows O K p (discard p roles) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄
  forget : nunatak.party.Party.forget x ⦃ x' => Same x x' ∧ x'.preparing = x.preparing ∧
    Follows O K p (change p Note.forget) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄
  approve : ∀ roles (ctx msg : Slice U8), msg.val.length < 2 ^ 29 → nunatak.party.Party.approve x roles ctx msg ⦃ r => Gives r
    (if Valid roles ∧ roles.second.val = p ∧ ctx.val.length ≤ 255 then .ok (formatted (bytes ctx.val) (bytes msg.val)) else .error .Malformed)
    fun y z => bytes y.formatted.val = z ∧ y.roles = roles ∧ y.tr = x.public.tr ∧ y.released = false ∧ y.maker.pair = x.secret.pair ⦄
  drop : ∀ plan, nunatak.party.Party.drop_plan x plan ⦃ x' => Same x x' ∧ x'.preparing = x.preparing ∧
    Follows O K p (change p (dropPlan plan)) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄
  keep : ∀ y i B ns rs, IsPrepared O K p x N st y i B ns rs →
    nunatak.party.Party.keep x y ⦃ r x' => Same x x' ∧ x'.preparing = x.preparing ∧
      Follows O K p (do let n ← liftExcept (keep (bytes y.sid.val) y.plan (← me p)); change p fun _ => n) N st
        (fun _ _ => True) r x' fun _ => True ⦄
/-- A new party holds the key with no marks. It exists exactly when ExpandA ends within its bound and the unused place of the
pieces holds no value of q or more. The call new is private, and from_share runs it. -/
structure Begins [nunatak.Ext] : Prop where
  new : ∀ (number : Usize) pair s1 s2 (pk : alloc.vec.Vec U8) (t0 : alloc.vec.Vec U32) N st, number.val = p →
    (∀ J : Party, J ≠ p → IsPair (s1.val[J.val]!).val (s2.val[J.val]!).val (K.piece J) ∧ bytes (pair.val[J.val]!).val = K.pair J) →
    bytes pk.val = (PK.of K.a (image K.a.2 K.s)).encode → Below q t0.val (modq (low (image K.a.2 K.s))) →
    K.a.2 = Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn K.a.1)) →
    N.party p = ⟨[], [], [], none, 0, none⟩ → N.names = ⟨[], [], [], []⟩ → st = ⟨[], [], [], []⟩ →
    nunatak.party.Party.new number pair s1 s2 pk t0 ⦃ r =>
      (r.isSome ↔ (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn K.a.1)).isSome ∧
        ∀ v ∈ (s1.val[p.val]!).val ++ (s2.val[p.val]!).val, v.val < q) ∧
      ∀ x ∈ r, Tracks O K p x N st ∧ x.pk = pk ∧ x.preparing = none ∧ x.seen.val = [] ⦄
  share : ∀ s : nunatak.keygen.Share, nunatak.party.Party.from_share s = do
    let o ← nunatak.party.Party.new s.party s.keys s.s1 s.s2 s.pk s.t0
    ok (o.map fun y => { y with secret := { y.secret with salts := s.salts }, «seal» := s.seal })
/-- **The party refines the model.** -/
def Parties : Prop := Words64 → ∀ [nunatak.Ext] (O : Oracles) (K : Keys) (p : Party), Runs O →
  Begins O K p ∧ ∀ c x N st, Tracks O K p x N st → Calls O K p c x N st

end Refine.Nunatak
