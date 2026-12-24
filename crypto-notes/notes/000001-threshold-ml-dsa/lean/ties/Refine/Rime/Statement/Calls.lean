import Refine.Rime.Statement.Picks
/-! # The claims on calls

The states of the code have private fields, so a caller knows them by their calls alone. The claims say that relations
exist between these states and the model's, which Start, Recover and Begin set up and each call keeps. Each claim says
that the call returns on all incoming bytes, so it neither panics nor overflows, and it fixes the bytes of the reply, the
next state and the reason of a refusal. Where a claim says Stops, the reason is one of two. This holds in the
translators' model of vectors, where memory does not run out. The description is the caller's own input, and so are the message of the coordinator's reveal and
the request of pair_request, whose lengths must meet Room. The claims cover
the keys of the three modes of World, with or without fewer attempts, and the descriptions that Refused names. On these keys the first calls of the other
forms and of repair refuse, and the later calls of the open and one-round forms refuse a state of another key or party.
Keys of other suites and options have no claim here, and neither have the later calls of the coordinators of other forms,
verify_stamped and the module parts. The
coordinator's follow is called with picks that Sign gave under a key, in any session. Each step takes its state by
value, so the compiler lets a
caller use it once; the translation does not show this, and the game's host keeps to it. -/
noncomputable section
namespace Rime.Tie
variable [Form]
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

def why : rime.Abort → Why
  | .Malformed => .malformed | .Coordinator => .coordinator | .Party j => .party j.val | .Nobody => .nobody | .Refused => .refused
  | .KeyCheck => .keyCheck
abbrev Res (α : Type) := core.result.Result α rime.Abort
def Refuses (r : Res α) (w : Why) : Prop := ∃ e, r = .Err e ∧ why e = w
def Gives (r : Res α) (P : α → Prop) : Prop := ∃ x, r = .Ok x ∧ P x
/-- The call refuses for the reason w where the model gives nothing, and else gives a value that matches the model's. -/
def Matches (r : Res α) (o : Option β) (w : Why) (P : α → β → Prop) : Prop := o.elim (Refuses r w) fun y => Gives r (P · y)
/-- The call r' refuses for the reason of r if r refuses, and else as refused. -/
def After (r : Res β) (r' : Res α) : Prop := match r with | .Err e => r' = .Err e | .Ok _ => Refuses r' .refused
/-- The byte strings of a list, one for each entry of l. -/
def Each {ι : Type} (v : List (alloc.vec.Vec U8)) (l : List ι) (f : ι → Bytes) : Prop := owned v = l.map f
/-- The string at the place of j in l. -/
def entry {n : ℕ} (v : List (alloc.vec.Vec U8)) (l : List (Fin n)) (j : Fin n) : Bytes := (owned v).getD (l.idxOf j) []

/-- Relations between the states of the code and those of the model. -/
structure Links (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  run : Party (G φ κ) → Key → keygen.KeyGen → Run (G φ κ) → Prop
  group : group.Group → Group (G φ κ) → Prop
  signer : session.Signer → Group (G φ κ) → Held (G φ κ) → Prop
  seeded : session.Signer → Key → Prop
  offer : Group (G φ κ) → Held (G φ κ) → session.Offer → Dig → Prop
  committed : Group (G φ κ) → Held (G φ κ) → session.Committed → Dig → Masked.Values ρ → Prop
  pending : Group (G φ κ) → Held (G φ κ) → session.Pending → Masked.Values ρ → Masked.Req ρ (φ.world κ) → Prop
  revealed : Group (G φ κ) → Held (G φ κ) → session.Revealed → Dig → Masked.Values ρ × Masked.Session ρ (φ.world κ) → Prop
  flagged : Group (G φ κ) → Held (G φ κ) → session.Flagged → Dig → (Fin ρ.K → Option (Vec 5 Fq)) → Prop
  relay : keygen.Relay → Board φ κ → Prop
  desk : Group (G φ κ) → coordinator.Session → Desk φ κ → Prop
variable [X : rime.Ext] (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8) (R : Links φ κ)

/-! ## A party in key generation and recovery, on the description p with the bytes d -/
/-- A call on recovery data b refuses data of another description, then data that do not decode. -/
def OnRecord (b : Bytes) (r : Res α) (next : RecoveryData (G φ κ) → Prop) : Prop :=
  (¬ headBytes p <+: b → Refuses r .refused) ∧ (headBytes p <+: b → (∀ y, ¬ IsRecord p b y) → Refuses r .malformed) ∧
    ∀ y, IsRecord p b y → next y
/-- The bytes s are party j's acknowledgement of the key. -/
def Acks (g : Group (G φ κ)) (j : Party (G φ κ)) (s : Bytes) : Prop :=
  s.length = 4627 ∧ φ.verify (p.keys j) (context "ack") g.gid.bytes (fix 4627 s)
def confirmedBytes (data : Bytes) (acks : List Bytes) : Bytes := ascii "rime/record" ++ Rust.le 4 data.length ++ data ++ acks.flatten
/-- The guard on a Commit passes its result on, unless the next handle equals the handle of the request. -/
def Stuck : Prop := ∀ {S T : Type} (b : Slice U8) (made : Res (S × T × alloc.vec.Vec U8)), stuck.unless_stuck b made ⦃ r =>
  if ∃ z, made = .Ok z ∧ 64 ≤ b.length ∧ 64 ≤ z.2.2.length ∧ b.val.take 64 = z.2.2.val.drop (z.2.2.length - 64)
    then Refuses r .refused else r = made ⦄
/-- The calls that do not depend on how runs and sessions go. -/
structure Records : Prop where
  unlisted : ∀ s fresh, (∀ i, ¬ Lists O p i (key s)) → keygen.KeyGen.start s d fresh ⦃ r => Refuses r .nobody ⦄
  check : ∀ b, group.group d b ⦃ r => OnRecord p (bytes b.val) r fun y => Matches r (run O () (Rime.check p y)) .nobody R.group ⦄
  shows : ∀ x g, R.group x g → group.Group.public_key x ⦃ k => bytes k.val = g.pk.encode ⦄ ∧
    group.Group.impl.gid x ⦃ a => dig a = g.gid ⦄ ∧ group.Group.description_id x ⦃ a => dig a = pid O p ⦄
  recover : ∀ s b, session.Signer.recover s d b ⦃ r => OnRecord p (bytes b.val) r fun y =>
    ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) →
      Matches r (run O () (Rime.recover p (key s) i y)) (recoverBlame O p (key s) i y) fun x z => R.signer x z.1 z.2 ∧ R.seeded x (key s) ⦄
  acknowledge : ∀ x g a s fresh, R.signer x g a → R.seeded x s → confirm.Signer.acknowledge x fresh ⦃ r =>
    Matches r (run O () (Model.identitySign s "ack" g.gid (key fresh))) .nobody fun m y => bytes m.val = B.bytes (n := 4627) y ⦄
  joins : ∀ b (v : Slice (alloc.vec.Vec U8)), confirm.confirm d b v ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Rime.check p y)).elim (Refuses r .nobody) fun g => if v.length ≠ ρ.n then Refuses r .refused else
      (unnamed (parties (G φ κ)) (fun j => (entry v.val (parties _) j).length ≠ 4627) <|>
        unnamed (parties _) fun j => ¬ Acks p g j (entry v.val (parties _) j)).elim
        (Gives r fun out => bytes out.val = confirmedBytes (bytes b.val) (owned v.val)) (Refuses r) ⦄
  confirmed : ∀ b, confirm.check_confirmed d b ⦃ r =>
    ((∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]) → Refuses r .malformed) ∧
    ∀ data rest, data.length < 2 ^ 32 → bytes b.val = confirmedBytes data [rest] → OnRecord p data r fun y =>
      (run O () (Rime.check p y)).elim (Refuses r .nobody) fun g => if rest.length ≠ 4627 * ρ.n then Refuses r .malformed else
        (unnamed (parties _) fun j => ¬ Acks p g j ((rest.drop (4627 * j.val)).take 4627)).elim (Gives r (R.group · g)) (Refuses r) ⦄
  /-- These keys have no repair: each call refuses as the check of its data does, and else as refused. -/
  repairs : ∀ s b gid j, confirm.check_confirmed d b ⦃ r => repair.repair_key s d b j ⦃ After r ⦄ ⦄ ∧ group.group d b ⦃ r =>
    (∀ v, repair.Signer.take_parcels s d b gid j v ⦃ After r ⦄) ∧ ∀ c, repair.Signer.recover_repaired s d b j c ⦃ After r ⦄ ⦄
  /-- The clear form, shaped nonces and batches take no such key. -/
  others : (∀ s b, group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧ session.Signer.recover s d b ⦃ r =>
      clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄) ∧
    ∀ x g s v salts, R.group x g → batch.Batch.begin x s v salts ⦃ r => Refuses r .refused ⦄
  stuck : Stuck
  sizes : ∀ x g, R.group x g → group.Group.impl.row x ⦃ r => r.t.val = ρ.t ∧ r.n.val = ρ.n ∧ r.attempts.val = ρ.K ∧
    params.Row.form r ⦃ f => f = if Form.mode = .flags then .Flags else .Masked ⦄ ∧ params.Row.impl.attempts r ⦃ k => k.val = ρ.K ⦄ ⦄
  holds : ∀ x g a, R.signer x g a → session.Signer.group x ⦃ y => R.group y g ⦄ ∧ session.Signer.party x ⦃ j => j.val = number a.i ⦄
  /-- The seed that a signer holds, and that its hedge hashes, is the one given to Recover. -/
  keeps : ∀ x s, R.seeded x s → key x.seed = s
structure Keys : Prop extends Records O p d R where
  start : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
    Matches r (run O (key fresh) (Model.round1 p (key s) i)) .nobody fun x y => bytes x.2.val = messageBytes y.1 ∧ R.run i (key s) x.1 y.2 ⦄
  reply : ∀ i s a a' b, R.run i s a a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (Model.round tests p s i a' y)) (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.run i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄

/-! ## A party in a session -/
/-- The model's step on a request, with what the process keeps under its handles. -/
abbrev step {δ : Type} (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (y : Masked.Req ρ (φ.world κ)) (st : Model.Store ρ (φ.world κ)) :=
  runAs O a v (Model.session g a.toShare y st)
/-- The bytes are a Reveal request to party i. -/
def IsReveal (i : Fin ρ.n) (b : Bytes) : Masked.Req ρ (φ.world κ) → Prop
  | .reveal hd S cms sum ctx msg => i ∈ S.1 ∧ ctx.length < 256 ∧ b = revealBytes hd S cms sum ctx msg
  | _ => False
/-- The state names another key or another party. -/
def Foreign (w : session.Owner) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop := dig w.gid ≠ g.gid ∨ w.i.val ≠ number a.i
def Stops (r : Res α) : Prop := Refuses r .malformed ∨ Refuses r .refused
/-- The application approved this signer set, context and message. -/
def Approves (s : U16) (c m : Slice U8) (S : SignerSet (G φ κ)) (ctx msg : Bytes) : Prop :=
  s.val = setNo S.1 ∧ bytes c.val = ctx ∧ bytes m.val = msg
/-- A call on the Sign request b for the state z under the handle hd. It gives a value that matches the model's responses. -/
def OnSign (g : Group (G φ κ)) (a : Held (G φ κ)) (st : Model.Store ρ (φ.world κ)) (hd : Dig) (z : Masked.Session ρ (φ.world κ)) (b : Bytes)
    (r : Res α) (P : (Fin ρ.n → Seed) → α → (Fin ρ.K → Option (Vec 5 Fq)) → Prop) : Prop :=
  (b.length ≠ 64 + 48 * ρ.t → Refuses r .malformed) ∧ ∀ hd' sd, b = signBytes hd' z.S sd →
    if hd' ≠ hd then Refuses r .refused else Matches r (step O g a () (.sign hd sd) st).1 (signBlame O g.gid z sd) (P sd)
/-- Reveal and then Sign, in the mode μ, for two signers, where other is the seed of the other signer. -/
def OnPair (μ : Mode) (g : Group (G φ κ)) (a : Held (G φ κ)) (st : Model.Store ρ (φ.world κ)) (v : Masked.Values ρ) (approved : Prop)
    (y : Masked.Req ρ (φ.world κ)) (hd : Dig) (other : Slice U8) (r : Res α) (P : α → (Fin ρ.K → Option (Vec 5 Fq)) → Prop) : Prop :=
  if ρ.t ≠ 2 ∨ other.length ≠ 48 then Refuses r .malformed else if ¬ approved ∨ Form.mode ≠ μ then Refuses r .refused else
    let st' := (step O g a () y st).2.1
    let sd (j : Fin ρ.n) : Seed := if j = a.i then v.sd else fixed 48 other.val
    ∃ z ∈ st'.revealed hd, Matches r (step O g a () (.sign hd sd) st').1 (signBlame O g.gid z.2 sd) P
/-- Respond, and the refusals that do not depend on the option of bound sessions. -/
structure Guards (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop where
  respond : ∀ c hd y b, R.flagged g a c hd y → session.Signer.respond_to x c b ⦃ r =>
    ((∀ (hd' : Dig) (want : Fin ρ.K → Bool), bytes b.val ≠ hd'.bytes ++ flagBytes want) → Refuses r .malformed) ∧
    ∀ (hd' : Dig) want, bytes b.val = hd'.bytes ++ flagBytes want →
      if hd' ≠ hd ∨ 4 < (Finset.univ.filter (want ·)).card then Refuses r .refused else
        Gives r fun m => bytes m.val = responsesBytes (cut want y) ⦄
  /-- A state of another key or party is refused. -/
  foreign : (∀ o b fresh, Foreign o.owner g a → session.Signer.commit x o b fresh ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → session.Signer.read_reveal x c b ⦃ Stops ⦄) ∧
    (∀ q k s c m, Foreign q.c.owner g a → session.Signer.reveal x q k s c m ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.c.owner g a → session.Signer.sign x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → session.Signer.respond_to x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.c.owner g a → session.Signer.flag x c b ⦃ Stops ⦄ ∧ wanted.Signer.sign_wanted x c b ⦃ Stops ⦄) ∧
    (∀ q k s c m other, Foreign q.c.owner g a → pair.Signer.reveal_and_flag x q k s c m other ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → pair.Signer.read_pair x c b ⦃ Stops ⦄) ∧
    ∀ q k s c m b, Foreign q.c.owner g a → pair.Signer.reveal_and_sign x q k s c m b ⦃ Stops ⦄
  /-- The open and one-round forms give no state under this key, their later steps refuse a state of another key or party,
  and no seed leaves for a repair. -/
  forms : (∀ fresh, rime.open.Signer.open_offer x fresh ⦃ r => Refuses r .refused ⦄) ∧
    (∀ o b fresh, rime.open.Signer.open_commit x o b fresh ⦃ Stops ⦄) ∧ (∀ o b fresh, once.Signer.commit_once x o b fresh ⦃ Stops ⦄) ∧
    (∀ c b, once.Signer.bind x c b ⦃ Stops ⦄ ∧ once.Signer.ask_plain x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → rime.open.Signer.read_open_reveal x c b ⦃ Stops ⦄ ∧ rime.open.Signer.read_open_pair x c b ⦃ Stops ⦄) ∧
    (∀ q k s c m b, Foreign q.c.owner g a →
      rime.open.Signer.open_reveal x q k s c m ⦃ Stops ⦄ ∧ rime.open.Signer.open_reveal_and_sign x q k s c m b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.c.owner g a → rime.open.Signer.open_sign x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.x.owner g a → once.Signer.ask x c b ⦃ Stops ⦄) ∧
    (∀ q k s c m, Foreign q.b.x.owner g a → once.Signer.sign_once x q k s c m ⦃ Stops ⦄) ∧
    ∀ gid j ek, repair.Signer.repair_parcel x gid j ek ⦃ r => Refuses r .refused ⦄
  /-- A hedged request has a hash of the seed, the salt and the fresh bytes in place of the salt. The request must begin with the handle of an offer
  of this key and party. -/
  hedged : ∀ o b fresh, stuck.Signer.hedged x o b fresh ⦃ r => if b.length < 96 then Refuses r .malformed else
    if Foreign o.owner g a ∨ b.val.take 64 ≠ o.hd.val then Refuses r .refused else Gives r fun m =>
    bytes m.val = (bytes b.val).take 64 ++ first (O.shake256 (frame "rime/keygen/hedge"
      [(key x.seed).bytes, ((bytes b.val).drop 64).take 32, (key fresh).bytes])) 32 ++ (bytes b.val).drop 96 ⦄
  /-- An offer of the model's handle is one of this key and party, and holds this handle. -/
  mine : ∀ o hd, R.offer g a o hd → ¬ Foreign o.owner g a ∧ bytes o.hd.val = hd.bytes
structure Signs (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) (st : Model.Store ρ (φ.world κ)) : Prop
    extends Guards O R x g a where
  offer : ∀ fresh, session.Signer.offer x fresh ⦃ o m =>
    ∃ hd ∈ (step O g a (seed fresh) .offer st).1, bytes m.val = hd.bytes ∧ R.offer g a o hd ⦄
  commit : ∀ o hd b fresh, R.offer g a o hd → st.offered hd → session.Signer.commit x o b fresh ⦃ r =>
    (b.length ≠ 96 → Refuses r (if b.length = 98 + 64 * ρ.t then .refused else .malformed)) ∧
    ∀ (hd' : Dig) (salt : Key), bytes b.val = hd'.bytes ++ salt.bytes → if hd' ≠ hd then Refuses r .refused else
      let y := step O g a (seed fresh) (.commit hd salt) st
      Matches r y.1 .nobody fun z rep => bytes z.2.2.val = commitBytes rep ∧ R.offer g a z.2.1 rep.2.2 ∧
        ∃ v ∈ y.2.1.committed hd, R.committed g a z.1 hd v ⦄
  read : ∀ c hd v b, R.committed g a c hd v → session.Signer.read_reveal x c b ⦃ r =>
    ((∀ y : Masked.Req ρ (φ.world κ), ¬ IsReveal a.i (bytes b.val) y) → Refuses r .malformed) ∧
    ∀ hd' S cms sum ctx msg, IsReveal a.i (bytes b.val) (.reveal hd' S cms sum ctx msg) →
      if hd' ≠ hd then Refuses r .refused else if cms a.i ≠ v.commit then Refuses r .coordinator else
        Gives r fun q => R.pending g a q v (.reveal hd S cms sum ctx msg) ⦄
  asks : ∀ q v hd S cms sum ctx msg, R.pending g a q v (.reveal hd S cms sum ctx msg) →
    session.Pending.impl.signers q ⦃ s => s.val = setNo S.1 ⦄ ∧ session.Pending.impl.ctx q ⦃ y => bytes y.val = ctx ⦄ ∧
      session.Pending.impl.msg q ⦃ y => bytes y.val = msg ⦄
  /-- The approval names the key k, which must be the signer's. -/
  reveal : ∀ q v hd S cms sum ctx msg k s c m, R.pending g a q v (.reveal hd S cms sum ctx msg) → st.committed hd = some v →
    session.Signer.reveal x q k s c m ⦃ r => if ¬ (dig k = g.gid ∧ Approves s c m S ctx msg) then Refuses r .refused else
      let y := step O g a () (.reveal hd S cms sum ctx msg) st
      ∃ sd ∈ y.1, ∃ z ∈ y.2.1.revealed hd, Gives r fun w => bytes w.2.val = sd.bytes ∧ R.revealed g a w.1 hd z ⦄
  sign : ∀ c hd z b, R.revealed g a c hd z → st.revealed hd = some z → session.Signer.sign x c b ⦃ r =>
    if Form.mode ≠ .plain then Refuses r .refused else OnSign O g a st hd z.2 (bytes b.val) r fun _ m y => bytes m.val = answerBytes y ⦄
  /-- Accept bits first: Sign sends the bits of the model's responses, and Respond at most four of these responses. Respond
  does not test the mode. In the other modes no call gives a state of this key that waits for it. -/
  flag : ∀ c hd z b, R.revealed g a c hd z → st.revealed hd = some z → session.Signer.flag x c b ⦃ r =>
    if Form.mode ≠ .flags then Refuses r .refused else OnSign O g a st hd z.2 (bytes b.val) r fun _ o y =>
      bytes o.2.val = flagBytes (fun k => (y k).isSome) ∧ R.flagged g a o.1 hd y ⦄
  /-- Wanted attempts: the request ends with the list of these attempts, and the picks go to the coordinator. -/
  wants : ∀ c hd z b, R.revealed g a c hd z → st.revealed hd = some z → wanted.Signer.sign_wanted x c b ⦃ r =>
    if Form.mode ≠ .wanted then Refuses r .refused else
    ((∀ b' (want : Fin ρ.K → Bool), bytes b.val ≠ b' ++ flagBytes want) → Refuses r .malformed) ∧
    ∀ b' want, bytes b.val = b' ++ flagBytes want → OnSign O g a st hd z.2 b' r fun sd o y =>
      bytes o.1.val = answerBytes (cut want y) ∧
        IsPicked O g o.2 z.2 (∑ j ∈ z.2.S.1, (hs O (.commit g.gid j (sd j))).2) want ⦄
  /-- Two signers: the request is a Reveal request and the other signer's seed, and the answer is Reveal and then Sign. -/
  readPair : ∀ c hd v b, R.committed g a c hd v → pair.Signer.read_pair x c b ⦃ r =>
    if ρ.t ≠ 2 ∨ b.length < 48 then Refuses r .malformed else
    let b' := (bytes b.val).take (b.length - 48)
    ((∀ y : Masked.Req ρ (φ.world κ), ¬ IsReveal a.i b' y) → Refuses r .malformed) ∧
    ∀ hd' S cms sum ctx msg, IsReveal a.i b' (.reveal hd' S cms sum ctx msg) →
      if hd' ≠ hd then Refuses r .refused else if cms a.i ≠ v.commit then Refuses r .coordinator else
        Gives r fun q => R.pending g a q.1 v (.reveal hd S cms sum ctx msg) ∧ bytes q.2.val = (bytes b.val).drop (b.length - 48) ⦄
  signPair : ∀ q v hd S cms sum ctx msg k s c m other, R.pending g a q v (.reveal hd S cms sum ctx msg) → st.committed hd = some v →
    pair.Signer.reveal_and_sign x q k s c m other ⦃ r => OnPair O .plain g a st v (dig k = g.gid ∧ Approves s c m S ctx msg)
      (.reveal hd S cms sum ctx msg) hd other r fun m y => bytes m.val = v.sd.bytes ++ answerBytes y ⦄
  flagPair : ∀ q v hd S cms sum ctx msg k s c m other, R.pending g a q v (.reveal hd S cms sum ctx msg) → st.committed hd = some v →
    pair.Signer.reveal_and_flag x q k s c m other ⦃ r => OnPair O .flags g a st v (dig k = g.gid ∧ Approves s c m S ctx msg)
      (.reveal hd S cms sum ctx msg) hd other r fun o y =>
        bytes o.2.val = v.sd.bytes ++ flagBytes (fun k => (y k).isSome) ∧ R.flagged g a o.1 hd y ⦄

/-! ## The coordinator -/
structure Ends : Prop where
  new : keygen.Relay.new d ⦃ r => Gives r (R.relay · .one) ⦄
  finish : ∀ x (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.finish x v ⦃ r => match t with
    | .five vw pub => if v.length ≠ ρ.n then Refuses r .refused else
      (∀ w ∈ unnamed (parties _) fun j => ∀ s, ¬ Certifies O p vw pub j s (entry v.val (parties _) j), Refuses r w) ∧
      ∀ s, (∀ j, Certifies O p vw pub j (s j) (entry v.val (parties _) j)) →
        Gives r fun out => bytes out.val = recordBytes p ⟨vw, pub, s⟩
    | _ => Refuses r .refused ⦄
structure Relays : Prop extends Ends O p d R where
  round : ∀ x (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.round x v ⦃ r x' =>
    if v.length ≠ ρ.n ∨ t matches .five .. then Refuses r .refused ∧ R.relay x' t else
      (∀ w ∈ unnamed (parties _) fun j => ∀ y, ¬ t.Takes j y (entry v.val (parties _) j), Refuses r w ∧ R.relay x' t) ∧
      ∀ y, (∀ j, t.Takes j y (entry v.val (parties _) j)) → match t.close O p y with
        | .error w => Refuses r w ∧ R.relay x' t
        | .ok t' => Gives r (fun out => Each out.val (parties _) fun i => replyBytes i (y.reply i)) ∧ R.relay x' t' ⦄
/-- At a coordinator of sessions an empty value stands for silence. If one of the values v is empty, a failure names nobody. -/
def judging (l : List (Party (G φ κ))) (v : List (alloc.vec.Vec U8)) (fails : Party (G φ κ) → Prop) : Option Why :=
  (naming l fails).map fun w => if ∃ b ∈ v, b.val = [] then .nobody else w
/-- The same for one value b of the signer j. -/
def sender (j : ℕ) (b : Slice U8) : Why := if b.val = [] then .nobody else .party j
/-- A call on a session at the stage k with one value for each signer: it refuses at another stage or count, names the first
signer whose value fails ok unless a value is empty, and changes nothing when it refuses. -/
def AtStage (g : Group (G φ κ)) (t : Desk φ κ) (k : ℕ) (v : Slice (alloc.vec.Vec U8)) (r : Res α) (x' : coordinator.Session)
    (ok : Fin ρ.n → Bytes → Prop) (next : Prop) : Prop :=
  if t.stage ≠ k ∨ v.length ≠ ρ.t then Refuses r .refused ∧ R.desk g x' t else
    (judging (listOf t.S.1) v.val fun j => ¬ ok j (entry v.val (listOf t.S.1) j)).elim next fun w => Refuses r w ∧ R.desk g x' t
/-- The steps that do not depend on the option of bound sessions. -/
structure Desks (y : group.Group) (g : Group (G φ κ)) : Prop where
  committed : ∀ x t v, R.desk g x t → coordinator.Session.committed x y v ⦃ r x' =>
    AtStage R g t 0 v r x' (fun _ b => ∃ c : Dig × Masked.Wraps ρ × Dig, b = commitBytes c)
      (∀ c : Fin ρ.n → Dig × Masked.Wraps ρ × Dig, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = commitBytes (c j)) →
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => (c j).2.2.bytes) ∧
          R.desk g x' { t with stage := 1, cm := fun j => (c j).1, sw := fun j => (c j).2.1 }) ⦄
  reveal : ∀ x t ctx msg, R.desk g x t → Room msg.length → coordinator.Session.reveal x ctx msg ⦃ r x' =>
    if 255 < ctx.length ∨ t.stage ≠ 1 then Refuses r .refused ∧ R.desk g x' t else
      Gives r (fun out => Each out.val (listOf t.S.1) fun j => revealBytes (t.hd j) t.S t.cm t.sum (bytes ctx.val) (bytes msg.val)) ∧
        R.desk g x' { t with stage := 2, ctx := bytes ctx.val, msg := bytes msg.val } ⦄
  signed : ∀ x t v, R.desk g x t → coordinator.Session.signed x y v ⦃ r x' =>
    if Form.mode = .flags then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 3 v r x' (fun _ b => ∃ z, b = answerBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome → t.want k ∧ (t.pick O g k).isSome)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq), (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = answerBytes (z j)) →
        Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧
          R.desk g x' { t with stage := 5, passed := (Finset.univ.filter (t.Every z)).card }) ⦄
  /-- Accept bits first: the coordinator asks for the first four attempts that all signers accept. -/
  flagged : ∀ x t v, R.desk g x t → coordinator.Session.flagged x y v ⦃ r x' =>
    if Form.mode ≠ .flags then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 3 v r x' (fun _ b => ∃ f, b = flagBytes f ∧ ∀ k : Fin ρ.K, f k → (t.pick O g k).isSome)
      (∀ f : Fin ρ.n → Fin ρ.K → Bool, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = flagBytes (f j)) →
        let all k := ∀ j ∈ t.S.1, f j k
        Gives r (fun out => out.map (owned ·.val) = if ∀ k, ¬ all k then none else
          some ((listOf t.S.1).map fun j => (t.hd j).bytes ++ flagBytes (firstFour all))) ∧
          R.desk g x' { t with stage := 4, want := firstFour all, passed := (Finset.univ.filter all).card }) ⦄
  responded : ∀ x t v, R.desk g x t → coordinator.Session.responded x y v ⦃ r x' =>
    AtStage R g t 4 v r x' (fun _ b => ∃ z, b = responsesBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome = t.want k)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq),
        (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = responsesBytes (z j) ∧ ∀ k, (z j k).isSome = t.want k) →
        Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧ R.desk g x' { t with stage := 5 }) ⦄
  /-- A session holds the name of its group, and each call that takes a group refuses one of another name and changes nothing.
  The coordinator of the open form refuses this key. -/
  strange : (∀ x t, R.desk g x t → dig x.gid = g.gid) ∧ (∀ x : coordinator.Session, dig x.gid ≠ g.gid → ∀ v i b c picks,
    coordinator.Session.committed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.revealed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.revealed_first x y v i ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.follow x y b picks ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.signed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.flagged x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.responded x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    rime.pair.Session.pair_request x y i b c ⦃ r => Refuses r .refused ⦄) ∧
    ∀ s hds salts, judge.OpenSession.begin y s hds salts ⦃ r => Refuses r .refused ⦄
structure Coordinates (y : group.Group) (g : Group (G φ κ)) : Prop extends Desks O R y g where
  begin : ∀ (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)), coordinator.Session.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else
      (judging (listOf S.1) hds.val fun j => (entry hds.val (listOf S.1) j).length ≠ 64).elim
        (Gives r fun z => owned z.2.val = List.zipWith (fun h s => bytes h.val ++ bytes s.val) hds.val salts.val ∧
          R.desk g z.1 ⟨0, S, fun j => fix 64 (entry hds.val (listOf S.1) j), 0, 0, [], [], 0, 0, 0, fun _ => true, 0, 0⟩) (Refuses r) ⦄
  revealed : ∀ x t v, R.desk g x t → coordinator.Session.revealed x y v ⦃ r x' =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    let t' : Desk φ κ := { t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2 }
    if Form.mode = .wanted then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 2 v r x' (fun j b => b.length = 48 ∧ (hs O (.commit g.gid j (sd j))).1 = t.cm j)
      (if ∀ k, t'.pick O g k = none then Refuses r .nobody ∧ R.desk g x' t else
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => signBytes (t.hd j) t.S sd) ∧
          R.desk g x' { t' with stage := 3, made := (Finset.univ.filter fun k => (t'.pick O g k).isSome).card }) ⦄
  /-- Wanted attempts: the signer near the coordinator answers first, and the others are asked for what it accepted. -/
  first : ∀ x t v (i : U16), R.desk g x t → coordinator.Session.revealed_first x y v i ⦃ r x' =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    if Form.mode ≠ .wanted ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 2 v r x' (fun j b => b.length = 48 ∧ (hs O (.commit g.gid j (sd j))).1 = t.cm j)
      (∀ j : Fin ρ.n, j.val + 1 = i.val → Gives r (fun out => bytes out.val = signBytes (t.hd j) t.S sd ++ flagBytes fun _ : Fin ρ.K => true) ∧
        R.desk g x' { t with stage := 6, pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2, sd := sd, near := i.val }) ⦄
  /-- The picks come from Sign under the key, in any session and for any list. They must name this session, and hold a pick
  for each bit of the near signer. -/
  follow : ∀ x t b c z pad all, R.desk g x t → (dig c.gid = g.gid → IsPicked O g c z pad all) →
    coordinator.Session.follow x y b c ⦃ r x' => if t.stage ≠ 6 ∨ dig c.gid ≠ g.gid then Refuses r .refused ∧ R.desk g x' t else
      ((∀ (want : Fin ρ.K → Bool) rest, bytes b.val ≠ flagBytes want ++ rest) → Refuses r (sender t.near b) ∧ R.desk g x' t) ∧
      ∀ want rest, bytes b.val = flagBytes want ++ rest → let t' : Desk φ κ := { t with pad := pad }
        if z.mu = t.mu O g ∧ members z.S.1 (z.commits ·) = members t.S.1 (t.cm ·) ∧ z.sum = t.sum ∧
            ∀ k, want k → (cut all (t'.pick O g) k).isSome then
          Gives r (fun out => out.map (owned ·.val) = if ∀ k, ¬ want k then none else
            some (((listOf t.S.1).filter (·.val + 1 ≠ t.near)).map fun j => signBytes (t.hd j) t.S t.sd ++ flagBytes want)) ∧
            R.desk g x' { t' with stage := if ∀ k, ¬ want k then 5 else 3, want := want
                                  made := (Finset.univ.filter fun k => (cut all (t'.pick O g) k).isSome).card }
        else Refuses r (sender t.near b) ∧ R.desk g x' t ⦄
  /-- Two signers: the Reveal value c of the signer i passes the tests of Reveal before it goes to the peer. -/
  pair : ∀ x t (i : U16) (b c : Slice U8), R.desk g x t → Room b.length → pair.Session.pair_request x y i b c ⦃ r =>
    if ρ.t ≠ 2 ∨ t.stage ≠ 2 ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val then Refuses r .refused else ∀ j : Fin ρ.n, j.val + 1 = i.val →
      if c.length = 48 ∧ (hs O (.commit g.gid j (fixed 48 c.val))).1 = t.cm j then Gives r fun out => out.val = b.val ++ c.val
      else Refuses r (sender i.val c) ⦄
  split : ∀ x t j (b : Slice U8), R.desk g x t → rime.pair.Session.split_reply x j b ⦃ r =>
    if b.length < 48 then Refuses r (sender j.val b) else Gives r fun z => z.1.val = b.val.take 48 ∧ z.2.val = b.val.drop 48 ⦄
  counts : ∀ x t, R.desk g x t → coordinator.Session.attempts x ⦃ a b => a.val = t.made ∧ b.val = t.passed ⦄ ∧
    coordinator.Session.impl.members x ⦃ l => nats l.val = (listOf t.S.1).map (·.val + 1) ⦄ ∧
    coordinator.Session.is_bound x ⦃ b => b = false ⦄

/-- The bytes are a description that the game accepts, at some row. -/
def Describes (b : Bytes) : Prop := ∃ ρ ∈ served, ∃ (label : Bytes) (keys : Fin ρ.n → B 2592), label.length < 256 ∧
  Function.Injective keys ∧ b = [1, suite ρ, .ofNat 256 ρ.t, .ofNat 256 ρ.n, .ofNat 256 label.length] ++ (attempts ρ).elim [] le16 ++ label ++
    (List.ofFn keys).flatMap B.bytes
/-- The byte x names no suite, an option that its suite does not serve with t signers, or a suite of shaped nonces without bound sessions. -/
def Unserved (x t : ℕ) : Prop :=
  x % 32 = 0 ∨ 19 < x % 32 ∨ (32 ≤ x ∧ x % 32 ∈ [9, 10, 13, 14, 16]) ∨ (64 ≤ x % 128 ∧ (x % 32 ∉ [1, 3, 5, 6, 15, 17] ∨ t < 3)) ∨
    (x < 128 ∧ x % 32 ∈ [15, 17, 18, 19])
/-- The byte x names a suite of the mode, for n parties. Suite 2 has rows above five parties, which the model lacks. -/
def Ours (x n : ℕ) : Prop := let o := (if Form.fewer then 32 else 0) + if Form.bound then 128 else 0
  match Form.mode with | .plain => x = 1 + o ∨ x = 5 + o | .flags => x = 2 + o ∧ n ≤ 5 | .wanted => x = 65 + o ∨ x = 69 + o
/-- The byte x names the suite 1, 2 or 5, with any options, at a size t of n that has no row. Or it names fewer attempts,
and k is at most t or, in these suites up to five parties, above the K of the row. -/
def Unfit (x t n k : ℕ) : Prop :=
  let rows := if x % 32 = 1 then stockRows else if x % 32 = 2 then flagRows else if x % 32 = 5 then gaussRows else []
  (x % 32 ∈ [1, 2, 5] ∧ (∀ ρ ∈ rows, ¬ (ρ.t = t ∧ ρ.n = n)) ∧
    (x % 32 = 2 → (t, n) ∉ [(2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (6, 6)])) ∨
  (32 ≤ x % 64 ∧ (k ≤ t ∨ ∃ ρ ∈ rows, ρ.t = t ∧ ρ.n = n ∧ ρ.K < k))
/-- Strings of under 2^31 bytes that name a suite of the mode, nothing that is served or an unfit size or count, and are no such description, are
refused (V1). -/
def Refused : Prop := ∀ d : Slice U8, d.length < 2 ^ 31 →
  (∀ x ∈ (bytes d.val)[1]?, ∀ t ∈ (bytes d.val)[2]?, ∀ n ∈ (bytes d.val)[3]?, Unserved x.val t.val ∨ Ours x.val n.val ∨
    Unfit x.val t.val n.val (Rust.number (((bytes d.val).drop 5).take 2))) →
  ¬ Describes (bytes d.val) →
  keygen.Relay.new d ⦃ r => Refuses r .malformed ⦄ ∧ ∀ s fresh b, keygen.KeyGen.start s d fresh ⦃ r => Refuses r .malformed ⦄ ∧
    group.group d b ⦃ Stops ⦄ ∧ session.Signer.recover s d b ⦃ Stops ⦄ ∧ (∀ v, confirm.confirm d b v ⦃ Stops ⦄) ∧
    confirm.check_confirmed d b ⦃ Stops ⦄ ∧ ∀ gid j v c, repair.repair_key s d b j ⦃ Stops ⦄ ∧
      repair.Signer.take_parcels s d b gid j v ⦃ Stops ⦄ ∧ repair.Signer.recover_repaired s d b j c ⦃ Stops ⦄

omit [Form] X in
/-- In each suite, the crate's reading of a head under fewer attempts returns, and a row that it gives has the count k that it is handed, above T
and within the row's own. The claims above join k to the bytes for the suites that they cover. -/
def Counted : Prop := ∀ (x t n : U8) (k : U16), describe.row_of x t n k ⦃ o => ∀ row ∈ o, 32 ≤ x.val % 64 →
  row.attempts.val = k.val ∧ t.val < k.val ∧ ∃ j s row₀, (x % 32#u8 : Result U8) = .ok j ∧ params.Suite.of j = .ok (some s) ∧
    params.Row.find s (core.convert.num.FromU16U8.from t) (core.convert.num.FromU16U8.from n) = .ok (some row₀) ∧ k.val ≤ row₀.attempts.val ⦄

/-- Acknowledge signs the name of its key by this function, which the game lets the adversary call on any name. -/
def Acknowledges : Prop := ∀ s (gid : Slice U8) fresh (c : Slice U8), gid.length = 64 → bytes c.val = ascii "ack" →
  describe.identity_sign s c gid fresh ⦃ r => Matches r (run O () (Model.identitySign (key s) "ack" (fixed 64 gid.val) (key fresh)))
    .nobody fun m y => bytes m.val = B.bytes (n := 4627) y ⦄

/-- All calls, for each row of the mode, each instance of the outside calls and each description that the game
accepts. -/
def Refines : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (O : Oracles φ κ), Computes φ O →
  (∀ s, describe.identity_key s ⦃ r => let xi := hk O (.identity (key s))
    if φ.made xi then Gives r fun k => bytes k.val = (φ.pub xi).bytes else Refuses r .nobody ⦄) ∧
  Acknowledges O ∧ Refused ∧ ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    describe.description_id d ⦃ a => dig a = pid O p ⦄ ∧
    (∀ (t : U8) (k : U16) (label : Slice U8) (keys : Slice (alloc.vec.Vec U8)), t.val = ρ.t → (k.val ≠ 0 ↔ Form.fewer) → bytes label.val = p.name →
      Each keys.val (parties _) (fun j => B.bytes (n := 2592) (p.keys j)) →
      describe.describe_with (suiteName ρ) ⟨false, Form.mode = .wanted, k⟩ t label keys ⦃ x =>
        bytes x.val = paramsBytes { wire φ κ with attempts := if Form.fewer then some k.val else none } p ⦄ ∧
        (Form.mode ≠ .wanted → ¬ Form.fewer → describe.describe (suiteName ρ) false t label keys ⦃ x => x.val = d.val ⦄)) ∧
    ∃ R : Links φ κ, Keys O p d R ∧ Relays O p d R ∧
      (∀ x g a st, R.signer x g a → Signs O R x g a st) ∧ ∀ y g, R.group y g → Coordinates O R y g
end Rime.Tie
