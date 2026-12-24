import Refine.RimeStamped.Statement.Coordinator
/-! # The claims on calls

The claims have the form of Refine/Rime87/Statement/Calls. Relations exist between the states of the code and the model's,
which Start, Recover and Begin set up and each call keeps. Each claim says that the call returns on all incoming bytes, in
the translators' model of vectors, where memory does not run out, and it fixes the bytes of the reply, the next state and
the reason of a refusal. Where a claim says Stops, the reason is one of two. The model of a session is Stamped.step at caps
that allow every step, on a link that holds the one state that the call takes. The model has no coordinator and no
reasons, so the tie defines these. The description is the caller's own input, and so is the coordinator's message. The
coordinator of the masked form takes such a key and has no claim here, and neither have the later calls of the open form's
coordinator, the module parts and the calls of host.rs, open_link.rs and clear_link.rs. That no state of another form bears this key's name rests on the code of these forms.
Each step takes its state by value, so the compiler lets a caller use it once; the translation does not show this. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
open Stamped (Token Batch Link)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

/-- Relations between the states of the code and those of the model. The coordinator's states hold the signers, their
handles, the batch, the seeds and the request. -/
structure Links (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  run : Party (G φ κ) → Key → keygen.KeyGen → Run (G φ κ) → Prop
  group : group.Group → Group (G φ κ) → Prop
  signer : session.Signer → Group (G φ κ) → Held (G φ κ) → Prop
  seeded : session.Signer → Key → Prop
  relay : keygen.Relay → Board φ κ → Prop
  offer : Group (G φ κ) → Held (G φ κ) → session.Offer → Dig → Prop
  drawn : Group (G φ κ) → Held (G φ κ) → once.Drawn → Token ρ (φ.world87 κ) → Prop
  bound : Group (G φ κ) → Held (G φ κ) → once.Bound → Token ρ (φ.world87 κ) → Batch ρ → Prop
  asked : Group (G φ κ) → Held (G φ κ) → once.Asked → Token ρ (φ.world87 κ) → Batch ρ → Asked ρ → Prop
  begun : Group (G φ κ) → batch.Batch → SignerSet (G φ κ) → (Fin ρ.n → Dig) → Prop
  listed : Group (G φ κ) → batch.Listed → SignerSet (G φ κ) → (Fin ρ.n → Dig) → Batch ρ → Prop
  ready : Group (G φ κ) → batch.Ready → SignerSet (G φ κ) → (Fin ρ.n → Dig) → Batch ρ → (Fin ρ.n → Seed) → Prop
  signing : Group (G φ κ) → batch.Signing → SignerSet (G φ κ) → Batch ρ → Asked ρ → Prop
variable [X : rime.Ext] (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8) (R : Links φ κ)

/-! ## A party in key generation and recovery, on the description p with the bytes d -/
/-- A call on recovery data b refuses data of another description, then data that do not decode. -/
def OnRecord (b : Bytes) (r : Res α) (next : RecoveryData (G φ κ) → Prop) : Prop :=
  (¬ headBytes p <+: b → Refuses r .refused) ∧ (headBytes p <+: b → (∀ y, ¬ IsRecord p b y) → Refuses r .malformed) ∧
    ∀ y, IsRecord p b y → next y
/-- The bytes s are party j's acknowledgement of the key. -/
def Acks (g : Group (G φ κ)) (j : Party (G φ κ)) (s : Bytes) : Prop :=
  s.length = 4627 ∧ φ.verify (p.keys j) (context "ack") g.gid.bytes (fix 4627 s)
structure Keys : Prop where
  start : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
    Matches r (run O (key fresh) (Model.round1 p (key s) i)) .nobody fun x y => bytes x.2.val = messageBytes y.1 ∧ R.run i (key s) x.1 y.2 ⦄
  unlisted : ∀ s fresh, (∀ i, ¬ Lists O p i (key s)) → keygen.KeyGen.start s d fresh ⦃ r => Refuses r .nobody ⦄
  reply : ∀ i s a a' b, R.run i s a a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (Model.round tests p s i a' y)) (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.run i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄
  check : ∀ b, group.group d b ⦃ r => OnRecord p (bytes b.val) r fun y => Matches r (run O () (Mldsa87.check p y)) .nobody R.group ⦄
  shows : ∀ x g, R.group x g → group.Group.public_key x ⦃ k => bytes k.val = g.pk.encode ⦄ ∧
    group.Group.impl.gid x ⦃ a => dig a = g.gid ⦄ ∧ group.Group.description_id x ⦃ a => dig a = pid O p ⦄
  recover : ∀ s b, session.Signer.recover s d b ⦃ r => OnRecord p (bytes b.val) r fun y =>
    ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) →
      Matches r (run O () (Mldsa87.recover p (key s) i y)) (recoverBlame O p (key s) i y) fun x z => R.signer x z.1 z.2 ∧ R.seeded x (key s) ⦄
  acknowledge : ∀ x g a s fresh, R.signer x g a → R.seeded x s → confirm.Signer.acknowledge x fresh ⦃ r =>
    Matches r (run O () (Model.identitySign s "ack" g.gid (key fresh))) .nobody fun m y => bytes m.val = B.bytes (n := 4627) y ⦄
  joins : ∀ b (v : Slice (alloc.vec.Vec U8)), confirm.confirm d b v ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Mldsa87.check p y)).elim (Refuses r .nobody) fun g => if v.length ≠ ρ.n then Refuses r .refused else
      (unnamed (parties (G φ κ)) (fun j => (entry v.val (parties _) j).length ≠ 4627) <|>
        unnamed (parties _) fun j => ¬ Acks p g j (entry v.val (parties _) j)).elim
        (Gives r fun out => bytes out.val = confirmedBytes (bytes b.val) (owned v.val)) (Refuses r) ⦄
  confirmed : ∀ b, confirm.check_confirmed d b ⦃ r =>
    ((∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]) → Refuses r .malformed) ∧
    ∀ data rest, data.length < 2 ^ 32 → bytes b.val = confirmedBytes data [rest] → OnRecord p data r fun y =>
      (run O () (Mldsa87.check p y)).elim (Refuses r .nobody) fun g => if rest.length ≠ 4627 * ρ.n then Refuses r .malformed else
        (unnamed (parties _) fun j => ¬ Acks p g j ((rest.drop (4627 * j.val)).take 4627)).elim (Gives r (R.group · g)) (Refuses r) ⦄
  /-- These keys have no repair: each call refuses as the check of its data does, and else as refused. -/
  repairs : ∀ s b gid j, confirm.check_confirmed d b ⦃ r => repair.repair_key s d b j ⦃ After r ⦄ ⦄ ∧ group.group d b ⦃ r =>
    (∀ v, repair.Signer.take_parcels s d b gid j v ⦃ After r ⦄) ∧ ∀ c, repair.Signer.recover_repaired s d b j c ⦃ After r ⦄ ⦄
  /-- The clear form, shaped nonces and the coordinator of the open form take no such key. -/
  others : (∀ s b, group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧ session.Signer.recover s d b ⦃ r =>
      clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄) ∧
    ∀ x g s v salts, R.group x g → judge.OpenSession.begin x s v salts ⦃ r => Refuses r .refused ⦄
  stuck : Stuck
  sizes : ∀ x g, R.group x g → group.Group.impl.row x ⦃ r => r.t.val = ρ.t ∧ r.n.val = ρ.n ∧ r.attempts.val = ρ.K ∧
    params.Row.form r ⦃ f => f = .Stamped ⦄ ∧ params.Row.impl.attempts r ⦃ k => k.val = ρ.K ⦄ ⦄
  holds : ∀ x g a, R.signer x g a → session.Signer.group x ⦃ y => R.group y g ⦄ ∧ session.Signer.party x ⦃ j => j.val = number a.i ⦄
  /-- The seed that a signer holds, and that its hedge hashes, is the one given to Recover. -/
  keeps : ∀ x s, R.seeded x s → key x.seed = s

/-! ## A party in a session -/
/-- The state names another key or another party. -/
def Foreign (w : session.Owner) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop := dig w.gid ≠ g.gid ∨ w.i.val ≠ number a.i
/-- The bytes are a Sign request on the signer set S. -/
def IsAsk (S : SignerSet (G φ κ)) (b : Bytes) (u : Dig) (y : Asked ρ) : Prop := y.ctx.length ≤ 189 ∧ b = u.bytes ++ askedBytes S y
/-- The application approved this signer set, context and message. -/
def Approves (s : U16) (c m : Slice U8) (S : SignerSet (G φ κ)) (y : Asked ρ) : Prop :=
  s.val = setNo S.1 ∧ bytes c.val = y.ctx ∧ bytes m.val = y.msg
structure Signs (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop where
  offer : ∀ fresh, session.Signer.offer x fresh ⦃ o m =>
    ∃ u ∈ (step O g a (seed fresh) .offer ⟨none, none⟩).1, bytes m.val = u.bytes ∧ R.offer g a o u ⦄
  commit : ∀ o hd b fresh, R.offer g a o hd → once.Signer.commit_once x o b fresh ⦃ r =>
    ((∀ u salt (S : SignerSet (G φ κ)), a.i ∈ S.1 → bytes b.val ≠ commitRequestBytes u salt S) → Refuses r .malformed) ∧
    ∀ u salt (S : SignerSet (G φ κ)), a.i ∈ S.1 → bytes b.val = commitRequestBytes u salt S → if u ≠ hd then Refuses r .refused else
      let y := step O g a (seed fresh) (.commit u salt S) ⟨some hd, none⟩
      Matches r y.1 .nobody fun z rep => bytes z.2.2.val = commitBytes rep ∧ R.offer g a z.2.1 rep.2.2 ∧
        ∃ k, y.2.1.other = some (k, none) ∧ R.drawn g a z.1 k ⦄
  bind : ∀ w k b, R.drawn g a w k → once.Signer.bind x w b ⦃ r =>
    ((∀ (u : Dig) c, bytes b.val ≠ u.bytes ++ listedBytes k.S c) → Refuses r .malformed) ∧
    ∀ (u : Dig) c, bytes b.val = u.bytes ++ listedBytes k.S c → if u ≠ k.u then Refuses r .refused else
      Matches r (step O g a () (.bind u c.cms c.total) ⟨none, some (k, none)⟩).1 .coordinator
        fun z rep => bytes z.2.val = rep.bytes ∧ R.bound g a z.1 k c ⦄
  /-- The tests that come before the approval are all tests of the model's Sign. -/
  ask : ∀ w k c b, R.bound g a w k c → once.Signer.ask x w b ⦃ r =>
    ((∀ u y, ¬ IsAsk k.S (bytes b.val) u y) → Refuses r .malformed) ∧
    ∀ u y, IsAsk k.S (bytes b.val) u y → if u ≠ k.u then Refuses r .refused else
      Matches r (step O g a () (y.req u) ⟨none, some (k, some c)⟩).1 (askBlame O g.gid k.S c.cms y.sd)
        fun z _ => R.asked g a z k c y ⦄
  asks : ∀ q k c y, R.asked g a q k c y → once.Asked.signers q ⦃ s => s.val = setNo k.S.1 ⦄ ∧
    once.Asked.impl.ctx q ⦃ z => bytes z.val = y.ctx ⦄ ∧ once.Asked.impl.msg q ⦃ z => bytes z.val = y.msg ⦄
  /-- The approval names the key n, which must be that of the signer. -/
  sign : ∀ q k c y n s e m, R.asked g a q k c y → once.Signer.sign_once x q n s e m ⦃ r =>
    if ¬ (dig n = g.gid ∧ Approves s e m k.S y) then Refuses r .refused else
      ∃ z ∈ (step O g a () (y.req k.u) ⟨none, some (k, some c)⟩).1, Gives r fun out => bytes out.val = answerBytes z ⦄
  /-- A state of another key or party is refused, and so is an approval that names another key. -/
  foreign : (∀ o b fresh, Foreign o.owner g a → once.Signer.commit_once x o b fresh ⦃ Stops ⦄) ∧
    (∀ w b, Foreign w.x.owner g a → once.Signer.bind x w b ⦃ Stops ⦄) ∧ (∀ w b, Foreign w.x.owner g a → once.Signer.ask x w b ⦃ Stops ⦄) ∧
    ∀ q n s e m, dig n ≠ g.gid ∨ Foreign q.b.x.owner g a → once.Signer.sign_once x q n s e m ⦃ r => Refuses r .refused ⦄
  /-- The other forms give no state after an offer under this key, their later steps refuse a state of another key or party
  and an approval under another key, and no seed leaves for a repair. -/
  forms : (∀ o b fresh, session.Signer.commit x o b fresh ⦃ Stops ⦄) ∧ (∀ w b, once.Signer.ask_plain x w b ⦃ Stops ⦄) ∧
    (∀ c b, pair.Signer.read_pair x c b ⦃ Stops ⦄ ∧ (Foreign c.owner g a → session.Signer.read_reveal x c b ⦃ Stops ⦄)) ∧
    (∀ q n s c m b, dig n ≠ g.gid ∨ Foreign q.c.owner g a → session.Signer.reveal x q n s c m ⦃ Stops ⦄ ∧
      pair.Signer.reveal_and_sign x q n s c m b ⦃ Stops ⦄ ∧ pair.Signer.reveal_and_flag x q n s c m b ⦃ Stops ⦄) ∧
    (∀ c b, session.Signer.sign x c b ⦃ Stops ⦄ ∧ session.Signer.flag x c b ⦃ Stops ⦄ ∧ wanted.Signer.sign_wanted x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → session.Signer.respond_to x c b ⦃ Stops ⦄) ∧
    (∀ fresh, rime.open.Signer.open_offer x fresh ⦃ r => Refuses r .refused ⦄) ∧
    (∀ o b fresh, rime.open.Signer.open_commit x o b fresh ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → rime.open.Signer.read_open_reveal x c b ⦃ Stops ⦄ ∧ rime.open.Signer.read_open_pair x c b ⦃ Stops ⦄) ∧
    (∀ q n s c m b, dig n ≠ g.gid ∨ Foreign q.c.owner g a →
      rime.open.Signer.open_reveal x q n s c m ⦃ Stops ⦄ ∧ rime.open.Signer.open_reveal_and_sign x q n s c m b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.c.owner g a → rime.open.Signer.open_sign x c b ⦃ Stops ⦄) ∧
    ∀ gid j ek, repair.Signer.repair_parcel x gid j ek ⦃ r => Refuses r .refused ⦄
  /-- A hedged request has a hash of the seed, the salt and the fresh bytes in place of the salt. The request must begin with the handle of an offer
  of this key and party. -/
  hedged : ∀ o b fresh, stuck.Signer.hedged x o b fresh ⦃ r => if b.length < 96 then Refuses r .malformed else
    if Foreign o.owner g a ∨ b.val.take 64 ≠ o.hd.val then Refuses r .refused else Gives r fun m =>
    bytes m.val = (bytes b.val).take 64 ++ first (O.shake256 (frame "rime/keygen/hedge"
      [(key x.seed).bytes, ((bytes b.val).drop 64).take 32, (key fresh).bytes])) 32 ++ (bytes b.val).drop 96 ⦄
  /-- The secret coin of the code returns, and it gives 0 exactly where the coin of the model ends the session. -/
  coin : ∀ q k c y, R.asked g a q k c y → once.Signer.stays x q.b.x.tk ⦃ r =>
    r = 0#u8 ↔ low (n := 48) ρ.eb (Prf.use φ.F a.rootKey (.abort k.tau)) = true ⦄
  /-- An offer of the model's handle is one of this key and party, and holds this handle. -/
  mine : ∀ o hd, R.offer g a o hd → ¬ Foreign o.owner g a ∧ bytes o.hd.val = hd.bytes

/-! ## The coordinator -/
structure Relays : Prop where
  new : keygen.Relay.new d ⦃ r => Gives r (R.relay · .one) ⦄
  round : ∀ x (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.round x v ⦃ r x' =>
    if v.length ≠ ρ.n ∨ t matches .five .. then Refuses r .refused ∧ R.relay x' t else
      (∀ w ∈ unnamed (parties _) fun j => ∀ y, ¬ t.Takes j y (entry v.val (parties _) j), Refuses r w ∧ R.relay x' t) ∧
      ∀ y, (∀ j, t.Takes j y (entry v.val (parties _) j)) → match t.close O p y with
        | .error w => Refuses r w ∧ R.relay x' t
        | .ok t' => Gives r (fun out => Each out.val (parties _) fun i => replyBytes i (y.reply i)) ∧ R.relay x' t' ⦄
  finish : ∀ x (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.finish x v ⦃ r => match t with
    | .five vw pub => if v.length ≠ ρ.n then Refuses r .refused else
      (∀ w ∈ unnamed (parties _) fun j => ∀ s, ¬ Certifies O p vw pub j s (entry v.val (parties _) j), Refuses r w) ∧
      ∀ s, (∀ j, Certifies O p vw pub j (s j) (entry v.val (parties _) j)) →
        Gives r fun out => bytes out.val = recordBytes p ⟨vw, pub, s⟩
    | _ => Refuses r .refused ⦄
/-- At a coordinator of sessions an empty value stands for silence. If one of the values v is empty, a failure names nobody. -/
def judging (l : List (Party (G φ κ))) (v : List (alloc.vec.Vec U8)) (fails : Party (G φ κ) → Prop) : Option Why :=
  (naming l fails).map fun w => if ∃ b ∈ v, b.val = [] then .nobody else w
/-- A call with one value for each signer refuses another count, and names the first signer whose value fails ok, unless a value is empty. -/
def OnValues (S : SignerSet (G φ κ)) (v : Slice (alloc.vec.Vec U8)) (r : Res α) (ok : Fin ρ.n → Bytes → Prop) (next : Prop) : Prop :=
  if v.length ≠ ρ.t then Refuses r .refused else (judging (listOf S.1) v.val fun j => ¬ ok j (entry v.val (listOf S.1) j)).elim next (Refuses r)
structure Coordinates (y : group.Group) (g : Group (G φ κ)) : Prop where
  begin : ∀ (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)), batch.Batch.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if salts.length ≠ ρ.t then Refuses r .refused else OnValues S hds r (fun _ b => b.length = 64)
        (Gives r fun z => owned z.2.val = List.zipWith (fun h s => bytes h.val ++ bytes s.val ++ le16 (setNo S.1)) hds.val salts.val ∧
          R.begun g z.1 S fun j => fix 64 (entry hds.val (listOf S.1) j)) ⦄
  committed : ∀ x S hd v, R.begun g x S hd → batch.Batch.committed x y v ⦃ r =>
    OnValues S v r (fun _ b => ∃ c : Dig × Wh ρ × Dig, b = commitBytes c)
      (∀ c : Fin ρ.n → Dig × Wh ρ × Dig, (∀ j ∈ S.1, entry v.val (listOf S.1) j = commitBytes (c j)) →
        Gives r fun z => Each z.2.val (listOf S.1) (fun j => (c j).2.2.bytes) ∧
          R.listed g z.1 S hd ⟨fun j => (c j).1, totalOf S fun j => (c j).2.1⟩) ⦄
  bind : ∀ x S hd c, R.listed g x S hd c → batch.Listed.bind x ⦃ out => Each out.val (listOf S.1) fun j => (hd j).bytes ++ listedBytes S c ⦄
  /-- It names the first value of another length unless one is empty, and then the first seed that does not open its commitment. -/
  bound : ∀ x S hd c v, R.listed g x S hd c → batch.Listed.bound x y v ⦃ r =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf S.1) j)
    OnValues S v r (fun _ b => b.length = 48) <| OnValues S v r (fun j _ => (hs O (.commit g.gid j (sd j))).1 = c.cms j)
      (Gives r (R.ready g · S hd c sd)) ⦄
  plain : ∀ x salt ctx msg, batch.Listed.sign_plain x y salt ctx msg ⦃ r => Refuses r .refused ⦄
  /-- It takes the first counter whose content passes. A refusal gives the batch back. -/
  sign : ∀ x S hd c sd (ctx msg : Slice U8), R.ready g x S hd c sd → Room msg.length → batch.Ready.sign x y ctx msg ⦃ r =>
    let asked (n : ℕ) : Asked ρ := ⟨sd, counter n, bytes ctx.val, bytes msg.val⟩
    let back (w : Why) : Prop := ∃ e, r = .Err e ∧ why e.abort = w ∧ e.ready = x
    if 189 < ctx.length then back .refused else
      ((List.range (2 ^ 16)).find? fun n => decide (Passes O g S c (asked n))).elim (back .nobody) fun n =>
        ∃ z, r = .Ok z ∧ Each z.2.val (listOf S.1) (fun j => (hd j).bytes ++ askedBytes S (asked n)) ∧ R.signing g z.1 S c (asked n) ⦄
  signed : ∀ x S c q v, R.signing g x S c q → batch.Signing.signed x y v ⦃ r =>
    OnValues S v r (fun _ b => ∃ z, b = answerBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome → (pickAt O g S c q k).isSome)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq), (∀ j ∈ S.1, entry v.val (listOf S.1) j = answerBytes (z j)) →
        Gives r fun out => out.map (bytes ·.val) =
          (firstSignature O g S c q z).map ((digestOf O g S c q).bytes ++ q.ctr.bytes ++ ·)) ⦄
  /-- A batch holds the name of its group, and each call that takes a group refuses one of another name. -/
  strange : (∀ x S hd, R.begun g x S hd → dig x.gid = g.gid) ∧ (∀ x S hd c, R.listed g x S hd c → dig x.b.gid = g.gid) ∧
    (∀ x S hd c sd, R.ready g x S hd c sd → dig x.l.b.gid = g.gid) ∧ (∀ x S c q, R.signing g x S c q → dig x.l.b.gid = g.gid) ∧
    (∀ (x : batch.Batch) v, dig x.gid ≠ g.gid → batch.Batch.committed x y v ⦃ r => Refuses r .refused ⦄) ∧
    (∀ (x : batch.Listed) v, dig x.b.gid ≠ g.gid → batch.Listed.bound x y v ⦃ r => Refuses r .refused ⦄) ∧
    (∀ (x : batch.Ready) c m, dig x.l.b.gid ≠ g.gid → batch.Ready.sign x y c m ⦃ r => r = .Err ⟨x, .Refused⟩ ⦄) ∧
    ∀ (x : batch.Signing) v, dig x.l.b.gid ≠ g.gid → batch.Signing.signed x y v ⦃ r => Refuses r .refused ⦄

/-- The verifier of the form takes a stamp and then a signature that FIPS 204's Verify accepts, within the bounds of the crate
mldsa, under the context that the stamp heads. This is the test of signature above, and the premise of Judged. -/
def Verifies : Prop := ∀ pk ctx msg sig : Slice U8, once.verify_stamped pk ctx msg sig ⦃ r => r = true ↔ sig.length = 66 + 4627 ∧
  ctx.length ≤ 189 ∧ Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used (bytes pk.val) (bytes msg.val) ((bytes sig.val).drop 66)
    ((bytes sig.val).take 66 ++ bytes ctx.val) = some (some true) ⦄
/-- The bytes are a description that the game accepts, at some row. -/
def Describes (b : Bytes) : Prop := ∃ ρ ∈ served, ∃ (label : Bytes) (keys : Fin ρ.n → B 2592), label.length < 256 ∧
  Function.Injective keys ∧ b = [1, 10, .ofNat 256 ρ.t, .ofNat 256 ρ.n, .ofNat 256 label.length] ++ label ++ (List.ofFn keys).flatMap B.bytes
/-- Strings of under 2^31 bytes that name suite 10, with or without an option, and are no such description are refused (V1). -/
def Refused : Prop := ∀ d : Slice U8, d.length < 2 ^ 31 → (∀ x ∈ (bytes d.val)[1]?, x.val % 32 = 10) → ¬ Describes (bytes d.val) →
  keygen.Relay.new d ⦃ r => Refuses r .malformed ⦄ ∧ ∀ s fresh b, keygen.KeyGen.start s d fresh ⦃ r => Refuses r .malformed ⦄ ∧
    group.group d b ⦃ Stops ⦄ ∧ session.Signer.recover s d b ⦃ Stops ⦄ ∧ (∀ v, confirm.confirm d b v ⦃ Stops ⦄) ∧
    confirm.check_confirmed d b ⦃ Stops ⦄ ∧ halves.ClearGroup.new d b ⦃ Stops ⦄ ∧ clear.ClearSigner.recover s d b ⦃ Stops ⦄ ∧
    shaped.ShapedSigner.recover s d b ⦃ Stops ⦄ ∧ ∀ gid j v c, repair.repair_key s d b j ⦃ Stops ⦄ ∧
      repair.Signer.take_parcels s d b gid j v ⦃ Stops ⦄ ∧ repair.Signer.recover_repaired s d b j c ⦃ Stops ⦄

/-- Acknowledge signs the name of its key by this function, which the game lets the adversary call on any name. -/
def Acknowledges : Prop := ∀ s (gid : Slice U8) fresh (c : Slice U8), gid.length = 64 → bytes c.val = ascii "ack" →
  describe.identity_sign s c gid fresh ⦃ r => Matches r (run O () (Model.identitySign (key s) "ack" (fixed 64 gid.val) (key fresh)))
    .nobody fun m y => bytes m.val = B.bytes (n := 4627) y ⦄

/-- The calls above and the public calls of describe.rs, for each row, each instance of the outside calls and each description that the game accepts. -/
def Refines : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (O : Oracles φ κ), Computes φ O →
  (∀ s, describe.identity_key s ⦃ r => let xi := hk O (.identity (key s))
    if φ.made xi then Gives r fun k => bytes k.val = (φ.pub xi).bytes else Refuses r .nobody ⦄) ∧
  Acknowledges O ∧ Refused ∧ Verifies O ∧ ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    describe.description_id d ⦃ a => dig a = pid O p ⦄ ∧
    (∀ (t : U8) (label : Slice U8) (keys : Slice (alloc.vec.Vec U8)), t.val = ρ.t → bytes label.val = p.name →
      Each keys.val (parties _) (fun j => B.bytes (n := 2592) (p.keys j)) →
      describe.describe_with .Stamped87 ⟨false, false, 0#u16⟩ t label keys ⦃ x => x.val = d.val ⦄ ∧
        describe.describe .Stamped87 false t label keys ⦃ x => x.val = d.val ⦄) ∧
    ∃ R : Links φ κ, Keys O p d R ∧ Relays O p d R ∧ (∀ x g a, R.signer x g a → Signs O R x g a) ∧ ∀ y g, R.group y g → Coordinates O R y g
end Rime.Mldsa87.StampedTie
