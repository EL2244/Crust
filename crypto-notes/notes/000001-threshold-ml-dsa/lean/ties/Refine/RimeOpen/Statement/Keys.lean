import Rime.OpenForm.Model.Round
import Refine.RimeOpen.Statement.World
import Refine.Rime.Statement.Calls
/-! # Key generation, relay and recovery of the open form

The claims follow those of Refine/Rime/Statement/Calls.lean, at the open setting, where a party keeps no pair keys and
lists its session key. Key generation is roundZ with no check on zero outputs. Joins says how it stands to the model's
Run.step, which has four such checks. The model always has a session key. Where ML-DSA-87's key generation does not end
on its seed, round 3 and Recover refuse. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
open Rime.Tie (Res Refuses Gives Matches Each entry why key seed dig first Room)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}

/-- The call refuses as refused if the test P on public bytes holds, and else as malformed. -/
def By (P : Prop) (r : Res α) : Prop := Refuses r (if P then .refused else .malformed)

/-! ## Key generation -/
def parcelBytes (x : Parcel (G φ κ)) : Bytes := B.bytes (n := 1568) x.1 ++ flat x.2
def signedBytes (e : SecondEntry (G φ κ) × B 4627) : Bytes := entryBytes (wire φ κ) (.two e.1) ++ e.2.bytes
def certBytes (s : Box × B 4627) : Bytes := boxBytes s.1 ++ s.2.bytes
/-- What a run sends. -/
def messageBytes : Message (G φ κ) → Bytes
  | .one e => entryBytes (wire φ κ) (.one e)
  | .two e => signedBytes e
  | .three e l _ => entryBytes (wire φ κ) (.three e) ++ l.flatMap parcelBytes
  | .four op => entryBytes (wire φ κ) (.four op)
  | .certification _ _ s => certBytes s
  | .failed .. => []
/-- What party i receives: all entries, and in round 3 the private messages of the parties below it. -/
def replyBytes (i : Party (G φ κ)) : Reply (G φ κ) → Bytes
  | .one e => (parties _).flatMap fun j => entryBytes (wire φ κ) (.one (e j))
  | .two e => (parties _).flatMap fun j => signedBytes (e j)
  | .three e x => ((parties _).flatMap fun j => entryBytes (wire φ κ) (.three (e j))) ++ (below i).flatMap fun j => parcelBytes (x j)
  | .four e => (parties _).flatMap fun j => entryBytes (wire φ κ) (.four (e j))
/-- The lengths of the lists in an entry of party j. -/
def Shaped (j : Party (G φ κ)) : Entry (G φ κ) → Prop
  | .one e => e.deals.length = (above j).length
  | .two _ => True
  | .three e => e.tags.length = (above j).length ∧ Listed j e.pairIds e.sessionKey ∧
      e.images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length
  | .four op => op.isSome ↔ dealtBy j ≠ []
/-- The reply is of round k and has the row's lengths. -/
def Fits (i : Party (G φ κ)) (k : ℕ) : Reply (G φ κ) → Prop
  | .one e => k = 1 ∧ ∀ j, Shaped j (.one (e j))
  | .two _ => k = 2
  | .three e x => k = 3 ∧ (∀ j, Shaped j (.three (e j))) ∧ ∀ j ∈ below i, (x j).2.length = (sent j i).length
  | .four e => k = 4 ∧ ∀ j, Shaped j (.four (e j))
def roundOf : Run (G φ κ) → ℕ | .one .. => 1 | .two .. => 2 | .three .. => 3 | .four .. => 4
def IsReply (i : Party (G φ κ)) (a : Run (G φ κ)) (b : Bytes) (y : Reply (G φ κ)) : Prop := Fits i (roundOf a) y ∧ replyBytes i y = b

/-! ## Recovery data -/
/-- The description after its length, with which recovery data begin. -/
def headBytes (p : Description (G φ κ)) : Bytes := Rust.le 4 (paramsBytes (wire φ κ) p).length ++ paramsBytes (wire φ κ) p
def recordBytes (p : Description (G φ κ)) (r : RecoveryData (G φ κ)) : Bytes :=
  headBytes p ++ r.view.bytes ++ publicBytes (wire φ κ) r.publicValues ++ (parties _).flatMap fun j => certBytes (r.certifications j)
def IsRecord (p : Description (G φ κ)) (b : Bytes) (r : RecoveryData (G φ κ)) : Prop :=
  (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j) ∧
  recordBytes p r = b


/-! ## Reasons -/
/-- The first party of the list that fails, by its number. -/
def naming (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun j => .party (number j)
/-- A failure that names nobody, since the values are unsigned or the check reads secrets that no other party can test. -/
def unnamed (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun _ => .nobody
variable (O : Oracles φ κ) (p : Description (G φ κ))
def pid : Dig := hk O (.description p)

/-! ## The checks on entries that need no secret -/
def firstBlame (e : Party (G φ κ) → FirstEntry) : Option Why := unnamed (parties _) fun j =>
  ∃ k ∈ above j, sent j k = [] ∧ (e j).deal j k ≠ some (hk O (.dealDigest (pid O p) j k []))
def secondBlame (vw₁ : Dig) (e₁ : Party (G φ κ) → FirstEntry) (e : Party (G φ κ) → SecondEntry (G φ κ) × B 4627) : Option Why :=
  unnamed (parties _) (fun j => ¬ φ.verify (p.keys j) (context "round")
      (hk O (.round vw₁ 2 (number j) (hk O (.entry (.two (e j).1))))).bytes (e j).2) <|>
    naming (parties _) (fun j => ¬ φ.valid (e j).1.ek) <|>
    naming (parties _) fun j => hk O (.coin (pid O p) j (e j).1.coin) ≠ (e₁ j).coin
variable (vw₂ : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) (e : Party (G φ κ) → Option Seed)
/-- The image of a piece, as its dealer's opening shows it, if its values lie below q. -/
def imageOf (C : PieceSet (G φ κ)) : Option (Vec 6 Fq) := do
  let j ← dealer C; let k := (dealtBy j).idxOf C
  Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (List.ofFn (hk O (.image vw₂ j (← e j))).2)[k]?))
def fourthBlame : Option Why :=
  unnamed (parties _) (fun j => ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (hk O (.image vw₂ j op)).1) <|>
    unnamed (parties _) fun j => ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none
/-- The public values of a key. -/
def published (rho : Key) (sid : Dig) : Public (G φ κ) :=
  ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (imageOf O vw₂ e₃ e C).getD 0⟩

/-! ## Load and the rounds of a party -/
/-- Load of the open form: the box holds the root and the seeds of the held pieces. The session key's identity and the
own identifier are tested first, then the draws and the images of the held pieces, and all name nobody; then comes the
key check at the party's place in each signer set. -/
def loadBlame (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key) : Why :=
  let seed (C : PieceSet (G φ κ)) := secret.getD (1 + (held i).idxOf C) 0
  let E (C : PieceSet (G φ κ)) := run O () (piece (T := T φ κ) (seed C) P.sid C)
  let r := hk O (.rootKey (secret.getD 0 0))
  if ¬ (φ.made r.2 ∧ (P.ids i).2.2 = some (φ.pub r.2)) ∨ run O () (keyId (T := T φ κ) r.1 P.sid i i) ≠ some (P.ids i).1 then .nobody else
  (unnamed (parties _) (fun j => ∃ C ∈ held i, dealer C = some j ∧ E C = none) <|>
    unnamed (parties _) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ E C, Common.image (O.matrix P.rho) x.2 ≠ P.img C).getD
    (if ∀ S : SignerSet (G φ κ), i ∈ S.1 → (G φ κ).check i S.1
      (shareOf (fun C => if C ∈ held i then ((E C).map (·.2)).getD 0 else 0) i S) then .nobody else .keyCheck)
/-- Why party i refuses a reply that decodes. -/
def roundBlame (i : Party (G φ κ)) : Run (G φ κ) → Reply (G φ κ) → Why
  | .one _ _ mine, .one e => if e i ≠ mine then .coordinator else (firstBlame O p e).getD .nobody
  | .two _ _ vw₁ e₁ mine, .two e => if e i ≠ mine then .coordinator else (secondBlame O p vw₁ e₁ e).getD .nobody
  | .three run _ vw₁ vw₂ e₁ _ _ _ mine, .three e x => if e i ≠ mine then .coordinator else
    let ps (j : Party (G φ κ)) : Dig := hk O
      (.pair (φ.dec (hk O (.draw run vw₁ .kem)) (x j).1) vw₂ (number j) (number i) (x j).1)
    (unnamed (below i) (fun j => (e j).tags[(above j).idxOf i]? ≠ some (hk O (.tag (ps j) (x j).2))) <|>
      unnamed (below i) fun j => (e₁ j).deal j i ≠
        some (hk O (.dealDigest (pid O p) j i (hide (x j).2 (hk O (.pad (ps j))))))).getD .nobody
  | .four _ rs vw₂ _ rho sid e₃ ps got mine, .four e => if e i ≠ mine then .coordinator else
    (fourthBlame O vw₂ e₃ e).getD <| loadBlame O (published O vw₂ e₃ e rho sid) i <|
      hk O (.dealDraw rs .root) ::
        (held i).map fun C => (dealer C).elim 0 fun j =>
          if j = i then hk O (.dealDraw rs (.seed C)) else (got j).getD ((sent j i).idxOf C) 0
  | _, _ => .coordinator
/-- Why Recover refuses recovery data that decode. -/
def recoverBlame (seed : Key) (i : Party (G φ κ)) (r : RecoveryData (G φ κ)) : Why :=
  ((run O () (check (T := T φ κ) p r)).bind fun g => run O () (unbox (T := T φ κ) seed g.gid (number i) (r.certifications i).1)).elim .nobody
    fun secret => loadBlame O r.publicValues i (keys secret)

/-! ## The coordinator of key generation -/
/-- What the coordinator keeps before round 1, 2, 3 or 4, or before the certifications. -/
inductive Board (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n)
  | one | two (vw₁ : Dig) (e₁ : Party (G φ κ) → FirstEntry) | three (vw₂ : Dig) (rho : Key) (sid : Dig)
  | four (vw₂ vw₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) | five (vw₄ : Dig) (pub : Public (G φ κ))
/-- The messages of all parties in one round. x j l is the private message from j to l. -/
inductive Heard (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n)
  | one (e : Party (G φ κ) → FirstEntry) | two (e : Party (G φ κ) → SecondEntry (G φ κ) × B 4627)
  | three (e : Party (G φ κ) → ThirdEntry (G φ κ)) (x : Party (G φ κ) → Party (G φ κ) → Parcel (G φ κ))
  | four (e : Party (G φ κ) → Option Seed)
def Heard.message : Heard φ κ → Party (G φ κ) → Message (G φ κ)
  | one e, j => .one (e j) | two e, j => .two (e j) | three e x, j => .three (e j) ((above j).map (x j)) [] | four e, j => .four (e j)
def Heard.reply : Heard φ κ → Party (G φ κ) → Reply (G φ κ)
  | one e, _ => .one e | two e, _ => .two e | three e x, i => .three e (x · i) | four e, _ => .four e
/-- The bytes b are a message of party j in the board's round. -/
def Board.Takes : Board φ κ → Party (G φ κ) → Heard φ κ → Bytes → Prop
  | one, j, y@(.one e), b => Shaped j (.one (e j)) ∧ messageBytes (y.message j) = b
  | two .., j, y@(.two _), b => messageBytes (y.message j) = b
  | three .., j, y@(.three e x), b => Shaped j (.three (e j)) ∧ (∀ l ∈ above j, (x j l).2.length = (sent j l).length) ∧
      messageBytes (y.message j) = b
  | four .., j, y@(.four e), b => Shaped j (.four (e j)) ∧ messageBytes (y.message j) = b
  | _, _, _, _ => False
variable (O : Oracles φ κ)
def viewOf (V : Dig) (k : ℕ) (es : Party (G φ κ) → Entry (G φ κ)) : Dig := hk O (.view V k ((parties _).map fun j => hk O (.entry (es j))) [])
/-- The checks of a round on messages that decode, and the next board. -/
def Board.close (p : Description (G φ κ)) : Board φ κ → Heard φ κ → Except Why (Board φ κ)
  | one, .one e => (firstBlame O p e).elim (.ok (two (viewOf O (pid O p) 1 fun j => .one (e j)) e)) .error
  | two vw₁ e₁, .two e => let x := hk O (.rho vw₁ fun j => (e j).1.coin)
    (secondBlame O p vw₁ e₁ e).elim (.ok (three (viewOf O vw₁ 2 fun j => .two (e j).1) x.1 x.2)) .error
  | three vw₂ rho sid, .three e _ => .ok (four vw₂ (viewOf O vw₂ 3 fun j => .three (e j)) rho sid e)
  | four vw₂ vw₃ rho sid e₃, .four e =>
    (fourthBlame O vw₂ e₃ e).elim (.ok (five (viewOf O vw₃ 4 fun j => .four (e j)) (published O vw₂ e₃ e rho sid))) .error
  | _, _ => .error .refused
/-- The bytes b are a certification of party j for the key with this view and these public values. -/
def Certifies (p : Description (G φ κ)) (vw : Dig) (pub : Public (G φ κ)) (j : Party (G φ κ)) (s : Box × B 4627) (b : Bytes) : Prop :=
  s.1.1.length = 32 * secretLength j ∧ certBytes s = b ∧ φ.verify (p.keys j) (context "certify")
    (hk O (.certify (hk O (.group (pid O p) vw (hk O (.publicValues pub)))) (number j) s.1)).bytes s.2


/-- Relations between the states of the code and those of the model. -/
structure KeyLinks (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) where
  run : Party (G φ κ) → Key → keygen.KeyGen → Run (G φ κ) → Prop
  group : group.Group → Group (G φ κ) → Prop
  signer : session.Signer → Group (G φ κ) → Held (G φ κ) → Prop
  seeded : session.Signer → Key → Prop
  relay : keygen.Relay → Board φ κ → Prop
variable [X : rime.Ext] (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8) (R : KeyLinks φ κ)
/-! ## A party in key generation and recovery, on the description p with the bytes d -/
/-- A call on recovery data b refuses data of another description, then data that do not decode. -/
def OnRecord (b : Bytes) (r : Res α) (next : RecoveryData (G φ κ) → Prop) : Prop :=
  (¬ headBytes p <+: b → Refuses r .refused) ∧ (headBytes p <+: b → (∀ y, ¬ IsRecord p b y) → Refuses r .malformed) ∧
    ∀ y, IsRecord p b y → next y
/-- The bytes s are party j's acknowledgement of the key. -/
def Acks (g : Group (G φ κ)) (j : Party (G φ κ)) (s : Bytes) : Prop :=
  s.length = 4627 ∧ φ.verify (p.keys j) (context "ack") g.gid.bytes (fix 4627 s)
def confirmedBytes (data : Bytes) (acks : List Bytes) : Bytes := ascii "rime/record" ++ Rust.le 4 data.length ++ data ++ acks.flatten
/-- ML-DSA-87's key generation ends on the session key of a run that has dealt, which round 3 lists. Where it does not, the
code refuses, while the model lists a key. -/
def SessionMade : Run (G φ κ) → Prop
  | .two _ rs .. => φ.made (hk O (.rootKey (hk O (.dealDraw rs .root)))).2
  | _ => True
structure Keys : Prop where
  start : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
    Matches r (run O (key fresh) (start (T := T φ κ) p (key s) i)) .nobody fun x y => bytes x.2.val = messageBytes y.1 ∧ R.run i (key s) x.1 y.2 ⦄
  unlisted : ∀ s fresh, (∀ i, ¬ Lists O p i (key s)) → keygen.KeyGen.start s d fresh ⦃ r => Refuses r .nobody ⦄
  reply : ∀ i s a a' b, R.run i s a a' → SessionMade O a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (roundZ (T := T φ κ) p s i false a' y)) (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.run i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄
  unmade : ∀ i s a a' b, R.run i s a a' → ¬ SessionMade O a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y → Refuses r (roundBlame O p i a' y) ⦄
  check : ∀ b, group.group d b ⦃ r => OnRecord p (bytes b.val) r fun y => Matches r (run O () (Rime.check (T := T φ κ) p y)) .nobody R.group ⦄
  shows : ∀ x g, R.group x g → group.Group.public_key x ⦃ k => bytes k.val = g.pk.encode ⦄ ∧
    group.Group.impl.gid x ⦃ a => dig a = g.gid ⦄ ∧ group.Group.description_id x ⦃ a => dig a = pid O p ⦄
  recover : ∀ s b, session.Signer.recover s d b ⦃ r => OnRecord p (bytes b.val) r fun y =>
    ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) →
      Matches r ((run O () (Rime.recover (T := T φ κ) p (key s) i y)).filter (fun z => φ.made z.2.ks)) (recoverBlame O p (key s) i y) fun x z => R.signer x z.1 z.2 ∧ R.seeded x (key s) ⦄
  acknowledge : ∀ x g a s fresh, R.signer x g a → R.seeded x s → confirm.Signer.acknowledge x fresh ⦃ r =>
    Matches r (run O () (signAs (T := T φ κ) s "ack" g.gid (key fresh))) .nobody fun m y => bytes m.val = B.bytes (n := 4627) y ⦄
  joins : ∀ b (v : Slice (alloc.vec.Vec U8)), confirm.confirm d b v ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Rime.check (T := T φ κ) p y)).elim (Refuses r .nobody) fun g => if v.length ≠ ℓ.n then Refuses r .refused else
      (unnamed (parties (G φ κ)) (fun j => (entry v.val (parties _) j).length ≠ 4627) <|>
        unnamed (parties _) fun j => ¬ Acks p g j (entry v.val (parties _) j)).elim
        (Gives r fun out => bytes out.val = confirmedBytes (bytes b.val) (owned v.val)) (Refuses r) ⦄
  confirmed : ∀ b, confirm.check_confirmed d b ⦃ r =>
    ((∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]) → Refuses r .malformed) ∧
    ∀ data rest, data.length < 2 ^ 32 → bytes b.val = confirmedBytes data [rest] → OnRecord p data r fun y =>
      (run O () (Rime.check (T := T φ κ) p y)).elim (Refuses r .nobody) fun g => if rest.length ≠ 4627 * ℓ.n then Refuses r .malformed else
        (unnamed (parties _) fun j => ¬ Acks p g j ((rest.drop (4627 * j.val)).take 4627)).elim (Gives r (R.group · g)) (Refuses r) ⦄
  /-- These keys have no repair: each call of a new device refuses as the check of its data does, and else as refused. -/
  repairs : ∀ s b gid j, confirm.check_confirmed d b ⦃ r => repair.repair_key s d b j ⦃ After r ⦄ ⦄ ∧ group.group d b ⦃ r =>
    (∀ v, repair.Signer.take_parcels s d b gid j v ⦃ After r ⦄) ∧ ∀ c, repair.Signer.recover_repaired s d b j c ⦃ After r ⦄ ⦄
  /-- The clear form, shaped nonces and batches take no such key. -/
  others : (∀ s b, group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧ session.Signer.recover s d b ⦃ r =>
      clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄) ∧
    ∀ x g s v salts, R.group x g → batch.Batch.begin x s v salts ⦃ r => Refuses r .refused ⦄
  stuck : Stuck
  sizes : ∀ x g, R.group x g → group.Group.impl.row x ⦃ r => r.t.val = ℓ.t ∧ r.n.val = ℓ.n ∧ r.attempts.val = ℓ.K ∧
    params.Row.form r ⦃ f => f = .Open ⦄ ∧ params.Row.impl.attempts r ⦃ k => k.val = ℓ.K ⦄ ⦄
  holds : ∀ x g a, R.signer x g a → session.Signer.group x ⦃ y => R.group y g ⦄ ∧ session.Signer.party x ⦃ j => j.val = number a.i ⦄

structure Relays : Prop where
  new : keygen.Relay.new d ⦃ r => Gives r (R.relay · .one) ⦄
  round : ∀ x (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.round x v ⦃ r x' =>
    if v.length ≠ ℓ.n ∨ t matches .five .. then Refuses r .refused ∧ R.relay x' t else
      (∀ w ∈ unnamed (parties _) fun j => ∀ y, ¬ t.Takes j y (entry v.val (parties _) j), Refuses r w ∧ R.relay x' t) ∧
      ∀ y, (∀ j, t.Takes j y (entry v.val (parties _) j)) → match t.close O p y with
        | .error w => Refuses r w ∧ R.relay x' t
        | .ok t' => Gives r (fun out => Each out.val (parties _) fun i => replyBytes i (y.reply i)) ∧ R.relay x' t' ⦄
  finish : ∀ x (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.finish x v ⦃ r => match t with
    | .five vw pub => if v.length ≠ ℓ.n then Refuses r .refused else
      (∀ w ∈ unnamed (parties _) fun j => ∀ s, ¬ Certifies O p vw pub j s (entry v.val (parties _) j), Refuses r w) ∧
      ∀ s, (∀ j, Certifies O p vw pub j (s j) (entry v.val (parties _) j)) →
        Gives r fun out => bytes out.val = recordBytes p ⟨vw, pub, s⟩
    | _ => Refuses r .refused ⦄

/-- The bytes are a description of the open form at some line. -/
def Describes (b : Bytes) : Prop := ∃ ℓ ∈ lines, ∃ (label : Bytes) (keys : Fin ℓ.n → B 2592), label.length < 256 ∧
  Function.Injective keys ∧ b = [1, 9, .ofNat 256 ℓ.t, .ofNat 256 ℓ.n, .ofNat 256 label.length] ++ label ++ (List.ofFn keys).flatMap B.bytes
/-- Bytes that name suite 9, with or without an option, and are no such description are refused (V1), for a reason that
no seed changes. -/
def Refused : Prop := ∀ d : Slice U8, d.length < 2 ^ 31 → (∀ x ∈ (bytes d.val)[1]?, x.val % 32 = 9) → ¬ Describes (bytes d.val) →
  keygen.Relay.new d ⦃ By False ⦄ ∧ (∀ s fresh, keygen.KeyGen.start s d fresh ⦃ By False ⦄) ∧ ∀ b,
    group.group d b ⦃ r => By (¬ Rust.le 4 d.length ++ bytes d.val <+: bytes b.val) r ∧ (∀ v, confirm.confirm d b v ⦃ After r ⦄) ∧
      ∀ s gid j v c, session.Signer.recover s d b ⦃ After r ⦄ ∧ repair.Signer.take_parcels s d b gid j v ⦃ After r ⦄ ∧
        repair.Signer.recover_repaired s d b j c ⦃ After r ⦄ ⦄ ∧
    confirm.check_confirmed d b ⦃ r => Stops r ∧ ∀ s j, repair.repair_key s d b j ⦃ After r ⦄ ⦄

/-! ## The model's rounds -/
/-- The signature that a run sent in round 2 verifies under the party's listed key. -/
def Signed (i : Party (G φ κ)) : Run (G φ κ) → Prop
  | .two _ _ vw₁ _ mine => φ.verify (p.keys i) (context "round") (hk O (.round vw₁ 2 (number i) (hk O (.entry (.two mine.1))))).bytes mine.2
  | _ => True
/-- A zero output of the hash shows in what the round gave: seeds that go in the clear, a zero opening or pad of an image,
or a box that its pad leaves as it is. -/
def Zero (s : Key) (i : Party (G φ κ)) : Run (G φ κ) → Message (G φ κ) × Option (Run (G φ κ)) → Prop
  | .two _ rs .., (.three _ out _, some (.three _ _ _ vw₂ ..)) =>
    (∃ x ∈ (above i).zip out, x.2.2 ≠ [] ∧ run O () (dealSeeds (T := T φ κ) rs i x.1) = some x.2.2) ∨
      (dealtBy i ≠ [] ∧ let op := hk O (.dealDraw rs (.opening vw₂)); op = 0 ∨ ∃ k, (hk O (.image vw₂ i op)).2 k = 0)
  | .four .., (.certification _ _ x, _) => xorBytes x.1.1 (hk O (.box s x.1.2)).bytes = x.1.1
  | _, _ => False
/-- If returned signatures verify, roundZ with the checks on zero outputs is the model's Run.step, on each run that a listed
party reaches. Without these checks it gives all that it gives with them, and more only at a zero output. The signature
of Acknowledge is the model's. -/
def Joins : Prop := (∀ k c m rnd s, φ.sign k c m rnd = some s → φ.verify (φ.pub k) c m s) → ∀ s i a y,
  (Signed O p i a → run O () (roundZ (T := T φ κ) p s i true a y) = run O () (Run.step (T := T φ κ) p s i a y)) ∧
  (∀ z ∈ run O () (roundZ (T := T φ κ) p s i true a y), run O () (roundZ (T := T φ κ) p s i false a y) = some z) ∧
  (Lists O p i s → ∀ z ∈ run O () (roundZ (T := T φ κ) p s i false a y), ∀ a' ∈ z.2, Signed O p i a') ∧
  (∀ z ∈ run O () (roundZ (T := T φ κ) p s i false a y), run O () (roundZ (T := T φ κ) p s i true a y) = some z ∨ Zero O s i a z) ∧
  ∀ c m rnd, run O () (signAs (T := T φ κ) s c m rnd) = run O () (identitySign (T := T φ κ) s c m rnd)
end Rime.Tie.OpenTie
