import Refine.RimeSeeded.Statement.World
import Refine.Rime.Statement.Calls
/-! # Key generation, relay, recovery and repair with keys from seeds

The claims follow those of Refine/Rime/Statement/Calls.lean. A party lists an identifier for each seed that it deals, and
its box holds the seeds of its pieces alone. The model has no relay and no reasons, which the tie defines. -/
noncomputable section
namespace Rime.Tie.Seeded
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Repair (Plain.step Plain.sign Plain.give Plain.rebox)
open Rime.Tie (Res Refuses Gives Matches After Stops Stuck Each entry why key seed dig first Room)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {α : Type}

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
  | .three e l _ => entryBytes (wire φ κ) (.third e) ++ l.flatMap parcelBytes
  | .four op => entryBytes (wire φ κ) (.four op)
  | .certification _ _ s => certBytes s
  | .failed .. => []
/-- What party i receives: all entries, and in round 3 the private messages of the parties below it. -/
def replyBytes (i : Party (G φ κ)) : Reply (G φ κ) → Bytes
  | .one e => (parties _).flatMap fun j => entryBytes (wire φ κ) (.one (e j))
  | .two e => (parties _).flatMap fun j => signedBytes (e j)
  | .three e x => ((parties _).flatMap fun j => entryBytes (wire φ κ) (.third (e j))) ++ (below i).flatMap fun j => parcelBytes (x j)
  | .four e => (parties _).flatMap fun j => entryBytes (wire φ κ) (.four (e j))
/-- The lengths of the lists in an entry of party j. -/
def Shaped (j : Party (G φ κ)) : Entry (G φ κ) → Prop
  | .one e => e.deals.length = (above j).length
  | .two _ => True
  | .third e => e.tags.length = (above j).length ∧ Listed j e.pairIds ∧
      e.images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length
  | .four op => op.isSome ↔ dealtBy j ≠ []
/-- The reply is of round k and has the row's lengths. -/
def Fits (i : Party (G φ κ)) (k : ℕ) : Reply (G φ κ) → Prop
  | .one e => k = 1 ∧ ∀ j, Shaped j (.one (e j))
  | .two _ => k = 2
  | .three e x => k = 3 ∧ (∀ j, Shaped j (.third (e j))) ∧ ∀ j ∈ below i, (x j).2.length = (sent j i).length
  | .four e => k = 4 ∧ ∀ j, Shaped j (.four (e j))
def roundOf : Run (G φ κ) → ℕ | .one .. => 1 | .two .. => 2 | .three .. => 3 | .four .. => 4
def IsReply (i : Party (G φ κ)) (a : Run (G φ κ)) (b : Bytes) (y : Reply (G φ κ)) : Prop := Fits i (roundOf a) y ∧ replyBytes i y = b

/-! ## Recovery data -/
/-- The description after its length, with which recovery data begin. -/
def headBytes (p : Description (G φ κ)) : Bytes := Rust.le 4 (paramsBytes (wire φ κ) p).length ++ paramsBytes (wire φ κ) p
def recordBytes (p : Description (G φ κ)) (r : RecoveryData (G φ κ)) : Bytes :=
  headBytes p ++ r.view.bytes ++ publicBytes r.publicValues ++ (parties _).flatMap fun j => certBytes (r.certifications j)
def IsRecord (p : Description (G φ κ)) (b : Bytes) (r : RecoveryData (G φ κ)) : Prop :=
  (∀ j, Listed j (r.publicValues.ids j) ∧ (r.certifications j).1.1.length = 32 * secretLength j) ∧
  recordBytes p r = b


/-! ## Reasons -/
/-- The first party of the list that fails, by its number. -/
def naming (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun j => .party (number j)
/-- A failure that names nobody, since the values are unsigned or the check reads secrets that no other party can test. -/
def unnamed (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun _ => .nobody
variable (O : Oracles (ρ := ρ.toRow) φ κ) (p : Description (G φ κ))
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
  ⟨rho, sid, fun j => (e₃ j).pairIds, fun C => (imageOf O vw₂ e₃ e C).getD 0⟩

/-! ## Load and the rounds of a party -/
/-- Load tests the identifiers of the seeds, the draws and the images of the held pieces and the draws of the estimates,
which all name nobody, and then the key check. -/
def loadBlame (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key) : Why :=
  let seed (C : PieceSet (G φ κ)) : Key := if i ∈ C.1 then 0 else secret.getD ((held i).idxOf C) 0
  let E (C : PieceSet (G φ κ)) := run O () (piece (seed C) P.sid C)
  let noise (j : Party (G φ κ)) := φ.F.estimating.use (hk O (.partyKey P.sid {i, j} ((common i j).map seed))) (.dither (hs O (.estimate P.sid)))
  let E' (C : PieceSet (G φ κ)) : Pair := if C ∈ held i then ((E C).map (·.2)).getD 0 else 0
  (unnamed (parties _) (fun j => ∃ C ∈ held i, dealer C = some j ∧ P.id C ≠ some (hk O (.pieceKey (seed C) P.sid C)).2) <|>
    unnamed (parties _) (fun j => ∃ C ∈ held i, dealer C = some j ∧ E C = none) <|>
    unnamed (parties _) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ E C, Common.image (O.matrix P.rho) x.2 ≠ P.img C).getD
    (if (∀ j, (Estimates.Masked.estimate i E' noise j).isSome) ∧ ¬ Estimates.Masked.ready i E' noise then .keyCheck else .nobody)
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
  | .four _ rs vw₂ _ rho sid e₃ _ got mine, .four e => if e i ≠ mine then .coordinator else
    (fourthBlame O vw₂ e₃ e).getD <| loadBlame O (published O vw₂ e₃ e rho sid) i <|
      (held i).map fun C => (dealer C).elim 0 fun j =>
          if j = i then hk O (.dealDraw rs (.seed C)) else (got j).getD ((sent j i).idxOf C) 0
  | _, _ => .coordinator
/-- Why Recover refuses recovery data that decode. -/
def recoverBlame (seed : Key) (i : Party (G φ κ)) (r : RecoveryData (G φ κ)) : Why :=
  ((run O () (check p r)).bind fun g => run O () (unbox seed g.gid (number i) (r.certifications i).1)).elim .nobody
    fun secret => loadBlame O r.publicValues i (keys secret)

/-! ## The coordinator of key generation -/
/-- What the coordinator keeps before round 1, 2, 3 or 4, or before the certifications. -/
inductive Board (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n)
  | one | two (vw₁ : Dig) (e₁ : Party (G φ κ) → FirstEntry) | three (vw₂ : Dig) (rho : Key) (sid : Dig)
  | four (vw₂ vw₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) | five (vw₄ : Dig) (pub : Public (G φ κ))
/-- The messages of all parties in one round. x j l is the private message from j to l. -/
inductive Heard (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n)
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
  | three .., j, y@(.three e x), b => Shaped j (.third (e j)) ∧ (∀ l ∈ above j, (x j l).2.length = (sent j l).length) ∧
      messageBytes (y.message j) = b
  | four .., j, y@(.four e), b => Shaped j (.four (e j)) ∧ messageBytes (y.message j) = b
  | _, _, _, _ => False
variable (O : Oracles (ρ := ρ.toRow) φ κ)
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
structure KeyLinks (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) where
  run : Party (G φ κ) → Key → keygen.KeyGen → Run (G φ κ) → Prop
  group : group.Group → Group (G φ κ) → Prop
  signer : session.Signer → Group (G φ κ) → Held (G φ κ) → Prop
  seeded : session.Signer → Key → Prop
  relay : keygen.Relay → Board φ κ → Prop
variable [X : rime.Ext] (O : Oracles (ρ := ρ.toRow) φ κ) (p : Description (G φ κ)) (d : Slice U8) (R : KeyLinks φ κ)
/-! ## A party in key generation and recovery, on the description p with the bytes d -/
/-- A call on recovery data b refuses data of another description, then data that do not decode. -/
def OnRecord (b : Bytes) (r : Res α) (next : RecoveryData (G φ κ) → Prop) : Prop :=
  (¬ headBytes p <+: b → Refuses r .refused) ∧ (headBytes p <+: b → (∀ y, ¬ IsRecord p b y) → Refuses r .malformed) ∧
    ∀ y, IsRecord p b y → next y
/-- The bytes s are party j's acknowledgement of the key. -/
def Acks (g : Group (G φ κ)) (j : Party (G φ κ)) (s : Bytes) : Prop :=
  s.length = 4627 ∧ φ.verify (p.keys j) (context "ack") g.gid.bytes (fix 4627 s)
def confirmedBytes (data : Bytes) (acks : List Bytes) : Bytes := ascii "rime/record" ++ Rust.le 4 data.length ++ data ++ acks.flatten
/-- The parcel in the bytes b for the new device of party q: the number of another party, a ciphertext, and one hidden seed
for each piece that both hold. Other bytes are passed over. -/
def parcelOf (q : Party (G φ κ)) (b : Bytes) : Option (Party (G φ κ) × Parcel (G φ κ)) :=
  ((parties (G φ κ)).find? fun j => decide (j ≠ q ∧ b.take 2 = le16 (number j) ∧ b.length = 1570 + 32 * (common j q).length)).map
    fun j => (j, fix 1568 (b.drop 2), keys (b.drop 1570))
/-- The seeds that pass their identifiers, if each piece of party q has one. -/
def restored (s : Key) (g : Group (G φ κ)) (P : Public (G φ κ)) (q : Party (G φ κ)) (l : List Bytes) : Option (List Key) :=
  (run O () (do let x ← offered g.gid q (← repairKem s g.gid q).2 (l.filterMap (parcelOf q))
                pure (passed x (← tested P x)))).bind (found q)
/-- The box in the bytes c. -/
def boxOf (c : Bytes) : Box := (c.take (c.length - 64), fix 64 (c.drop (c.length - 64)))
/-- The signature that a run sent in round 2 verifies under the party's listed key. -/
def Signed (i : Party (G φ κ)) : Run (G φ κ) → Prop
  | .two _ _ vw₁ _ mine => φ.verify (p.keys i) (context "round") (hk O (.round vw₁ 2 (number i) (hk O (.entry (.two mine.1))))).bytes mine.2
  | _ => True
/-- The seed, the key's name, the number and the held seeds of a signer give the mac that it keeps, and its list of held pieces,
which picks the seeds of a parcel, is the one that the code forms from T, N and the number. -/
def Intact (x : session.Signer) : Prop :=
  dig x.mac = hk O (.mac (key x.seed) (dig x.g.gid) x.share.i.val (bytes x.share.seeds.val)) ∧
    sets.held x.g.row.t x.g.row.n x.share.i = ok x.share.held
structure Keys : Prop where
  start : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
    Matches r (run O (key fresh) (start p (key s) i)) .nobody fun x y => bytes x.2.val = messageBytes y.1 ∧ R.run i (key s) x.1 y.2 ⦄
  unlisted : ∀ s fresh, (∀ i, ¬ Lists O p i (key s)) → keygen.KeyGen.start s d fresh ⦃ r => Refuses r .nobody ⦄
  /-- In round 2 the code also verifies the party's own signature, which the model does not. It verifies if each returned
  signature does. -/
  reply : ∀ i s a a' b, R.run i s a a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r ((run O () (Plain.step p s i a' y)).filter fun _ => Signed O p i a') (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.run i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄
  signed : Sound φ → ∀ i s a a', R.run i s a a' → Signed O p i a'
  check : ∀ b, group.group d b ⦃ r => OnRecord p (bytes b.val) r fun y => Matches r (run O () (Seeded.check p y)) .nobody R.group ⦄
  shows : ∀ x g, R.group x g → group.Group.public_key x ⦃ k => bytes k.val = g.pk.encode ⦄ ∧
    group.Group.impl.gid x ⦃ a => dig a = g.gid ⦄ ∧ group.Group.description_id x ⦃ a => dig a = pid O p ⦄
  recover : ∀ s b, session.Signer.recover s d b ⦃ r => OnRecord p (bytes b.val) r fun y =>
    ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) →
      Matches r (run O () (recover p (key s) i y)) (recoverBlame O p (key s) i y) fun x z =>
        R.signer x z.1 z.2 ∧ R.seeded x (key s) ⦄
  acknowledge : ∀ x g a s fresh, R.signer x g a → R.seeded x s → confirm.Signer.acknowledge x fresh ⦃ r =>
    Matches r (run O () (Plain.sign s "ack" g.gid (key fresh))) .nobody fun m y => bytes m.val = B.bytes (n := 4627) y ⦄
  joins : ∀ b (v : Slice (alloc.vec.Vec U8)), confirm.confirm d b v ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Seeded.check p y)).elim (Refuses r .nobody) fun g => if v.length ≠ ρ.n then Refuses r .refused else
      (unnamed (parties (G φ κ)) (fun j => (entry v.val (parties _) j).length ≠ 4627) <|>
        unnamed (parties _) fun j => ¬ Acks p g j (entry v.val (parties _) j)).elim
        (Gives r fun out => bytes out.val = confirmedBytes (bytes b.val) (owned v.val)) (Refuses r) ⦄
  confirmed : ∀ b, confirm.check_confirmed d b ⦃ r =>
    ((∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]) → Refuses r .malformed) ∧
    ∀ data rest, data.length < 2 ^ 32 → bytes b.val = confirmedBytes data [rest] → OnRecord p data r fun y =>
      (run O () (Seeded.check p y)).elim (Refuses r .nobody) fun g => if rest.length ≠ 4627 * ρ.n then Refuses r .malformed else
        (unnamed (parties _) fun j => ¬ Acks p g j ((rest.drop (4627 * j.val)).take 4627)).elim (Gives r (R.group · g)) (Refuses r) ⦄
  /-- A new device of party j shows the name of the key and an ML-KEM key, on confirmed data. -/
  request : ∀ s b j, confirm.check_confirmed d b ⦃ r => repair.repair_key s d b j ⦃ r' => (∀ e, r = .Err e → r' = .Err e) ∧
    ∀ x g, r = .Ok x → R.group x g → ((∀ q : Party (G φ κ), j.val ≠ number q) → Refuses r' .refused) ∧ ∀ q : Party (G φ κ), j.val = number q →
      Matches r' (run O () (repairKem (key s) g.gid q)) .nobody fun z y =>
        dig z.1 = g.gid ∧ bytes z.2.val = B.bytes (n := 1568) y.1 ⦄ ⦄
  /-- A helper hides the seeds that it shares with another party under the key that it is shown. -/
  give : ∀ x g a s gid j (ek : Slice U8), Lengths ∨ ek.length = 1568 → R.signer x g a → R.seeded x s → repair.Signer.repair_parcel x gid j ek ⦃ r =>
    if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ g.gid ∨ ek.length ≠ 1568 ∨ j.val = number a.i then Refuses r .refused else
      ∀ q : Party (G φ κ), j.val = number q → Matches r (run O () (Plain.give s g.gid q a (fixed 1568 ek.val))) .refused
        fun m y => bytes m.val = le16 (number a.i) ++ parcelBytes y ⦄
  /-- A signer that recover or recover_repaired gives holds its seed and is intact. -/
  sealed : ∀ x s, R.seeded x s → key x.seed = s ∧ Intact O x
  /-- A parcel leaves only from an intact signer, whatever the fields of the signer hold. So a change of the list of held pieces alone
  stops it, by a refusal or a panic. No claim says that another T or N gives another list. -/
  guarded : ∀ (x : session.Signer) gid j ek m, Room x.share.seeds.val.length →
    repair.Signer.repair_parcel x gid j ek = ok (.Ok m) → Intact O x
  /-- A helper whose seed, held seeds (at the same length) or mac have changed, and which is not intact, tests the request and then names nobody. A
  change of seeds under the same kept mac leaves a signer intact only where two inputs give one mac, and no claim bounds the chance of this. The claims do
  not see a fault inside the call, against which the code forms the parcel twice. -/
  faulty : ∀ x g a s (z : alloc.vec.Vec U8) mac gid j (ek : Slice U8), Lengths ∨ ek.length = 1568 → R.signer x g a →
    z.val.length = x.share.seeds.val.length → let y := { x with seed := s, mac := mac, share := { x.share with seeds := z } }
    ¬ Intact O y → repair.Signer.repair_parcel y gid j ek ⦃ r => Refuses r (if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ g.gid ∨
      ek.length ≠ 1568 ∨ j.val = number a.i ∨ ¬ φ.valid (fixed 1568 ek.val) then .refused else .nobody) ⦄
  /-- The new device boxes the seeds that pass, and loads them. -/
  take : ∀ s b gid j (v : Slice (alloc.vec.Vec U8)), repair.Signer.take_parcels s d b gid j v ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Seeded.check p y)).elim (Refuses r .nobody) fun g =>
      if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ g.gid ∨ ρ.n < v.length then Refuses r .refused else
      ∀ q : Party (G φ κ), j.val = number q → (restored O (key s) g y.publicValues q (owned v.val)).elim (Refuses r .refused) fun x =>
        Matches r (run O () (Plain.rebox (key s) g.gid q y.publicValues x)) (loadBlame O y.publicValues q x)
          fun m z => bytes m.val = boxBytes z ⦄
  reload : ∀ s b j (c : Slice U8), repair.Signer.recover_repaired s d b j c ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Seeded.check p y)).elim (Refuses r .nobody) fun g =>
      if ∀ q : Party (G φ κ), j.val ≠ number q then Refuses r .refused else ∀ q : Party (G φ κ), j.val = number q →
      if c.length ≠ 32 * secretLength q + 64 then Refuses r .malformed else
      (run O () (reopen p (key s) q y (boxOf (bytes c.val)))).elim (Refuses r .nobody) fun x =>
        Matches r (run O () (load y.publicValues q (keys x.2))) (loadBlame O y.publicValues q (keys x.2))
          fun z a => R.signer z g a ∧ R.seeded z (key s) ⦄
  /-- The clear form, shaped nonces and batches take no such key. -/
  others : (∀ s b, group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧ session.Signer.recover s d b ⦃ r =>
      clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄) ∧
    ∀ x g s v salts, R.group x g → batch.Batch.begin x s v salts ⦃ r => Refuses r .refused ⦄
  stuck : Stuck
  sizes : ∀ x g, R.group x g → group.Group.impl.row x ⦃ r => r.t.val = ρ.t ∧ r.n.val = ρ.n ∧ r.attempts.val = ρ.K ∧
    params.Row.form r ⦃ f => f = .Flags ⦄ ∧ params.Row.impl.attempts r ⦃ k => k.val = ρ.K ⦄ ⦄
  holds : ∀ x g a, R.signer x g a → session.Signer.group x ⦃ y => R.group y g ⦄ ∧ session.Signer.party x ⦃ j => j.val = number a.i ⦄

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

/-- The bytes are a description at some row. -/
def Describes (b : Bytes) : Prop := ∃ ρ ∈ Estimates.rows, ∃ (label : Bytes) (keys : Fin ρ.n → B 2592), label.length < 256 ∧
  Function.Injective keys ∧ b = [1, suite ρ, .ofNat 256 ρ.t, .ofNat 256 ρ.n, .ofNat 256 label.length] ++ label ++ (List.ofFn keys).flatMap B.bytes
/-- The byte x names suite 7 or 11, with any options, at a size t of n that has no row. Suite 11 has eight rows above five
parties, which the model lacks, and neither suite has a row at T = N. -/
def Unfit (x t n : ℕ) : Prop :=
  (x % 32 = 7 ∨ x % 32 = 11 ∧ (t, n) ∉ [(2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6)]) ∧
    ∀ ρ ∈ Estimates.rows, (suite ρ).val = x % 32 → ¬ (ρ.t = t ∧ ρ.n = n)
/-- Bytes that name suite 7, or suite 11 for at most five parties, with no option, or an unfit size, and are no such
description, are refused (V1), for a reason that no seed changes. -/
def Refused : Prop := ∀ d : Slice U8, d.length < 2 ^ 31 → (∀ x ∈ (bytes d.val)[1]?, ∀ t ∈ (bytes d.val)[2]?, ∀ n ∈ (bytes d.val)[3]?,
    x = 7 ∨ x = 11 ∧ n.val ≤ 5 ∨ Unfit x.val t.val n.val) → ¬ Describes (bytes d.val) →
  keygen.Relay.new d ⦃ By False ⦄ ∧ (∀ s fresh, keygen.KeyGen.start s d fresh ⦃ By False ⦄) ∧ ∀ b,
    group.group d b ⦃ r => By (¬ Rust.le 4 d.length ++ bytes d.val <+: bytes b.val) r ∧ (∀ v, confirm.confirm d b v ⦃ After r ⦄) ∧
      halves.ClearGroup.new d b ⦃ After r ⦄ ∧ ∀ s gid j v c, session.Signer.recover s d b ⦃ After r ⦄ ∧
        clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ∧ repair.Signer.take_parcels s d b gid j v ⦃ After r ⦄ ∧
        repair.Signer.recover_repaired s d b j c ⦃ After r ⦄ ⦄ ∧
    confirm.check_confirmed d b ⦃ r => Stops r ∧ ∀ s j, repair.repair_key s d b j ⦃ After r ⦄ ⦄

end Rime.Tie.Seeded
