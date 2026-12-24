import Refine.Freshet.Statement.Claims
import Refine.Nilas.Statement.Game
import Refine.Nilas.Statement.Bodies
import Freshet.Statement.Claims
import Freshet.Witness.Rows
/-!
# The game of the views, played with the translated calls

The honest parties of this game are the crate's own functions: Members::new, Table::decode, the inner Holding::load (Statement/Stored joins the public one), the two votes, the
marks of plain votes and Claim::check. The adversary sends them bytes, and the game keeps the Rust values that they return. It
asks for votes as often as it likes. It wins by a finalization or a notarization whose message repeats the note of the session and that too few honest votes
allowed, by a card under this note
on a table that no honest party holds, by two votes of one kind from one party in one view, on different messages or on a message and plain, or if a call does not
return. Carried says that it wins no more often than the adversary toModel A wins the model's game, or an identity key is forged,
or has the seed of the matrix, or hashes that set marks collide. Secure and SecureNotarize join this with the model's bounds, and SecureAtRows gives figures.

What the game takes from the model, and what it adds.
* The dealing is ideal, as in the model: the game draws one honest lot for each key and nonce and the free part of each lock. It
  writes the holding of an honest party from these values, for the table that the adversary names for this party. To each share and
  each row it adds a value of the adversary's choice, which stands for the lots of other dealers and for a row decoded wrongly.
* The hashes are random tables on the model's points, and the crate's calls read them on the byte forms of ans. The matrix is
  uniform. The spice of tags and the hash of the members are any fixed functions, and the seeds of holdings are known to all.
* Identity keys are any scheme on bytes, and their forgery is a term of the bound. The game signs for an honest party, since the crate
  does not: its vouch, once, its notarize votes, and any string that is neither a vouch nor a notarize vote under the note of
  the session. So the keys may serve other sessions under other notes.
* Carded::check tests the card. Carded::verify calls FIPS 204 with the standard's own hashes, so the finalization is judged by its
  specification Carded.Takes, with the outside call of stock Verify in that place. Verifier shows that the two agree on the real hashes.

What it leaves out.
* The preparation is not played, so the model's joined bound Dealing.Joint.unforgeable is not carried here, but in Prepare.Game. There is one session under the note, with no second attempt, and one list of members, so no claim
  shows that the hash of the members binds a vouch to its list. An honest party takes one table, with the terms and keys of the game.
* A session has at most 16 keys, and each session pays the whole bound. A signature under a key of the session is no win if its message
  lacks the note or names a view of another key, since the verifier refuses it.
* Exactly f parties are corrupt, from the start. Processes do not restart. The adversary is classical, and time is not counted.
  As in the model, the reduction to MLWE draws continuous Gaussians exactly, and SelfTargetMSIS is the form with two calls of H.
* Receivers of votes are not played: the claims Gathers and Assembles cover their calls. An application that tests signatures itself and
  then calls Claim::accept or Carded::read meets the same tests, by the claim Paths, if the members fit the setting.
* Table::decode and Carded::read run the standard's ExpandA on the seed of each key, apart from the game's matrix, and refuse if it
  does not end. Messages of 2^60 bytes or more are refused.
-/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
variable [Lock]

/-! ## The setting -/

/-- A scheme of identity keys on bytes, whose programs call H. The program shared verifies under a key that begins with the seed of
the session's matrix, which the scheme does not see. -/
structure Keys where
  (SK : Type) (keygen : P (Bytes × SK)) (sign : SK → Bytes → P (Option Bytes)) (verify : Bytes → Bytes → Bytes → P Prop)
  (shared : Rho × Mat → Bytes → Bytes → Bytes → P Prop)
abbrev Keys.scheme (K : Keys) : SigScheme Bytes fun _ => Out := ⟨Bytes, K.SK, Bytes, K.keygen, K.sign, K.verify⟩
def Keys.check (K : Keys) (a : Rho × Mat) (pk : Bytes) : Bytes → Bytes → P Prop :=
  if fix 32 pk = a.1 then K.shared a pk else K.verify pk
/-- Each program calls H at most k times. -/
def Keys.Calls (K : Keys) (k : ℕ) : Prop := K.keygen.Calls (fun _ => true) k ∧ (∀ sk m, (K.sign sk m).Calls (fun _ => true) k) ∧
  ∀ a pk m σ, (K.check a pk m σ).Calls (fun _ => true) k

/-- The parties, the corrupt ones, the laws of keys and nonces with the span of a key as cap, the terms of the session without
its keys, the frame, the seed of each holding, and the identity keys. -/
structure Setting where
  (s : Spec.Setting) (C : Finset (Fin s.n)) (S : ShortLived.Signer) (note : Bytes) (first views : ℕ) (frame : Fin 61 → Fin 256)
  (seed : Fin s.n → Fin 32 → Fin 256) (K : Keys)
namespace Setting
variable (Y : Setting)
/-- The number of keys. -/
def count : ℕ := (Y.views + Y.S.cap - 1) / Y.S.cap
def terms (keys : Bytes) : Terms := ⟨Y.note, Y.first, Y.views, Y.S.cap, keys⟩
def Ok : Prop := Y.s.Ok ∧ Y.C.card = Y.s.f ∧ 1 ≤ Y.note.length ∧ Y.note.length ≤ 255 ∧
  keyCount Y.s Y.first Y.views Y.S.cap = .ok Y.count
/-- The place of the view that a message names, or a number past all keys. -/
def view (M : Bytes) : ℕ := ((Y.terms []).viewOf M >>= (Y.terms []).place).toOption.getD (Y.count * Y.S.cap)
/-- The setting of the model: party i, counted from 0, has the point i + 1, and a tag has 10 bytes. -/
abbrev St : Views.Setting :=
  ⟨Y.s.n, Y.s.f, Y.count, Y.s.slots, Y.C, Y.S, F, fun i => (i.val + 1 : ℕ), Fin 10 → Fin 256, Y.view, fun M => M, fun _ M => M, fun _ => rfl⟩
abbrev Table := (z : Views.Point Y.St) → z.Ans
/-- The entries for key κ in the bytes of a table, with the numbers of nonces counted within the block of the key. -/
def entries (x : Bytes) (κ : ℕ) (v : Fin Y.St.L) : Option (Fin Y.St.L × Vec 6 (ZMod 16)) :=
  let p := κ * Y.S.cap + v; let e := entryAt x (79 + Y.note.length + 1952 * Y.count + Y.s.t) p
  if p < Y.views ∧ e.nonce ≠ noNonce then some (⟨e.nonce % Y.S.cap, Nat.mod_lt _ v.pos⟩, e.w1) else none
end Setting
variable {Y : Setting}
abbrev Party (Y : Setting) := Fin Y.s.n
abbrev Share (Y : Setting) := Views.Share Y.St

/-- The model's oracles, answered from O on the crate's byte forms. -/
def ans (Y : Setting) (O : Oracles) : Y.Table
  | .h x => O.h x
  | .g (.table x _) => fix 64 (bytesG O "freshet/table" (le 1 Y.s.n ++ x) 64)
  | .g (.digest x) => fix 64 (bytesG O "freshet/digest" x 64)
  | .g (.mult d) => fun k => multiplier O (.ofFn d) k
  | .g (.tag d b i j y) => fix 10 (tag O (.ofFn d) b.toNat (spice O (.ofFn (Y.seed i)) b.toNat (.ofFn d)) (i + 1) (j + 1) y)
  | .g (.check d i y) => fix 32 (check O (.ofFn d) 0 (i + 1) y)
  | .g (.key d i y) => fix 24 (check O (.ofFn d) 1 (i + 1) y)
  | .g (.salt d φ) => fix 48 (salt O (.ofFn d) (.ofFn φ))
  | .g (.pad d i y) => fun k => (pad O (.ofFn d) (i + 1) y Y.s.width)[k.val]!
/-- The points that have a byte form: the inputs of H that the protocol hashes, and tables with their own entries. -/
def Encodable : Views.Point Y.St → Prop
  | .h x => Hashed x
  | .g (.table x ents) => ents = Y.entries x
  | .g _ => True
/-- A program on H, run on the model's oracles. -/
def onH {α : Type} (p : P α) : Views.O Y.St α := p.via Views.hashH
/-- The crate's outside calls, whose hashes answer from the tables g. The spice and the hash of the members are those of base. Verify
under listed keys answers as check does. Stock Verify (the number 0) takes all that it takes, and under a key of the game only what the model's verifier takes. -/
structure Calls (Y : Setting) where
  (O : Y.Table → Rho × Mat → Oracles) (X : Oracles → Ext) (base : Oracles)
  runs : ∀ g a, Runs (X (O g a)) (O g a)
  tables : ∀ g a z, Encodable z → ans Y (O g a) z = g z
  apart : ∀ g a, ∀ l ∈ ["freshet/spice", "freshet/members"],
    (O g a).g (Refine.Nilas.label l) = base.g (Refine.Nilas.label l)
  verify : ∀ g a pk m σ, Common.fixed g (onH (Y.K.check a pk m σ)) = PMF.pure ((O g a).verify 65 pk m σ = true)
  wider : ∀ g a pk m σ, (O g a).verify 65 pk m σ = true → (O g a).verify 0 pk m σ = true
  stock : ∀ g a t M σ, (O g a).verify 0 (PK.of a t).encode (Nilas.formatted [] M) σ = true →
    Common.fixed g (accepts Views.hashH 55 (PK.of a t) (Nilas.formatted [] M) (sigOf σ)) = PMF.pure True

/-! ## The ideal dealing, on bytes -/

/-- The coefficients of a row of degree f at most. -/
def coeffs (Y : Setting) (r : F → F) : List F :=
  .ofFn (epsilon fun c : Fin (Y.s.f + 1) → F => ∀ y, Locks.evalRow c y = r y)
set_option maxRecDepth 4000 in
/-- What is added to the values of a party: one vector for each key, one for the nonce of each view, and one polynomial for each row. -/
structure Offsets (Y : Setting) where (key nonce : ℕ → Share Y) (row : ℕ → Fin 4 → Fin (Y.s.f + 1) → F)
section Dealt
variable (m : Views.State Y.St) (i : Party Y) (o : Offsets Y)
def keyShare (κ : ℕ) : Share Y :=
  ((m.keys κ).map fun k => rot k.r (Views.shareOf (modq k.s.1) k.coins i)).getD 0 + o.key κ
def nonceShare (x : Bytes) (p : ℕ) : Share Y :=
  (((Views.entAt (Y.entries x (p / Y.S.cap)) p).bind fun e => m.nonces (p / Y.S.cap) e.1).map fun y =>
    rot y.g (Views.shareOf (modq y.y.1) y.coins i)).getD 0 + o.nonce p
/-- The record of the view at place p: four rows, four columns at the base, and the share of the nonce. -/
def record (T : Table) (p : ℕ) : Bytes :=
  let Φ := (m.locks p).getD 0
  encs ((List.finRange 4).flatMap fun k => coeffs Y (Φ k (Y.St.x i) + Locks.evalRow (o.row p k))) ++
    encs ((List.finRange 4).flatMap fun k => T.base.map fun b : ℕ => Φ k b (Y.St.x i)) ++ pack (.ofFn (nonceShare m i o T.bytes p))
def dealt (T : Table) : Bytes :=
  holdingHead (i + 1) T.tab (.ofFn (Y.seed i)) ((List.range Y.count).flatMap fun κ => .ofFn (keyShare m i o κ)) ++
    (List.range Y.views).flatMap (record m i o T)
end Dealt
/-- The keys of the session, from their vectors. -/
def keyBytes (Y : Setting) (a : Rho × Mat) (t : ℕ → Option (Vec 6 Fq)) : Bytes :=
  (List.range Y.count).flatMap fun κ => (PK.of a ((t κ).getD 0)).encode

/-! ## The game -/

inductive Move (Y : Setting)
  | point (z : Views.Point Y.St) | key (κ : ℕ) (r : ZMod 512) (o : Vec 6 Fq) | nonces (κ : ℕ) (g : Fin Y.St.L → ZMod 512)
  | deal (v : ℕ) (ψ : Fin 4 → Fin (Y.St.N - Y.St.f) → Fin (Y.St.f + 1) → F)
  | enrol (keys : Slice U8) | hold (i : Party Y) (table : Slice U8) (o : Offsets Y)
  | notarize (i : Party Y) (M : Slice U8) | finalize (i : Party Y) (M notarization : Slice U8)
  | pass (i : Party Y) (final : Bool) (view : U64) | other (i : Party Y) (m : Bytes)
/-- A reply with a signature if one is made, or a refusal of the crate, or none if the move fits no value that the game holds. -/
abbrev Said := Option (Except Spec.Abort (Bytes × Option Bytes))
abbrev Move.Reply : Move Y → Type
  | .point z => z.Ans | .key κ r o => (Views.Move.key (St := Y.St) κ r o).Reply
  | .nonces κ g => (Views.Move.table (St := Y.St) κ g).Reply | .deal .. => Bool | _ => Said
/-- What the dealing drew, the Rust values of the parties, the messages on which each party sent a notarize vote (false) or a
finalize vote (true), the places of the views in which it noted a plain vote, a mark that a notarization under the note of the session passed with too few votes, and a
mark that a call did not return. -/
structure State (Y : Setting) where
  (model : Views.State Y.St) (members : Option members.Members) (held : Party Y → Option (table.Table × holding.Holding))
  (votes : List (Party Y × Bool × Bytes)) (plains : List (Party Y × Bool × ℕ)) (fooled : Prop) (broke : Bool)
/-- Fewer than N - 2f honest parties sent a vote of this kind on M. -/
def State.Few (s : State Y) (final : Bool) (M : Bytes) : Prop :=
  (Finset.univ.filter fun i => i ∉ Y.C ∧ (i, final, M) ∈ s.votes).card < Y.s.n - 2 * Y.s.f
/-- In one view a party sent votes of one kind on different messages, or on a message and plain. -/
def State.Twice (s : State Y) : Prop := ∃ i final M, (i, final, M) ∈ s.votes ∧
  ((i, final, Y.view M) ∈ s.plains ∨ ∃ M' ≠ M, (i, final, M') ∈ s.votes ∧ Y.view M' = Y.view M)
/-- The string that FIPS 204 signs for a body of party i. -/
def stringOf (m : Members) (i : Party Y) (body : Bytes) : Bytes := Nilas.formatted [] (m.message (i + 1) body)
/-- The message repeats the note of the session. -/
def Noted (Y : Setting) (M : Bytes) : Prop := ∃ v, (Y.terms []).viewOf M = .ok v
/-- The string has the form of a notarize vote or of a vouch of party i, under the note of the session. -/
def Reserved (i : Party Y) (x : Bytes) : Prop := ∃ body, x = stringOf ⟨.ofFn Y.frame, [], []⟩ i body ∧
  (body.head? = some 12 ∧ Noted Y (body.drop 97) ∨ body.head? = some 13 ∧ le 1 Y.note.length ++ Y.note <+: body.drop 129)
/-- All keys, nonces and locks of the session are dealt. -/
def Ready (key shown dealt : ℕ → Prop) : Prop := (∀ κ < Y.count, key κ ∧ shown κ) ∧ ∀ p < Y.views, dealt p

section Host
variable [X : Ext] (x : setting.Setting) (a : Rho × Mat) (k : Party Y → Bytes × Y.K.SK)
/-- Party i signs what Members::message gives for a body. -/
def signs (m : members.Members) (i : Party Y) (body : alloc.vec.Vec U8) (reply : Bytes) (s : State Y) :
    Views.O Y.St (Said × State Y) :=
  match value (m.message ⟨.ofNat _ (i + 1)⟩ body.deref) with
  | some b => (fun σ => (some (.ok (reply, σ)), s)) <$> onH (Y.K.sign (k i).2 (Nilas.formatted [] (bytes b.val)))
  | none => pure (none, { s with broke := true })
/-- A call of the crate. If it returns a value, the game goes on with f. -/
def step {α : Type} (r : Result (core.result.Result α freshet.Abort)) (s : State Y) (f : α → Views.O Y.St (Said × State Y)) :
    Views.O Y.St (Said × State Y) :=
  match value r with
  | some (.Ok y) => f y
  | some (.Err e) => pure (some (.error e), s)
  | none => pure (none, { s with broke := true })
/-- The same for a call that changes the holding of party i. -/
def stepOn {α : Type} (i : Party Y) (T : table.Table) (r : Result (core.result.Result α freshet.Abort × holding.Holding))
    (s : State Y) (f : α → State Y → Views.O Y.St (Said × State Y)) : Views.O Y.St (Said × State Y) :=
  match value r with
  | some (y, h) => let s := { s with held := update s.held i (some (T, h)) }; step (ok y) s (f · s)
  | none => pure (none, { s with broke := true })
/-- A move of the dealing, as the model makes it. -/
def dealer (y : Views.Move Y.St) (s : State Y) : Views.O Y.St (y.Reply × State Y) :=
  (fun r => (r.1, { s with model := r.2 })) <$> Views.step Y.St a y s.model
def host : (y : Move Y) → State Y → Views.O Y.St (y.Reply × State Y)
  | .point z, s => (·, s) <$> call z
  | .key κ r o, s => dealer a (.key κ r o) s
  | .nonces κ g, s => dealer a (.table κ g) s
  | .deal v ψ, s => dealer a (.deal v ψ) s
  | .enrol keys, s =>
    if s.members = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = (k i).1 then
      step (members.Members.new x (arr 61#usize Y.frame) keys) s fun m => pure (some (.ok ([], none)), { s with members := some m })
    else pure (none, s)
  | .hold i b o, s => match s.members with
    | some m =>
      if i ∉ Y.C ∧ s.held i = none ∧ Short b.val ∧ Ready (Y := Y) (fun κ => (s.model.keys κ).isSome)
          (fun κ => (s.model.nonces κ 0).isSome) (fun p => (s.model.locks p).isSome) then
        step (table.Table.decode x b) s fun T =>
          if termsOf T.terms = Y.terms (keyBytes Y a fun κ => (s.model.keys κ).map (·.t)) then
            step (vec (dealt s.model i o (tableOf T)) >>= fun v => holding.Holding.load T ⟨v⟩) s fun h =>
              step (.Ok <$> card.statement m T.tab T.terms) s fun body =>
                signs k m i body [] { s with held := update s.held i (some (T, h)) }
          else pure (none, s)
      else pure (none, s)
    | none => pure (none, s)
  | .notarize i M, s => match s.members, s.held i with
    | some m, some (T, h) => if M.val.length < 2 ^ 60 then
        stepOn i T (h.notarize T M) s fun vote s =>
          step (vec ((bytes vote.val).take 32) >>= fun c => .Ok <$> notarization.statement T.tab c.deref M) s fun body =>
            signs k m i body (bytes vote.val) { s with votes := (i, false, bytes M.val) :: s.votes }
      else pure (none, s)
    | _, _ => pure (none, s)
  | .finalize i M b, s => match s.members, s.held i with
    | some m, some (T, h) => if M.val.length < 2 ^ 60 then
        step (notarization.Claim.check x m M b) s fun o =>
          let s := { s with fooled := s.fooled ∨ Noted Y (bytes M.val) ∧ s.Few false (bytes M.val) }
          stepOn i T (h.finalize T M o) s fun vote s => pure (some (.ok (bytes vote.val, none)),
            { s with votes := (i, true, bytes M.val) :: s.votes })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .pass i final view, s => match s.held i with
    | some (T, h) => stepOn i T (if final then h.pass_final T view else h.pass T view) s fun _ s => pure (some (.ok ([], none)),
        { s with plains := ((Y.terms []).place view.val).toOption.toList.map (i, final, ·) ++ s.plains })
    | none => pure (none, s)
  | .other i b, s => if i ∉ Y.C ∧ ¬ Reserved i b then (fun σ => (some (.ok ([], σ)), s)) <$> onH (Y.K.sign (k i).2 b)
      else pure (none, s)
end Host

/-- The forgery: a card with its number of vouches, a message and a finalization. -/
structure Output where (count : Usize) (card M fin : Slice U8)
/-- A call did not return, a notarization under the note of the session passed with too few votes, or a party voted twice. Or a card passes under the note of the
session, and no honest party holds its table, or the finalization passes with too few votes of this kind. -/
def wins [Ext] (O : Oracles) (x : setting.Setting) (final : Bool) (o : Output) (s : State Y) : Prop :=
  s.broke = true ∨ s.fooled ∨ s.Twice ∨ Short o.card.val ∧ ∃ m ∈ s.members, match value (card.Carded.check x m o.count o.card) with
    | none => True
    | some (.Err _) => False
    | some (.Ok c) => bytes c.terms.note.val = Y.note ∧ ((∀ i, ∀ y ∈ s.held i, c.tab ≠ y.1.tab ∨ termsOf c.terms ≠ termsOf y.1.terms) ∨
        (cardedOf c).Takes (fun pk M σ => O.verify 0 pk (Nilas.formatted [] M) σ = true) (bytes o.M.val) (bytes o.fin.val) ∧
          s.Few final (bytes o.M.val))
/-- The adversary starts from the seed, the matrix and the public identity keys. -/
abbrev Adversary (Y : Setting) := (Rho × Mat) × (Party Y → Bytes) → Prog (Move Y) Move.Reply Output
def game (C : Calls Y) (g : Y.Table) (final : Bool) (A : Adversary Y) : Views.O Y.St Prop := do
  let a ← sample (unif (Rho × Mat))
  let k ← each Y.s.n fun _ => onH Y.K.keygen
  match value (setting.Setting.new ⟨.ofNat _ Y.s.n⟩) with
  | some (.Ok x) => do
    let r ← (A (a, fun i => (k i).1)).serve (@host _ Y (C.X (C.O g a)) x a k) ⟨.empty, none, fun _ => none, [], [], False, false⟩
    pure (@wins _ Y (C.X (C.O g a)) (C.O g a) x final r.1 r.2)
  | _ => pure True
/-- The chance of a win, over tables drawn whole from the laws of the model's random oracles. -/
def chance (C : Calls Y) (final : Bool) (A : Adversary Y) : ENNReal :=
  letI : ∀ z : Views.Point Y.St, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ g, Common.fixed g (game C g final A) True ∂Measure.infinitePi fun z => (Views.Point.law z).toMeasure

/-! ## The reductions -/

/-- What the reductions keep of a party: its table, its offsets, its marks, and the vote that it has sent in each view with the
message and the mark. -/
structure Note (Y : Setting) where
  (T : Table) (o : Offsets Y) (marks : Bool → List Bytes) (sent : Bool → ℕ → Option (Bytes × Bytes × Bytes))
/-- The key vectors, the keys whose nonces are shown, the dealt views, the members, the parties, the signed strings, the first
signature that passes for an honest party on a string that it has not signed, and a mark that two messages met under one mark. -/
structure Notes (Y : Setting) where
  (keys : ℕ → Option (Vec 6 Fq)) (shown dealt : ℕ → Prop) (members : Option Members) (held : Party Y → Option (Note Y))
  (signed : List (Party Y × Bytes)) (forged : Option (Party Y × Bytes × Bytes)) (met : Prop)
def Notes.Stopped (t : Notes Y) : Prop := t.forged.isSome ∨ t.met
/-- The reductions make moves of the model's game, and have parties sign. -/
abbrev Below (Y : Setting) := Prog (Views.Move Y.St ⊕ Party Y × Bytes) (Two Views.Move.Reply fun _ => Option Bytes)
def ask (y : Views.Move Y.St) : Below Y y.Reply := call (R := Two Views.Move.Reply fun _ => Option Bytes) (.inl y)
def askG (z : Views.GIn Y.St) : Below Y z.Ans := ask (.oracle z)
def askH (b : Bytes) : Below Y Out := ask (.hash b)
def askSign (i : Party Y) (b reply : Bytes) (t : Notes Y) : Below Y (Said × Notes Y) :=
  (fun σ => (some (.ok (reply, σ)), { t with signed := (i, b) :: t.signed })) <$>
    call (R := Two Views.Move.Reply fun _ => Option Bytes) (.inr (i, b))
variable (base : Oracles) (a : Rho × Mat)
/-- Tests the signatures of a list on the bodies of its signers, and notes a forgery. -/
def verifyAll (m : Members) (list : Bytes) (who : List ℕ) (body : Party Y → Bytes) (t : Notes Y) : Below Y (Prop × Notes Y) := do
  let σ (j : Party Y) := signature Y.s list (who.idxOf (j.val + 1))
  let ok ← each Y.s.n fun j => if j.val + 1 ∈ who then (Y.K.check a (keyAt m.keys j) (stringOf m j (body j)) (σ j)).via askH else pure True
  pure (∀ j, ok j, { t with forged := ((List.finRange _).find? fun j =>
    j ∉ Y.C ∧ j.val + 1 ∈ who ∧ ok j ∧ (j, stringOf m j (body j)) ∉ t.signed).map fun j => (j, stringOf m j (body j), σ j) })
/-- Check, spice, row and tags. -/
def ballotBytes (i : Party Y) (final : Bool) (d : Dig) (chk : Bytes) (row : F → F) (tags : Party Y → Fin 10 → Fin 256) : Bytes :=
  chk ++ spice base (.ofFn (Y.seed i)) final.toNat (.ofFn d) ++ encs (coeffs Y row) ++ (List.ofFn fun j => .ofFn (tags j)).flatten
/-- A vote of party i on M at place p under the mark v. The mark may refuse it. A repeat gets the vote that was sent, and a first
vote comes from the model's game. A vote that passes the mark of another vote is a meeting. -/
def cast (i : Party Y) (n : Note Y) (final : Bool) (p : ℕ) (M v : Bytes) (t : Notes Y) (first : Below Y (Option Bytes))
    (send : Bytes → Notes Y → Below Y (Said × Notes Y)) : Below Y (Said × Notes Y) :=
  match mark (n.marks final) p v with
  | .error e => pure (some (.error e), t)
  | .ok marks => match n.sent final p with
    | some u => if (u.1, u.2.1) = (M, v) then send u.2.2 t else pure (none, { t with met := True })
    | none => if (n.marks final)[p]! = plain then pure (none, { t with met := True }) else do
      let vote := (← first).getD []
      send vote { t with held := update t.held i (some { n with
        marks := update n.marks final marks, sent := update n.sent final (update (n.sent final) p (some (M, v, vote))) }) }
/-- One move of the adversary. After a forgery or a meeting, only the oracles, the dealing and the marks of plain votes answer. -/
def relay (pub : Party Y → Bytes) : (y : Move Y) → Notes Y → Below Y (y.Reply × Notes Y)
  | .point (.h b), t => (·, t) <$> askH b
  | .point (.g z), t => (·, t) <$> askG z
  | .key κ r o, t => (fun y => (y, y.elim t fun y => { t with keys := update t.keys κ (some y.1) })) <$> ask (.key κ r o)
  | .nonces κ g, t => (fun y => (y, y.elim t fun _ => { t with shown := update t.shown κ True })) <$> ask (.table κ g)
  | .deal v ψ, t => (·, { t with dealt := update t.dealt v True }) <$> ask (.deal v ψ)
  | .enrol keys, t => pure <|
    if ¬ t.Stopped ∧ t.members = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = pub i then
      match newMembers base Y.s (.ofFn Y.frame) (bytes keys.val) with
      | .ok m => (some (.ok ([], none)), { t with members := some m })
      | .error e => (some (.error e), t)
    else (none, t)
  | .hold i b o, t => match t.members with
    | some m =>
      if ¬ t.Stopped ∧ i ∉ Y.C ∧ t.held i = none ∧ Short b.val ∧ Ready (Y := Y) (fun κ => (t.keys κ).isSome) t.shown t.dealt then
        match readTable base Y.s (bytes b.val) with
        | .error e => pure (some (.error e), t)
        | .ok T => if T.terms = Y.terms (keyBytes Y a t.keys) then do
            let tab := List.ofFn (← askG (.table T.bytes (Y.entries T.bytes)))
            let _ ← each Y.count fun κ => ask (.entry i κ T.bytes (Y.entries T.bytes))
            askSign i (stringOf m i (vouchBody m tab T.terms)) [] { t with held := update t.held i (some
              ⟨{ T with tab }, o, fun _ => .replicate Y.views (Refine.RangeKeys.Spec.zeros 64), fun _ _ => none⟩) }
          else pure (none, t)
      else pure (none, t)
    | none => pure (none, t)
  | .notarize i M, t => match t.members, t.held i with
    | some m, some n => if ¬ t.Stopped ∧ M.val.length < 2 ^ 60 then
        let M := bytes M.val
        match n.T.placeOf M with
        | .error e => pure (some (.error e), t)
        | .ok p => do
          let d ← askG (.digest (n.T.tab ++ M))
          let α ← askG (.mult d)
          let added := Views.firstLock (St := Y.St) (fun k _ => Locks.evalRow (n.o.row p k)) α 0
          cast i n false p M (.ofFn d) t
            (Option.map (fun w => ballotBytes base i false d (.ofFn w.chk) (w.row + added) w.tags) <$> ask (.notarize i p M))
            fun vote => askSign i (stringOf m i (statement n.T.tab (vote.take 32) M)) vote
      else pure (none, t)
    | _, _ => pure (none, t)
  | .finalize i M b, t => match t.members, t.held i with
    | some m, some n => if ¬ t.Stopped ∧ M.val.length < 2 ^ 60 then
        let M := bytes M.val; let b := bytes b.val; let list := b.drop Y.s.claimLen
        match readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1), signers Y.s Y.s.t list with
        | .ok φ, some who => do
          let φ : Fin (Y.s.f + 1) → F := fun e => φ[e.val]!
          let d ← askG (.digest (b.take 64 ++ M))
          let chk ← each Y.s.n fun j => askG (.check d j (Locks.evalRow φ (Y.St.x j)))
          let (good, t) ← verifyAll a m list who (fun j => statement (b.take 64) (.ofFn (chk j)) M) t
          if t.Stopped then pure (none, t) else if ¬ good then pure (some (.error .Signature), t)
          else if b.take 64 ≠ n.T.tab then pure (some (.error .Table), t) else
          match n.T.placeOf M with
          | .error e => pure (some (.error e), t)
          | .ok p => do
            let salt ← askG (.salt d φ)
            let mu ← Common.digest askH (PK.of a ((t.keys (p / Y.S.cap)).getD 0)) (Core.formatted salt M)
            let (_, c) ← Common.challengeOf askH mu (n.T.entry p).w1
            cast i n true p M mu t
              (Option.map (fun w => ballotBytes base i true d (.ofFn w.check) (w.row + Locks.evalRow (n.o.row p 3)) w.tags ++
                  pack (.ofFn (w.ct + n.o.nonce p + scale c (n.o.key (p / Y.S.cap))))) <$>
                ask (.finalize i p M φ (Finset.univ.filter fun j => j.val + 1 ∈ who) chk))
              fun vote t => pure (some (.ok (vote, none)), t)
        | _, _ => pure (some (.error .Malformed), t)
      else pure (none, t)
    | _, _ => pure (none, t)
  | .pass i final view, t => pure <| match t.held i with
    | some n => match n.T.terms.place view.val with
      | .error _ => (some (.ok ([], none)), t)
      | .ok p => match mark (n.marks final) p plain with
        | .error e => (some (.error e), t)
        | .ok marks => if (n.sent final p).isSome then (none, { t with met := True }) else
          (some (.ok ([], none)), { t with held := update t.held i (some { n with marks := update n.marks final marks }) })
    | none => (none, t)
  | .other i b, t => if ¬ t.Stopped ∧ i ∉ Y.C ∧ ¬ Reserved i b then askSign i b [] t else pure (none, t)
/-- The whole run: the adversary's moves, then the test of the vouches on its card. -/
def run (pub : Party Y → Bytes) (A : Adversary Y) : Below Y (Output × Notes Y) := do
  let (o, t) ← (A (a, pub)).serve (relay base a pub) ⟨fun _ => none, fun _ => False, fun _ => False, none, fun _ => none, [], none, False⟩
  match t.members, readCard Y.s (bytes o.card.val) with
  | some m, .ok (c, e) => if t.Stopped then pure (o, t) else
    let list := (bytes o.card.val).drop e
    (fun r => (o, r.2)) <$> verifyAll a m list ((signers Y.s o.count.val list).getD []) (fun _ => vouchBody m c.tab c.terms) t
  | _, _ => pure (o, t)
/-- **The reduction to the model's game.** It makes the identity keys, runs the adversary once, decodes its requests and encodes
the replies. -/
def toModel (A : Adversary Y) : Views.Adversary Y.St := fun a => do
  let hash (b : Bytes) : Prog (Views.Move Y.St) Views.Move.Reply Out := call (Views.Move.hash b)
  let k ← each Y.s.n fun _ => Y.K.keygen.via hash
  let (o, _) ← (run base a (fun i => (k i).1) A).via fun
    | .inl y => call y
    | .inr (i, b) => (Y.K.sign (k i).2 b).via hash
  let M := bytes o.M.val
  pure ⟨Y.view M / Y.S.cap, M, fix 48 (bytes o.fin.val), sigOf ((bytes o.fin.val).drop 48)⟩
/-- The calls of a forger of identity keys, with G as oracles of its own. -/
abbrev Forging (Y : Setting) := Prog ((Bytes ⊕ Bytes) ⊕ Views.GIn Y.St) (Two (Two (fun _ => Out) fun _ => Option Bytes) Views.GIn.Ans)
/-- **The reduction to the identity key of party i.** It plays the model's game itself, and gives the forgery that the run notes. -/
def toForger (A : Adversary Y) (i : Party Y) : Y.K.scheme.Forger (Bytes × Bytes) := fun pk => aside Views.GIn.law do
  let hash (b : Bytes) : Forging Y Out := call (Sum.inl (Sum.inl b))
  let a ← sample (unif (Rho × Mat))
  let k ← each Y.s.n fun _ => Y.K.keygen.via hash
  let r ← (run base a (update (fun j => (k j).1) i pk) A).serve (fun
    | .inl y, m => (Views.step Y.St a y m).via fun | .h b => hash b | .g z => (call (Sum.inr z) : Forging Y _)
    | .inr (j, b), m => (·, m) <$> if j = i then (call (Sum.inl (Sum.inr b)) : Forging Y _) else (Y.K.sign (k j).2 b).via hash)
    Views.State.empty
  pure ((r.1.2.forged.map (·.2)).getD ([], []))

/-! ## The claims -/

def Move.isH : Move Y → Bool | .point (.h _) => true | _ => false
def Move.isG : Move Y → Bool | .point (.g _) => true | _ => false
/-- The moves that make honest parties hash or sign. -/
def Move.isAsk : Move Y → Bool | .hold .. | .notarize .. | .finalize .. | .other .. => true | _ => false
/-- The adversary calls H and G at most qH and qG times, and asks honest parties at most qA times. -/
def Counted (A : Adversary Y) (qH qG qA : ℕ) : Prop :=
  ∀ i, (A i).Calls Move.isH qH ∧ (A i).Calls Move.isG qG ∧ (A i).Calls Move.isAsk qA
/-- The reduction's calls of H and of G, if each program of the identity keys makes at most k calls. -/
def callsH (Y : Setting) (k qH qA : ℕ) : ℕ := qH + (Y.s.n * k + 4) * (qA + 2)
def callsG (Y : Setting) (qG qA : ℕ) : ℕ := qG + (Y.s.n + 2) * qA
/-- Forged identity keys, an identity key with the seed of the matrix, and marks that meet: two digests or two message
representatives that are equal, or one that is all zeros or all ones, among n calls in all. -/
def loss (base : Oracles) (A : Adversary Y) (n : ℕ) : ℝ :=
  ∑ i, Y.K.scheme.euf World.rom.env (toForger base A i) + Y.s.n / 2 ^ 256 + (n + 1) ^ 2 / 2 ^ 512
/-- All calls of the oracles in a run of the model's game under the reduction. -/
def callsAll (Y : Setting) (k qH qG qA : ℕ) : ℕ := callsH Y k qH qA + callsG Y qG qA + (2 * Y.s.n + 16) * qA
/-- The model's rule of consent: finalize votes, or notarize votes. -/
def few (final : Bool) : Views.State Y.St → Bytes → Prop := if final then Views.fewFinal else Views.fewNotarize
end Refine.Freshet.Code

namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Common Rust freshet Spec _root_.Freshet Finset
open Refine.RangeKeys (Wide)
/-- **A win on the code is a win in the model**, short of the loss. The reductions keep counts of calls. -/
def Carried : Prop := ∀ [Lock] (Y : Setting) (C : Calls Y) (A : Adversary Y) (k qH qG qA : ℕ), Wide → Y.Ok → Y.K.Calls k →
  Counted A qH qG qA → Y.St.Valid ∧
  (∀ final, chance C final A ≤
    .ofReal (Views.chance Y.St (few final) (toModel C.base A) + loss C.base A (callsAll Y k qH qG qA))) ∧
  (∀ a, (toModel C.base A a).Calls Views.Move.isH (callsH Y k qH qA) ∧ (toModel C.base A a).Calls Views.Move.isG (callsG Y qG qA) ∧
    (toModel C.base A a).Calls Views.Move.isVote qA) ∧
  ∀ i pk, (toForger C.base A i pk).Calls (·.isLeft) (callsH Y k qH qA + 4 * qA) ∧ (toForger C.base A i pk).Calls (·.isRight) qA
/-- **One block in a view.** If no party voted twice, two messages of one view do not both have N - 2f honest votes of one kind. -/
def OneBlock : Prop := ∀ [Lock] (Y : Setting) (s : State Y) (final : Bool) (M M' : Bytes), Y.Ok → ¬ s.Twice → Y.view M = Y.view M' →
  ¬ s.Few final M → ¬ s.Few final M' → M = M'
/-- **The code is unforgeable.** A forger whom fewer than N - 2f honest finalize votes allowed wins at most as often as the model's
bound at the reduction allows, which ends in ML-DSA-65's own MLWE and SelfTargetMSIS, plus the loss. -/
def Secure : Prop := ∀ [Lock] (Y : Setting) (C : Calls Y) (A : Adversary Y) (k qH qG qA : ℕ), Wide → Y.Ok → Y.K.Calls k →
  Counted A qH qG qA → ∀ (W : ShortLived.Widths) (eS μ e δ : ℝ) (o₀ : Y.S.Off), Y.S.Fit W eS μ → 0 ≤ e → Core.ImageNear Y.S e δ → 0 ≤ δ →
  let B := toModel C.base A; let n := callsH Y k qH qA + 4 * qA
  chance C true A ≤ .ofReal (∑ κ ∈ range Y.count,
    (Core.shortBound Y.S W eS μ n (Core.embed o₀ (Views.toCore κ B)) +
      ∑ j ∈ range Y.S.cap, ((1 + e) * Core.shortBound Y.S W eS μ n (Core.embedAt o₀ j (Views.toCore κ B)) + δ) +
      (Y.S.cap + 1) * (Core.overBudget Y.S + Core.small Y.S n)) +
    Views.lockLoss Y.St (Views.gCalls Y.St (callsG Y qG qA) qA) + loss C.base A (callsAll Y k qH qG qA))
/-- **The same with consent at the notarize vote**, where the model's bound guesses no slot. -/
def SecureNotarize : Prop := ∀ [Lock] (Y : Setting) (C : Calls Y) (A : Adversary Y) (k qH qG qA : ℕ), Wide → Y.Ok → Y.K.Calls k →
  Counted A qH qG qA → ∀ (W : ShortLived.Widths) (eS μ : ℝ) (o₀ : Y.S.Off), Y.S.Fit W eS μ →
  let B := toModel C.base A; let n := callsH Y k qH qA + 4 * qA
  chance C false A ≤ .ofReal (∑ κ ∈ range Y.count,
    (Core.shortBound Y.S W eS μ n (Core.embed o₀ (Views.toCore κ B)) + Core.overBudget Y.S + Core.small Y.S n) +
    Views.lockLoss Y.St (Views.gCalls Y.St (callsG Y qG qA) qA) + loss C.base A (callsAll Y k qH qG qA))
/-- **The rows.** For each number of parties, a row of the model has the weights, the bits and the span of the code. Its signer meets the
premises of both bounds at each span that terms may have. -/
def RowsMet : Prop := ∀ s : Spec.Setting, ∃ w ∈ Rows.rows, w.L = s.span ∧ w.b = s.bits ∧ w.s1 = [1, 7] ∧ w.s2 = [1, 3] ∧
  w.y1 = [1, 7, 49, 346, 519] ∧ w.y2 = [1, 7, 49, s.last] ∧ ∀ span ≤ s.span, let S := { w with L := span }.signer
    S.cap = span ∧ S.Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧ Core.ImageNear S Rows.imageE (1 / 2 ^ 200) ∧ Core.overBudget S ≤ 1 / 2 ^ 160
/-- **The bound in figures.** At a row, at any span up to its own, take up to 2^128 calls in all. Let each reduction that Secure names have advantage at most
εM against ML-DSA-65's MLWE and εS against its SelfTargetMSIS. Then a win in one session costs 1.005 · 1025 · 16 times these advantages,
the forgeries of identity keys, 2^-145, and 2^-205 for each call of G. -/
def SecureAtRows : Prop := ∀ [Lock] (Y : Setting) (C : Calls Y) (A : Adversary Y) (k qH qG qA : ℕ), Wide → Y.Ok → Y.K.Calls k →
  Counted A qH qG qA → callsAll Y k qH qG qA ≤ 2 ^ 128 → ∀ w ∈ Rows.rows, ∀ span ≤ w.L, Y.S = { w with L := span }.signer →
  ∀ (o₀ : Y.S.Off) (εM εS : ℝ), let B κ guess := Core.embedWith o₀ guess (Views.toCore κ (toModel C.base A))
  0 ≤ εM → 0 ≤ εS → (∀ κ < Y.count, ∀ guess, World.rom.mlwe65 (ShortLived.toKey w.widths (B κ guess)) ≤ εM ∧
    World.rom.stmsis65 (ShortLived.toSis w.widths (B κ guess)) ≤ εS) →
  chance C true A ≤ .ofReal (1.005 * 1025 * 16 * (εM + εS) + ∑ i, Y.K.scheme.euf World.rom.env (toForger C.base A i) + 1 / 2 ^ 145 +
    Views.gCalls Y.St (callsG Y qG qA) qA / 2 ^ 205)
/-- **The judge of the game is the crate's verifier** when the outside call of Verify is FIPS 204's on the standard's hashes, with loops cut at the bounds of the crate mldsa. -/
def Verifier : Prop := ∀ (O : Oracles) (s : Spec.Setting) (c : card.Carded) (M fin : Slice U8), Wide → s.Ok →
  Refine.Nilas.IsReal O.toRange.toOracles → CardedGood s c → Short M.val → c.verify M fin ⦃ b => b = true ↔
    (cardedOf c).Takes (fun pk M σ => O.verify 0 pk (Nilas.formatted [] M) σ = true) (bytes M.val) (bytes fin.val) ⦄
end Refine.Freshet.Code
