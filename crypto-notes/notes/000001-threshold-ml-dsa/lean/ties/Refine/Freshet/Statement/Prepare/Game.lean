import Refine.Freshet.Statement.Prepare.Calls
/-!
# The preparation and the views, played with the translated calls

The honest parties of this game are the crate's own functions, from Hello to the vouch and both votes. The adversary is the network, the
coordinator and the corrupt parties, whose identity keys it names. It sends any bytes and sees all that honest parties send. It wins by a
finalization under a key on which too few honest parties voted to finalize, by a card under the note of a session that no honest party vouched
for, by a finalize vote on too few notarize votes, by two votes of one kind from one party in one view of a session, on different messages or on a message and plain, by a guess of a dealer's
seed or of a salt between honest parties that was not shown, if a dealer encapsulates to a key that its honest receiver did not make for it in this
session, or if a call does not return. The claims (Prepare.Bounds) say that it wins no more often than its reduction wins the game Freshet.Dealing,
but for forged identity keys, collisions of marks, a computed term for guesses and runs in which a link fails.

**How the outside calls are played.** No outside call runs the crate's own bodies of the hashes. Each call runs on oracles of its own (oraclesFor), so the
bodies enter by the random-oracle heuristic alone. The expansion of keys is no outside call. The vouch and the test of the card run ExpandA and tr on the standard's hashes, apart from the game's matrix and H, and refuse if ExpandA does not end.
* *Random tables of the model*, which the adversary calls by the move point: H, the hashes of the views, the commitments of key lots, the draws of
  lots, and the weights of both tests, which are read at the digest of the model's header. The digest of a parcel from a corrupt dealer is such a
  table too, and the move parcel gives it for a parcel whose secret the adversary need not know. The matrix and its seed are uniform.
* *Ideal values.* Each call gets a fresh seed. On it a dealer reads fresh coins for ML-KEM and the model's coins. Under its secrets it reads the
  streams of its f stream parties from these coins too, and its other streams are fresh values. It covers a nonce lot by the model's pad and lists the
  opening under fresh bytes. Between honest parties the salts and hashes of leaves and the pads of columns are fresh values. A dealing also shows
  what the model's game shows of it, and the streams of corrupt receivers.
* *Fixed functions.* All other hashes, ML-KEM, the one-time keys and the identity keys are any functions that do not call H, though in the crate they
  share SHAKE256 with it. The game of the views lets identity keys share H, and this one does not.
* *The verifier* tests the card with the crate's code, and the finalization by Carded.Takes with the model's form of FIPS 204's Verify on the table H.
  Judges (Prepare.Bodies) shows that Carded::verify takes no more where H and the matrices are the standard's.

**When a link fails.** The chance of this event stays a term of each bound of Prepare.Bounds. Prepare.Linked reduces it to games on G, identity keys, ML-DSA-87 and ML-KEM-1024. Lean does not count time,
so the chance is small only for adversaries that cannot break the fixed functions on the links and seals of the run. Each case follows, with what stands behind it.
* A join that a dealer admits differs from a join of the same honest party but has its digest, or a key differs from that party's key but has its digest:
  collisions of G. A join that its party never signed is no failed link, since the term for identity keys pays for it.
* A dealing in the name of an honest dealer is taken but differs from the one sent, or decrypts to another secret: a forged seal of ML-DSA-87, a
  collision of G, or a failure of decryption in ML-KEM-1024.
* An echo tag or a stamp counts on bytes that its honest sender did not send: a forged tag under the key of a link.
* Two strings that honest parties hash for their decisions have one digest, or two processes of a party or two shapes meet under one name: collisions of G.
* Honest parties of two sessions vouch for tables with the same bytes, and so with the same keys. A table begins with the digest of its plan, this digest
  hashes that of the deal, and that one hashes the name of the session. Two sessions bear different names, so this is a collision of G under plan or deal.
* The adversary names the secret of a link ahead of the dealing, or a secret or key between honest parties: a break of ML-KEM-1024 under chosen
  ciphertexts, or of G on its secret.

The last case, and the win by a seed or salt, see only the move guess. This move changes nothing else, and an adversary may leave it out, since the fixed
functions are known. So both have a meaning only under a rule that is not part of this game: each call of G under the labels dealer, stream, link, sieve,
grain, leaf, column, echo and stamp is played as a guess. Prepare.Raw plays this rule (Random), with the chance of a failed link as a term. Calls under cover and listed at hidden inputs are neither points nor guesses, and no term pays for them.

**Limits.**
* There is one list, exactly f parties are corrupt from the start, and the adversary is classical. The lasting secrets are known. Words have 64 bits, the
  strings of most requests have under 2^61 bytes, and messages under 2^60.
* The sessions are fixed ahead and share their sizes, with as many views as their keys span, and sessions under one note begin at one view. So no two
  ranges of views run under one note.
* The tables of a session go by its number. A new name costs one hash, since a join tests the party's own life alone. So each name under which the adversary
  calls such a table counts as a session, and the terms of its keys are paid for each. The digest of a table goes by this number too, which the crate's hash does
  not read. The number enters twice: in the entries, and in the value pd in front, which is read at the number, the plan and the key vectors. That the locks
  are paid once rests on this numbering and on the one list. An adversary on bytes must tell the session, the plan and the key vectors of a table from its
  bytes and its earlier calls. In the model, Freshet.Dealing.Statement.Unnumbered drops the numbers of the entries at (qh + qm)²/2^512 for qh calls
  and qm other moves, and pd stands for the digest that begins a table. Here this digest is a fixed function among the bytes and pd stands beside it, so that
  step would leave the number in pd, and it is not carried. No bound holds a term for reading a table from its bytes alone. It would have to pay for collisions
  along the chain of digests from the name to the plan, of the order of Q²/2^512 for Q calls, and for calls that hold a key before its lots are opened, where
  a guess of the seed or opening of an honest lot passes at q^-17 a call.
* Outside the sessions an identity key signs no join, and no notarize vote or vouch under the note of a session.
* The weights of a header are read with the digests that come with it, the digest of a table with the plan and key vectors behind it, and a tag at the
  spice of its voter alone. The digest of one parcel may differ between an honest and a corrupt dealer.
* An answer gives bytes and values apart, so a run of a real adversary needs a draw back of bytes from values, and sets the hashes that cover and
  list a nonce lot once seeds or masters are open, and the leaf of a spare once it is shown. Prepare.Raw takes the step from an adversary on bytes to moves for nine labels, under a rule on seats, and not for tags, weights, digests of parcels and ideal values.
* A party loads its holding once, at its vouch, by the inner load (Prepare.Public has the public calls). The coordinator's calls and the receivers of votes are not played.
* Sessions under one note keep marks of their own, so two votes in one view are a win within a session alone. One vote of each kind in a view across
  attempts is the host's duty (Prepare.Safety, and Freshet.Dealing.Statement.OneFinal in the model). A notarization on too few votes counts only if the party then sends its finalize vote.
* The reductions draw the fresh values of a request whole, at a vote too (about 2^22 values mod q at 25 parties with one key, and 2^26 with 16 keys,
  computed), and the forger of identity keys keeps the model's tables itself. No count shows this work.
-/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Result Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padBytes)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut Scores)
open freshet.prepare

variable [Lock] {Y : Setting}

/-! ## What the game notes -/

/-- The fresh values of one call: seed, coins for ML-KEM and the seal, a stream for each party, the bytes that hide each opening, salt and
hash of each leaf, and a pad for the columns of each party. -/
structure Fresh (Y : Setting) where
  (seed : Dig) (coins : Fin (32 * (Y.s.n + 1)) → Fin 256)
  (stream : Party Y → Fin (Y.shape.low (Y.group ⟨[], [], []⟩ (0, 0)) + Y.shape.high (Y.group ⟨[], [], []⟩ (0, 0))) → Fq)
  (hide : Lot Y → Fin 48 → Fin 256) (grain : Party Y → Lot Y → Fin 32 → Fin 256) (leaf : Party Y → Lot Y → Fin 48 → Fin 256)
  (pad : Party Y → Fin (36 * Y.G.V) → Fq)
def Fresh.law (Y : Setting) : PMF (Fresh Y) := do
  pure ⟨← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
/-- What an honest dealer sent to one party, the secret of the link, and the salts and hashes of its leaves. -/
structure Link (Y : Setting) where (sid front parcel secret : Bytes) (grain : Lot Y → Fin 32 → Fin 256) (leaf : Lot Y → Fin 48 → Fin 256)
/-- Digest and scores of a header, and the digests of the lots, as the model's party keeps them. -/
abbrev Got (Y : Setting) := (Dig × Scores Y.G) × (Lot Y → Dig)
/-- The name of the session, the seeds of ML-KEM, the links as a dealer, what the party took, both decisions as values of the model, the
digests that it echoed, the strings that it hashed for its decisions, the columns that it sent, and the seed of its dealing. -/
structure Notes (Y : Setting) where
  (sid : Bytes) (seeds : List Bytes) (links : Party Y → Option (Link Y)) (got : Party Y → Option (Got Y))
  (deal : Option (Dealing.Deal Y.G)) (plan : Option (Dealing.Plan Y.G)) (echoed : List Bytes) (hashed : List (String × Bytes))
  (columns : Party Y → Bytes) (seed : Option Dig)
def Notes.empty : Notes Y := ⟨[], [], fun _ => none, fun _ => none, none, none, [], [], fun _ => [], none⟩
/-- The party with the number i. -/
def partyAt (Y : Setting) (i : ℕ) : Option (Party Y) := if h : 1 ≤ i ∧ i - 1 < Y.s.n then some ⟨i - 1, h.2⟩ else none
variable (g : Group)
/-- The first decision as a value: the counted dealers, what the party took from them, and the lots that the digest makes them keep. -/
def DealIs (x : DealEchoed) (got : Party Y → Option (Got Y)) (d : Dealing.Deal Y.G) : Prop := ∀ i : Party Y,
  let t := sort Y.O g Y.shape x.deal (i.val + 1)
  (i ∈ d.counted ↔ i.val + 1 ∈ x.counted) ∧ (d.hd i, d.cm i) = (if i ∈ d.counted then (got i).getD 0 else 0) ∧
    (∀ k, (d.key i k).val = t.keys[k.val]!) ∧ ∀ n, (d.keeps i n).val = t.kept.getD n.val Y.shape.keyLots
def PlanIs (x : PlanEchoed) (d : Dealing.Deal Y.G) (π : Dealing.Plan Y.G) : Prop := π.deal = d ∧
  x.plan.passing = .ofFn (fun i => (π.P i).val + 1) ∧ (∀ k, x.plan.makers = .ofFn fun i => (π.Kd k i).val + 1) ∧
  (∀ k, π.sum k = x.plan.sums[k.val]!) ∧ ∀ v j, π.rot v j = spin Y.O x.digest v j
def chosen {α : Type} (p : α → Prop) : Option α := if h : ∃ x, p x then some h.choose else none
/-- The secrets that a dealer draws for the parties. -/
def secretsOf (x : Joined) (req : Bytes) (R : Fresh Y) (m : Party Y) : Bytes :=
  ((x.admit Y.O g req >>= fun P => sealAll Y.O g P (req.drop g.s.n) (.ofFn R.coins)).toOption.map (·.secrets[m.val]!)).getD []
/-- The strings that a party hashes when it takes a front. -/
def frontStrings (sid : Bytes) (i : ℕ) (front : Bytes) : List (String × Bytes) :=
  [("freshet/header", sid ++ le 1 i ++ front.take g.headerLen), ("freshet/digests", front.drop (g.headerLen + 7219))]
/-- The notes after a step of party l from x to y with the reply r. The value got belongs to the dealing that the step makes or takes. -/
def Notes.after (t : Notes Y) (l : Party Y) (R : Fresh Y) (got : Got Y) : Local → Ask → Local → List Bytes → Notes Y
  | .greeted _, _, .joined y, _ => { t with sid := y.session.sid, seeds := y.seeds }
  | .joined x, .deal req, .dealt _, r => { t with
      links := fun m => some ⟨t.sid, r[0]!, r[m.val + 2]!, secretsOf g x (bytes req.val) R m, R.grain m, R.leaf m⟩
      got := update t.got l (some got), hashed := frontStrings g t.sid (l + 1) r[0]! ++ t.hashed, seed := some R.seed }
  | .dealt x, .take i front _, .dealt y, _ => match partyAt Y i.val with
    | some j => if x.verdicts[j.val]! = 1 ∧ y.verdicts[j.val]! = 0 then
        { t with got := update t.got j (some got), hashed := frontStrings g t.sid i.val (bytes front.val) ++ t.hashed } else t
    | none => t
  | .checked x, .echoDeal req, .echoed y, _ => { t with
      deal := chosen (DealIs g y t.got), echoed := y.deal :: t.echoed
      hashed := ("freshet/deal", t.sid ++ bytes req.val ++ y.counted.flatMap (x.held.headers[· - 1]!)) :: t.hashed }
  | .echoed _, .spares _, .spared _, r => { t with columns := fun j => r[j.val + 1]! }
  | .spared x, .echoPlan req, .planned y, _ => { t with
      plan := t.deal.bind fun d => chosen (PlanIs y d), echoed := y.digest :: t.echoed
      hashed := ("freshet/plan", x.earlier.deal ++ bytes req.val) :: t.hashed }
  | _, _, _, _ => t
/-- No dealing, tag or stamp of an honest party is false in this call of party l. N gives the notes of the session. -/
def Genuine (N : Party Y → Notes Y) (l : Party Y) : Local → Ask → Prop :=
  let echoed (k : Links) (d tags : Bytes) := ∀ j ∉ Y.C, j ≠ l → k.heard[j.val]! = true →
    cut tags (32 * j.val) 32 = echoTag Y.O k.back[j.val]! d → d ∈ (N j).echoed
  fun
  | .dealt x, .take i front pc => ∀ j ∉ Y.C, i.val = j.val + 1 → x.verdicts[j.val]! = 1 →
      (∀ y ∈ (x.take Y.O g i.val (bytes front.val) (bytes pc.val)).toOption, y.1 ≠ 1 → ∃ k ∈ (N j).links l,
        k.sid = x.session.sid ∧ frontStrings g [] 0 k.front = frontStrings g [] 0 (bytes front.val) ∧ k.parcel = bytes pc.val ∧
          Y.O.decaps x.seeds[j.val]! ((bytes pc.val).take 1568) = k.secret)
  | .echoed x, .spares tags => echoed x.held.links x.deal (bytes tags.val)
  | .planned x, .open tags => echoed x.earlier.earlier.held.links x.digest (bytes tags.val)
  | .opened x, .vouch _ columns => ∀ j ∉ Y.C, j ≠ l → j.val < columns.val.length → x.links.heard[j.val]! = true →
      let c := (owned columns.val)[j.val]!
      c.drop (c.length - 32) = stamp Y.O x.links.back[j.val]! (c.take (c.length - 32)) → c = (N j).columns l
  | _, _ => True
/-- The join of party j that a request shows among those of the parties P: the digests of its keys, its key for the dealer and its signature. -/
def shownJoin (req : Bytes) (P : List ℕ) (j : Party Y) : Bytes := cut req (g.s.n + g.shownJoinLen * P.idxOf (j.val + 1)) g.shownJoinLen
/-- Each honest party that dealer l admits has joined under the name of the session, and made for l the key that the request shows. -/
def TrueKeys (N : Party Y → Notes Y) (l : Party Y) (x : Joined) (req : Bytes) : Prop := ∀ P ∈ (x.admit Y.O g req).toOption, ∀ j ∉ Y.C,
  j.val + 1 ∈ P → (N j).sid = x.session.sid ∧ cut (shownJoin g req P j) (64 * g.s.n) 1568 = Y.O.kemKey (N j).seeds[l.val]!
/-- The digests of the keys that party j made at its join. -/
def Notes.keys (t : Notes Y) (j : Party Y) : Bytes :=
  g.s.parties.flatMap fun i => if i = j.val + 1 then zeros 64 else keyDig Y.O (Y.O.kemKey t.seeds[i - 1]!)
/-- Two strings differ and have one digest. -/
def Clash (O : Oracles) (s : String) (x y : Bytes) : Prop := x ≠ y ∧ bytesG O s x 64 = bytesG O s y 64
/-- No shown join of an honest party clashes with a join that this party made in any session, and no shown key with its key for dealer l. -/
def Unmet (N : Fin Y.U → Party Y → Notes Y) (l : Party Y) (x : Joined) (req : Bytes) : Prop := ∀ P ∈ (x.admit Y.O g req).toOption, ∀ j ∉ Y.C,
  j.val + 1 ∈ P → ∀ κ, let t := N κ j; let y := shownJoin g req P j; t.seeds ≠ [] →
    ¬ Clash Y.O "freshet/join" (x.session.sid ++ le 1 (j + 1) ++ y.take (64 * g.s.n)) (t.sid ++ le 1 (j + 1) ++ t.keys g j) ∧
    ¬ Clash Y.O "freshet/ek" (cut y (64 * g.s.n) 1568) (Y.O.kemKey t.seeds[l.val]!)
/-- No two strings that the parties of a session hashed for their decisions have one digest. -/
def Apart (N : Party Y → Notes Y) : Prop :=
  ∀ j j', ∀ e ∈ (N j).hashed, ∀ e' ∈ (N j').hashed, bytesG Y.O e.1 e.2 64 = bytesG Y.O e'.1 e'.2 64 → e = e'

/-! ## The marks of a call -/

/-- The salts and hashes of leaves on a link between honest parties. -/
def Link.leaves (k : Link Y) (i m : Party Y) : Mark := .any ((List.finRange Y.lots).flatMap fun a : Lot Y =>
  [.on "freshet/grain" (· = sieve Y.O k.sid (i + 1) (m + 1) k.secret ++ be 2 a) (.ofFn (k.grain a), []),
   .on "freshet/leaf" (pair k.sid (i + 1) (m + 1) ++ .ofFn (k.grain a) <+: ·) (.ofFn (k.leaf a), [])])
def streamMark (sid secret : Bytes) (i m : Party Y) (v : Vals) : Mark := .on "freshet/stream" (· = pair sid (i + 1) (m + 1) ++ secret) ([], v)
def weightMark (w : Dealing.Weights Y.G) : Mark := .on "freshet/weights" (fun _ => True) ([], weightVals w)
/-- The pads of columns under the keys k, one for each party that has one. -/
def padMark (k : List Bytes) (pads : Party Y → Option Vals) : Mark :=
  .any ((List.finRange Y.s.n).filterMap fun j => (pads j).map fun v => .on "freshet/column" (· = k[j.val]!) ([], v))
/-- The root of a parcel from the corrupt dealer i to party l. -/
def rootOf (T : Y.Table) (κ : Fin Y.U) (i l : Party Y) (t : Notes Y) (pc : Bytes) : Dig :=
  let h := parcelHolding g t.sid i l pc t.seeds[i.val]!; T (.root κ i l (T (.salt κ i l)) h.1 h.2)
/-- A dealing of the corrupt dealer i: the digest of the parcel, and the weights. -/
def corruptMark (T : Y.Table) (κ : Fin Y.U) (i l : Party Y) (t : Notes Y) (key front pc : Bytes) : Mark :=
  (Mark.on "freshet/parcel" (· = key ++ pc) (.ofFn (rootOf g T κ i l t pc), [])).or (weightMark (T (.weights κ i (T (headerPoint g κ i front)))))
/-- The key vectors that the openings give. -/
def keyVectors (O : Oracles) (x : Prepare.Opened) (ops : Bytes) (k : Fin Y.K) : Vec 6 Fq :=
  x.plan.sums[k.val]! - ∑ j ∈ Finset.range (Y.s.f + 1), let i := x.plan.makers[j]!
    (commit O x.session.sid i x.sorted[i - 1]!.keys[k.val]! (cut ops (51 * (k.val * (Y.s.f + 1) + j)) 51)).2

/-! ## The game -/

/-- The adversary calls a table, asks for the digest of a parcel of a corrupt dealer, names the list, sends a request, has an identity key sign
a string that the sessions do not reserve, or calls G on a seed, secret, key or salt that it names. -/
inductive Move (Y : Setting)
  | point (z : Point Y.G) | parcel (κ : Fin Y.U) (i l : Party Y) (pc : Bytes) | enrol (keys : Slice U8)
  | ask (κ : Fin Y.U) (l : Party Y) (c : Ask) | sign (i : Party Y) (m : Bytes) | guess (x : Bytes)
abbrev Said := Option (Except Spec.Abort (List Bytes))
/-- What the model shows of a dealing, and the secrets and streams of the corrupt receivers. -/
abbrev More (Y : Setting) := Option (DealOut Y.G × (Party Y → Bytes × Vals))
abbrev Move.Reply : Move Y → Type
  | .point z => Option z.Ans | .parcel .. => Option Dig | .enrol _ => Said
  | .ask .. => Said × More Y | .sign .. => Option Bytes | .guess _ => Unit
/-- The adversary calls no coins, and the salt of a link only if one end is corrupt. -/
def Callable : Point Y.G → Prop | .coins .. => False | .salt _ i l => i ∈ Y.C ∨ l ∈ Y.C | _ => True
/-- A mark for each salt, by session, dealer, receiver and lot. -/
abbrev Salts (Y : Setting) := Fin Y.U → Party Y → Party Y → Lot Y → Prop
/-- The group, the processes, their notes, the streams and pads that honest parties share, the secrets of links, the guesses, the bodies of vouches, the
finalize votes with their keys, the messages on which each party sent a notarize vote (false) or a finalize vote (true) in a session, the places at which
it noted a plain vote, marks that a finalize vote came on too few notarize votes, that all links held and that a call did not return, the salts that were
shown, and marks that a guess named a hidden value and that a dealer sent to a false key. -/
structure State (Y : Setting) where
  (group : Option shape.Group) (hall : Hall Y Proc) (notes : Fin Y.U → Party Y → Notes Y)
  (streams pads : Fin Y.U → Party Y → Party Y → Vals) (secrets tried : List Bytes) (vouched : List Bytes)
  (finals : List (Party Y × Bytes × Bytes)) (votes : List (Fin Y.U × Party Y × Bool × Bytes)) (plains : List (Fin Y.U × Party Y × Bool × ℕ))
  (fooled : Prop) (sound broke : Prop) (shown : Salts Y) (found misled : Prop)
/-- Fewer than N - 2f honest parties sent a vote of this kind on M in session κ. -/
def State.Few (s : State Y) (κ : Fin Y.U) (final : Bool) (M : Bytes) : Prop :=
  (Finset.univ.filter fun i => i ∉ Y.C ∧ (κ, i, final, M) ∈ s.votes).card < Y.s.n - 2 * Y.s.f
/-- In one view of a session, a party sent votes of one kind on different messages, or on a message and plain. Two finalize votes on one message under
different notarizations are no such pair. -/
def State.Twice (s : State Y) : Prop := ∃ κ i final M, (κ, i, final, M) ∈ s.votes ∧
  ((κ, i, final, Y.view M) ∈ s.plains ∨ ∃ M' ≠ M, (κ, i, final, M') ∈ s.votes ∧ Y.view M' = Y.view M)
/-- The message repeats the note of a session. -/
def Noted (Y : Setting) (M : Bytes) : Prop := ∃ κ v, ((shapeOf (Y.sh κ)).terms []).viewOf M = .ok v
/-- The string is a join of party i, or a notarize vote or vouch under the note of a session. -/
def Reserved (i : Party Y) (x : Bytes) : Prop := ∃ body, x = Nilas.formatted [] (Members.message ⟨.ofFn Y.frame, [], []⟩ (i + 1) body) ∧
  (body.head? = some 15 ∨ body.head? = some 12 ∧ Noted Y (body.drop 97) ∨
    body.head? = some 13 ∧ ∃ κ, let n := (shapeOf (Y.sh κ)).note; le 1 n.length ++ n <+: body.drop 129)
abbrev Pairs (Y : Setting) := Party Y → Bytes × Y.SK
abbrev Play := Prog Empty fun _ => Unit
variable (T : Y.Table) (a : Rho × Mat) (k : Pairs Y)
/-- The streams of dealer l: its points at the stream parties, and fresh values elsewhere. -/
def streamsOf (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) (m : Party Y) : Vals :=
  if g.Streams (l + 1) (m + 1) then pointsOf T κ l m else .ofFn (R.stream m)
/-- The marks of a dealer. -/
def dealerMark (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) (x : Joined) (req : Bytes) : Mark :=
  let sid := x.session.sid; let secret := secretsOf g x req R
  .any (.on "freshet/dealer" (List.ofFn R.seed <+: ·) (.ofFn R.coins, freshOf T κ l) :: weightMark (T (.weights κ l (outOf T a.2 κ l).hd)) ::
    (List.finRange Y.lots).flatMap (fun b : Lot Y =>
      [.on "freshet/cover" (· = sid ++ lotName (l + 1) b ++ cut (.ofFn (drawOf T κ l b).1) (Y.reads b) 48)
          (zeros 64 ++ padBytes (padOf T κ l b).2.2, []),
        .on "freshet/listed" (· = sid ++ lotName (l + 1) b ++ seedBytes (.ofFn (coinsOf T κ l).master.1)) (.ofFn (R.hide b), [])]) ++
    (List.finRange Y.s.n).flatMap fun m => streamMark sid (secret m) l m (streamsOf g T κ l R m) ::
      if m ∈ Y.C then [] else [Link.leaves ⟨sid, [], [], secret m, R.grain m, R.leaf m⟩ l m])
/-- The oracles of a call of party l in session κ. -/
def oraclesFor (s : State Y) (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) (x : Local) (c : Ask) : Oracles :=
  let t := s.notes κ l; let O own pd := tabled a T κ t.sid own pd
  match x, c with
  | .joined x, .deal req => O [] 0 (dealerMark g T a κ l R x (bytes req.val))
  | .dealt x, .take i front pc => O [] 0 (match partyAt Y i.val with
    | some j => if j ∈ Y.C then corruptMark g T κ j l t (cut x.keys (64 * j.val) 64) (bytes front.val) (bytes pc.val) else
        ((s.notes κ j).links l).elim (fun _ _ => none) fun e => .any
          [streamMark e.sid e.secret j l (s.streams κ j l), e.leaves j l, weightMark (T (.weights κ j (outOf T a.2 κ j).hd))]
    | none => fun _ _ => none)
  | .echoed x, _ => O [] 0 (padMark x.held.links.out fun j => if j ∈ Y.C then none else some (.ofFn (R.pad j)))
  | .spared _, _ => O [] 0 (.any ((List.finRange Y.s.n).filterMap fun j => ((s.notes κ j).links l).map (·.leaves j l)))
  | .opened x, .vouch req _ => O [] (t.plan.elim 0 fun π => T (.tab κ π (keyVectors (O [] 0 fun _ _ => none) x (bytes req.val))))
      (padMark x.links.back fun j => if j ∈ Y.C then none else some (s.pads κ j l))
  | .voter _ h, _ => O (cut h.bytes 65 32) 0 fun _ _ => none
  | _, _ => based Y a
/-- What the model's party keeps of the dealing that a call makes or takes. -/
def gotOf (out : Party Y → Got Y) (κ : Fin Y.U) (l : Party Y) : Ask → Got Y
  | .take i front _ => ((partyAt Y i.val).map fun j => if j ∈ Y.C then
      ((T (headerPoint g κ j (bytes front.val)), scoresIn g i.val (bytes front.val)), digestsIn ((bytes front.val).drop (g.headerLen + 7219)))
      else out j).getD 0
  | _ => out l
def DealOut.got (o : DealOut Y.G) : Got Y := ((o.hd, o.scores), o.cm)
/-- The secrets of a dealing: secret and keys of each link to an honest party, each behind the names of its link. -/
def newSecrets (l : Party Y) (t : Notes Y) : List Bytes := ((List.finRange Y.s.n).filter (· ∉ Y.C)).flatMap fun m => ((t.links m).map fun e =>
  [pair e.sid (l + 1) (m + 1) ++ e.secret, link Y.O e.sid (l + 1) (m + 1) e.secret, sieve Y.O e.sid (l + 1) (m + 1) e.secret]).getD []
/-- The salts that party l shows in session κ, for the spares of the listed dealers. -/
def Shows (κ : Fin Y.U) (l : Party Y) (x : Spared) (dealers : Bytes) : Salts Y := fun κ' j m b =>
  κ' = κ ∧ m = l ∧ j.val + 1 ∈ numbers dealers ∧ b.val ∈ x.sorted[j.val]!.spare
/-- The string is the seed of a dealing, or a salt between honest parties that was not shown, behind the names of its link. -/
def Hidden (N : Fin Y.U → Party Y → Notes Y) (shown : Salts Y) (x : Bytes) : Prop := ∃ κ i, (∃ d ∈ (N κ i).seed, x = .ofFn d) ∨
  ∃ m ∉ Y.C, ∃ e ∈ (N κ i).links m, ∃ b, ¬ shown κ i m b ∧ x = pair e.sid (i + 1) (m + 1) ++ .ofFn (e.grain b)
/-- A waiting process that is sent to a taken place would not join under the name of that session. -/
def Alone (s : State Y) (κ : Fin Y.U) (l : Party Y) : Ask → Prop
  | .join h lives => (s.hall.proc κ l).read ≠ .idle → ∀ e ∈ s.hall.pool[h]?, e.1 = l → ∀ x, e.2.read = .greeted x →
      cut (bytes lives.val) (64 * l.val) 64 = x.life → s.hall.names κ ≠ some (sessionId Y.O x.group (bytes lives.val) (shapeOf (Y.sh κ)))
  | _ => True
/-- The reply goes out, with the signature of the identity key if it asks for one. -/
def signed {Q : Type} {V : Q → Type} (sign : Bytes → Prog Q V Bytes) : Told → Prog Q V Said
  | some (.ok (r, some m)) => (fun σ => some (.ok (r ++ [σ]))) <$> sign m
  | r => pure (r.map (·.map (·.1)))
/-- No honest party of another session holds a table with these bytes. -/
def Sole (s : State Y) (κ : Fin Y.U) (τ : Table) : Prop := ∀ κ' ≠ κ, ∀ j τ' h, (s.hall.proc κ' j).read = .voter τ' h → τ'.bytes ≠ τ.bytes
/-- What the game does once a call has taken the process p to p' with the reply r. -/
def closes (s : State Y) (κ : Fin Y.U) (l : Party Y) (c : Ask) (R : Fresh Y) (p p' : Proc) (r : Told) :
    Play ((Move.ask κ l c).Reply × State Y) :=
  let reply := ((r.bind (·.toOption)).map (·.1)).getD []
  let t := (s.notes κ l).after g l R (gotOf g T (fun j => DealOut.got (outOf T a.2 κ j)) κ l c) p.read c p'.read reply
  let N := update (s.notes κ) l t
  let s₁ : State Y := { s with
    hall := s.hall.leave Proc.read .gone κ l p' c, notes := update s.notes κ N
    sound := s.sound ∧ Genuine g (s.notes κ) l p.read c ∧ Apart N ∧ Alone s κ l c }
  let (more, s₂) : More Y × State Y := match p.read, c, p'.read, r with
    | .joined x, .deal req, .dealt _, _ => let secret := secretsOf g x (bytes req.val) R
      (some (outOf T a.2 κ l, fun m => if m ∈ Y.C then (secret m, streamsOf g T κ l R m) else ([], [])), { s₁ with
        streams := update s.streams κ (update (s.streams κ) l (streamsOf g T κ l R)), secrets := newSecrets l t ++ s.secrets
        misled := s.misled ∨ ¬ TrueKeys g (s.notes κ) l x (bytes req.val)
        sound := s₁.sound ∧ Unmet g s.notes l x (bytes req.val) ∧
          (∀ y ∈ newSecrets l t, y ∉ s.tried) ∧ ∀ m : Party Y, pair t.sid (l + 1) (m + 1) ++ secret m ∉ s.tried
        found := s.found ∨ ∃ y ∈ s.tried, Hidden s₁.notes s.shown y })
    | .spared x, .show dealers, _, some (.ok _) => (none, { s₁ with shown := s.shown ⊔ Shows κ l x (bytes dealers.val) })
    | .echoed _, _, .spared _, _ => (none, { s₁ with pads := update s.pads κ (update (s.pads κ) l fun j => .ofFn (R.pad j)) })
    | .opened _, _, .voter τ _, _ => (none, { s₁ with vouched := (τ.tab ++ τ.terms.bytes) :: s.vouched, sound := s₁.sound ∧ Sole s κ τ })
    | .voter τ _, .finalize M _, _, some (.ok _) => (none, { s₁ with
        finals := (l, τ.terms.keyFor (Y.view (bytes M.val)), bytes M.val) :: s.finals
        votes := (κ, l, true, bytes M.val) :: s.votes, fooled := s.fooled ∨ s.Few κ false (bytes M.val) })
    | .voter .., .notarize M, _, some (.ok _) => (none, { s₁ with votes := (κ, l, false, bytes M.val) :: s.votes })
    | .voter τ _, .pass final view, _, some (.ok _) =>
      (none, { s₁ with plains := (τ.terms.place view.val).toOption.toList.map (κ, l, final, ·) ++ s.plains })
    | _, _, _, _ => (none, s₁)
  if ¬ s.hall.Admits κ c p'.read then
    pure ((none, none), { s with sound := s.sound ∧ ∀ κ', s.hall.names κ' = some t.sid → shapeOf (Y.sh κ') = shapeOf (Y.sh κ) })
  else (fun y => ((y, more), s₂)) <$> signed (fun m => sample (Y.sign (k l).2 m)) r
/-- The group that a Rust group holds. -/
def groupOf (Y : Setting) (a : Rho × Mat) (grp : shape.Group) : Group := Y.group (membersOf grp.members) a
def host : (x : Move Y) → State Y → Play (x.Reply × State Y)
  | .point z, s => pure (if Callable z then some (T z) else none, s)
  | .parcel κ i l pc, s => pure (s.group.bind fun grp => if i ∈ Y.C ∧ l ∉ Y.C ∧ (s.notes κ l).seeds ≠ [] then
      some (rootOf (groupOf Y a grp) T κ i l (s.notes κ l) pc) else none, s)
  | .enrol keys, s => pure <| if s.group = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = (k i).1 then
      letI := Y.X (based Y a)
      match value (setting.Setting.new ⟨.ofNat _ Y.s.n⟩ >>= fun
        | .Ok x => members.Members.new x (arr 61#usize Y.frame) keys >>= fun
          | .Ok m => .Ok <$> shape.Group.new x m Y.domain
          | .Err e => ok (.Err e)
        | .Err e => ok (.Err e) : Result (core.result.Result shape.Group freshet.Abort)) with
      | some (.Ok grp) => (some (.ok []), { s with group := some grp })
      | some (.Err e) => (some (.error e), s)
      | none => (none, { s with broke := True })
    else (none, s)
  | .sign i m, s => if i ∉ Y.C ∧ ¬ Reserved i m then (fun σ => (some σ, s)) <$> sample (Y.sign (k i).2 m) else pure (none, s)
  | .guess x, s => pure ((), { s with sound := s.sound ∧ x ∉ s.secrets, tried := x :: s.tried, found := s.found ∨ Hidden s.notes s.shown x })
  | .ask κ l c, s => match s.group with
    | some grp => if l ∈ Y.C ∨ ¬ c.Fits then pure ((none, none), s) else do
      let R ← sample (Fresh.law Y)
      let p := s.hall.enter Proc.read .idle .gone κ l c; let g := groupOf Y a grp
      (value (@run (Y.X (oraclesFor g T a s κ l R p.read c)) grp (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p c)).elim
        (pure ((none, none), { s with broke := True })) fun y => closes g T a k s κ l c R p y.1 y.2
    | none => pure ((none, none), s)

/-- The model's form of Verify under the empty context, on the table H. -/
def Accepts (pk M σ : Bytes) : Prop := σ.length = 3309 ∧ (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧
  Common.fixed (fun x => (T (.h x) : Out)) (accepts call 55 (keyOf (based Y a).mat pk) (Nilas.formatted [] M) (sigOf σ)) = PMF.pure True
/-- A call did not return, a finalize vote came on too few notarize votes, a party voted twice, a guess named a hidden value, or a dealer sent its dealing
to a key that its honest receiver did not make for it in this session. Or a card passes under the note of a session, and no honest party vouched for it, or
the finalization passes although fewer than N - 2f honest parties sent a finalize vote on the message under its key. -/
def Forged (o : Code.Output) (s : State Y) : Prop := (s.broke ∨ s.fooled ∨ s.Twice ∨ s.found ∨ s.misled) ∨ Short o.card.val ∧ ∃ grp ∈ s.group,
  match value (@card.Carded.check (Y.X (based Y a)) grp.setting grp.members o.count o.card) with
  | none => True
  | some (.Err _) => False
  | some (.Ok c) => let c := cardedOf c; let M := bytes o.M.val
    (∃ κ, c.terms.note = (shapeOf (Y.sh κ)).note) ∧ (c.tab ++ c.terms.bytes ∉ s.vouched ∨ c.Takes (Accepts T a) M (bytes o.fin.val) ∧
      (Finset.univ.filter fun i => i ∉ Y.C ∧ (i, c.terms.keyFor (Y.view M), M) ∈ s.finals).card < Y.s.n - 2 * Y.s.f)
/-- The adversary starts from the seed, the matrix and the public identity keys. -/
abbrev Adversary (Y : Setting) := (Rho × Mat) × (Party Y → Bytes) → Prog (Move Y) Move.Reply Code.Output
def State.start : State Y :=
  ⟨none, ⟨fun _ _ => .idle, [], fun _ => none⟩, fun _ _ => .empty, fun _ _ _ => [], fun _ _ _ => [], [], [], [], [], [], [], False, True, False, ⊥, False, False⟩
/-- The end of a run: whether it is a win, and whether all links held. -/
def game (A : Adversary Y) : Play (Prop × Prop) := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.s.n fun _ => sample Y.keygen
  let r ← (A (a, fun i => (k i).1)).serve (host T a k) .start
  pure (Forged T a r.1 r.2, r.2.sound)
/-- The chance of an event, over tables drawn whole from the laws of the model. -/
def chance (A : Adversary Y) (E : Prop × Prop → Prop) : ENNReal :=
  letI : ∀ z : Point Y.G, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ T, Common.fixed (fun _ => ()) (E <$> game T A) True ∂Measure.infinitePi fun z => (Point.law z).toMeasure

end Refine.Freshet.Whole
