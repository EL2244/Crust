import Aggregate.Flat.Statement.DigestGames
import Aggregate.Flat3.Proof.Fields
import Aggregate.Flat3.Statement.Game
import Aggregate.Outer.Proof.PinnedReading.Run
import Aggregate.Registered.Statement.Keyed
import Aggregate.Registered.Statement.Rounds
import Aggregate.Registered.Statement.Systems
open Aggregate.Flat3 Aggregate.Iop.Chains Aggregate.Iop.MessageClaim Aggregate.Iop.WordReading

/-!
# Flat Moraine on registered keys

A list of up to 16,384 keys is registered once: tree 0 holds the values of its key columns, and an identifier names the
tree. A proof shows that the signers of a bitmap signed one message `M'` of at most 207 bytes, and that the digits of
their signatures open a shown digest. It opens tree 0 at random positions. The verifier below registers the list itself
(2^24 calls and 9.1 GB of rows, for lists of each size), and then runs a check that gets the identifier and the header
and no key. So the bounds hold for an identifier that the verifier derived, and say nothing of one from another party.
To read the bounds one needs `Claim`, `Holds`, `verify`, the two forms, `Aggregate.Statement`, and for the streams
`Aggregate.Statement.Streams` with the source `Ring.source`.

EUF-CMA is the game of hedged `Sign_internal` and `Verify_internal` on all strings `M'`. The bound `b` limits the loops
of honest parties, and the verifier's loops have no bound. SHAKE is a fixed function. The bounds by the digest hold at
all sizes. They also take ring-LWE of degree 4,096 modulo 2^41 - 1,318,911, with a CBD_8 secret and CBD_128 errors, and
the chance of a wide trapdoor. As written, their testers and forgers draw all 2^64 streams and ring-LWE gives 2^64
samples; `OnDemand` is the form with counted reads, for classical adversaries. `Registered.Readers` is another bound, for
quantum adversaries with counted reads: it names its reductions, takes ring-LWE with samples in superposition, and its
header prices the database and the keyed functions, which pass the cost of an attack at large counts. A forger by
extraction, and each tester where the error is paid once, decodes one list: under 2^106 gates at 2^15 gates a product,
with up to 2^52 bits of memory at unit cost and fewer than 4,096 tests of the relation, which are not priced
(`Decode.Written`). Each reduction registers the list as well.

The suite `three` aims at category 3: rounds err with 2^-203 and hash values have 384 bits, so the proof's error is
2^-75 after 2^128 classical calls and 2^-1 after 2^192. The suite `one` aims at category 1: rounds err with 2^-142 and
hash values have 256 bits, so it is 2^-78 after 2^64 calls and passes 2^-1 at 2^128. These figures hold where the error
is paid once. Where it is paid for each of the `U` honest keys, which have no cap, they grow by `U`: at `U = 2^14`,
2^-61 and 2^-64 classically, and the quantum error reaches 1 at `U = 8,192` and `q = d = 2^64` (suite `one`), or `U =
1,024` and `q = d = 2^96` (`three`).

The oracle stands for framed SHA-512 and is independent of SHAKE and of the streams. All blocks of one output count as
one call. The calls of honest provers count among the adversary's, and so do the 2^24 calls of each honest registration.
Each key's pair of polynomials is read from a table of streams, which stands for the hash that gives them. A key whose
stream is short (a chance of at most 2^-214, `Ring.ShortStmt`) is registered as absent and cannot sign. The statement is
given in parsed form, sums over tables are written whole, and the code also bounds ExpandA. That valid signatures of
keys with pairs give an accepted proof is `Served`. Its prover is shown to exist and is not tied to the code's. A
build of the code on SHA-512 accepts honest proofs, and a transcription of the rounds agrees with it on
their values, without hash calls or paths. In Lean, twelve logged runs, at 12 of the 20 bytes, fix the counts of words
and the depths and widths of trees, and not the length of a proof. `OnHash` and the code need SampleInBall to end within
264 bytes, and within 136 bytes for messages of 72 bytes or more (a valid signature misses this with chance 2^-140). Two
honest keys among 16,384 share a 64-bit address with chance 2^-37, and then cannot sign one aggregate.
-/

noncomputable section
namespace Aggregate.Registered
export Aggregate.Flat3 (playOn)
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Flat Digest.Family Aggregate.Form
open Aggregate.Flat3 (Frame Plan Reader Act Calls Val Srt nine five starts cv dig refuse need absorb hint recv draws climb andThen tabOf numsOf)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut wordsOf)
open Fips204 (real Bound expandA ml65 pkDecode verifyInternal)

/-! ## Statements -/

/-- The keys, the indices of the signers, the message and the words of the digest. -/
structure Claim where
  keys : List Bytes
  signers : Finset ℕ
  message : Bytes
  ct : List Word

/-- The dropped bits of each half of a digest, the words of a digest, and coefficient `v` of half `h` in ciphertext `i`. -/
def dropped (n : ℕ) (rounded : Bool) (h : Fin 2) : ℕ :=
  if rounded then (if n ≤ 10 then ![19, 33] else if n ≤ 12 then ![17, 30] else ![19, 32]) h else 0
@[inherit_doc dropped]
def digestWords (n : ℕ) (rounded : Bool) : ℕ := 64 * 2 ^ (cutOf n).lc * (82 - dropped n rounded 0 - dropped n rounded 1)
@[inherit_doc dropped]
def shownOf (n : ℕ) (rounded : Bool) (ct : List Word) (i : ℕ) (h : Fin 2) (v : ℕ) : ZMod p :=
  let k (h : Fin 2) := 41 - dropped n rounded h
  (Nat.ofDigits (2 ^ 64) (ct.map Fin.val) / 2 ^ ((k 0 + k 1) * (v + 4096 * i) + k 0 * h) % 2 ^ k h * 2 ^ (41 - k h) : ℕ)
/-- The ring members for up to 1,024, 4,096 and 16,384 keys. They share ring, step, secret and errors (`Members`). -/
abbrev member (k : Fin 3) : Params :=
  { flatRing with
    cols := ![1, 1, 2] k, bound := fun _ _ u => ![127, if u.val % 16 = 15 then 7 else 127, 15] k,
    ρ := ![524383, 131191, 524295] k, ρ' := ![8589934687, 1073741947, 4294967295] k, limit := ![1024, 4096, 16384] k }
/-- The three members as one scheme on one table. A digest and its digits name their member. -/
def sized : DigestScheme Addr :=
  { streamed with
    Value := (k : Fin 3) × Value (member k)
    Digits := (k : Fin 3) × Digits (member k)
    limit := 16384
    Opens := fun M s D X => #s ≤ (member D.1).limit ∧
      ∃ Y, (∀ α ∈ s, X α = ⟨D.1, Y α⟩) ∧ (Streams.digest (p := member D.1) Ring.source Addr).Opens M s D.2 Y
    decode := fun K T s D => ⟨D.1, (Streams.digest (p := member D.1) Ring.source Addr).decode K T s D.2⟩ }
/-- The digits of a slot's last words `L` in a member, and a member's digits as digits of seven places. -/
def digitsAt (k : Fin 3) (L : ℕ → BitVec 64) : Digits (member k) :=
  .of fun _ g => .of fun v => (cutOf (10 + 2 * k)).digit L (v % 16 + 16 * g) (v / 16)
@[inherit_doc digitsAt]
def inSevens (X : sized.Digits) : Digits flatRing := .of fun _ _ => .of fun v =>
  let bd := (cutOf (10 + 2 * X.1)).bd
  ∑ e ∈ range 7, let t := 7 * (v % 16) + e
    if h : t < 108 ∧ t / bd / 16 < (member X.1).cols then
      2 ^ e * (X.2 0 ⟨t / bd / 16, h.2⟩ (.ofNat _ (16 * (v / 16) + t / bd % 16)) / 2 ^ (t % bd) % 2) else 0
/-- What the rounds read of a statement. -/
def pubOf (y : Sys × Bool) (s : ℕ) (posn : ℕ → ℕ) (ct : List Word) : Pub :=
  ⟨y.1.n, y.1.r, y.1.top, y.1.tq, s, y.2, fun j => if j < s then posn j else 0, shownOf y.1.n y.2 ct⟩

/-- Bit `k` of the row at position `x`: 148 values modulo `q` in 23 bits each, then 128 values modulo `p` in 41 bits. -/
def Keys.bit (L : Keys) (n x k : ℕ) : Bool :=
  if k < 3404 then (∑ z ∈ range (2 ^ (n + 6)), L.row (z / 64) (k / 23 / 4) (64 * (k / 23 % 4) + z % 64) *
    pointQ x ^ z).val.testBit (k % 23)
  else let c := (k - 3404) / 41
    k < 8652 && (∑ z ∈ range (2 ^ (n + 6)), L.mat (if c < 64 then 0 else 1) (z / 64) (64 * (c % 64) + z % 64) *
      pointP x ^ z).val.testBit ((k - 3404) % 41)
/-- The row at position `x`. The last 8,192 rows are zero. -/
def Keys.leaf (L : Keys) (n x : ℕ) : List Word := (List.range 136).map fun j =>
  .ofNat _ (∑ b ∈ range 64, if x < 8192 * 1023 ∧ L.bit n x (64 * j + b) then 2 ^ b else 0)

/-- What the streams give: the pair of each address, or nothing if its stream is short. -/
abbrev Pairs : Type := Addr → Option (KeyMatrix flatRing)

namespace Claim
variable (x : Claim)
/-- The key of index `i`, the index of signer `j`, and the place of index `i` among the signers. -/
def key (i : ℕ) : Bytes := x.keys.getD i []
@[inherit_doc key]
def index (j : ℕ) : ℕ := (x.signers.sort (· ≤ ·)).getD j 0
@[inherit_doc key]
def rank (i : ℕ) : ℕ := #{i' ∈ x.signers | i' < i}
/-- log2 of the count of indices, and whether slots are left for what rounding drops. -/
def n : ℕ := ([6, 8, 10, 12].find? fun n => x.keys.length ≤ 2 ^ n).getD 14
@[inherit_doc n]
def rounded : Bool := #x.signers + (cutOf x.n).es ≤ 2 ^ x.n
/-- The tests on sizes and addresses, and that ExpandA ends on each key. The relation holds them, so `Extracts` says that
an accepted claim meets them. -/
def Sized : Prop := x.keys.length ≤ 2 ^ 14 ∧ x.signers.Nonempty ∧ x.signers ⊆ range x.keys.length ∧
  x.message.length ≤ 207 ∧ x.ct.length = digestWords x.n x.rounded ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
  ∀ pk ∈ x.keys, pk.length = 1952 ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome
/-- Index `i` holds a key that has a pair. The other indices are absent. -/
def Present (T : Pairs) (i : ℕ) : Prop := i < x.keys.length ∧ (T (addr (x.key i))).isSome
/-- The registered rows: the matrix, the transforms of `-2^13 t1` and of the nibbles of the key's hash, and the pair of
the digest. An absent index has zero rows and nibbles that no slot holds (`Absent`). -/
def listed (T : Pairs) : Keys where
  row i c u := let pk := pkDecode ml65 (x.key i)
    if x.Present T i then
      if h : c < 30 ∧ u < 256 then Built.expand pk.1 ⟨c / 5, by omega⟩ ⟨c % 5, by omega⟩ ⟨u, h.2⟩
      else if h : c - 30 < 6 then -transform (fun v => if h' : v < 256 then 2 ^ 13 * pk.2[c - 30][v] else 0) u
      else transform (fun v => if v < 128 then (((real.h (x.key i) 64).getD (v / 2) 0).val >>> (4 * (v % 2)) % 16 : ℕ) else 0) u
    else if c = 36 then transform (fun v => if v < 128 then 16 else 0) u else 0
  mat h i t := if i < x.keys.length then (T (addr (x.key i))).getD 0 (Flat.half h) 0 (.ofNat _ t) else 0
/-- The header of the list, around the words of its name and root. The label of an index is the least index with its
address, and the labels are sent if one of them is not its own index. -/
def header (named : List Word) : List Word :=
  let label (i : ℕ) := sInf {j | addr (x.key j) = addr (x.key i)}
  if ∀ i < x.keys.length, label i = i then .ofNat _ x.keys.length :: named
  else .ofNat _ (x.keys.length + 2 ^ 32) :: named ++ (List.range ((x.n * x.keys.length + 63) / 64)).map fun a =>
    .ofNat _ ((∑ i ∈ range x.keys.length, label i * 2 ^ (x.n * i)) / 2 ^ (64 * a))
/-- The words that open the transcript. -/
def known (named : List Word) : List Word :=
  .ofNat _ x.keys.length :: (List.range ((x.keys.length + 63) / 64)).map (fun a =>
    .ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ x.signers then 2 ^ b else 0)) ++ .ofNat _ #x.signers ::
    (named ++ ((List.range 27).map (fun i => (sw x.message i).toFin) ++ x.ct))
/-- The member for the size of the list, and the digest. -/
def size : Fin 3 := if x.n ≤ 10 then 0 else if x.n ≤ 12 then 1 else 2
@[inherit_doc size]
def value : Value (member x.size) :=
  .of fun t g => .of fun v => shownOf x.n x.rounded x.ct g (t.elim (fun _ => 0) fun _ => 1) v
/-- The digits in the words `L i` unpack to signatures that the standard's verifier accepts, and they open the digest up
to the allowed remainders, rounded or not. Each signer has a pair. -/
def Holds (T : Pairs) (L : ℕ → ℕ → BitVec 64) : Prop :=
  (∀ i ∈ x.signers, ∃ b, verifyInternal ml65 real b (x.key i) x.message
    (Flat.unpack (x.key i) x.message (digitsOf (L i))) = some true) ∧
  Digest.Family.Opens (member x.size) (fun i => (T (addr (x.key i))).getD 0) x.signers x.value
    (fun i => digitsAt x.size (L i)) ∧ ∀ i ∈ x.signers, x.Present T i
/-- The pairs that an accepted proof asserts. -/
def pairs : List (Bytes × Bytes) := (x.signers.sort (· ≤ ·)).map fun i => (x.key i, x.message)
/-- The addresses of the list and of the signers, and the pairs at these addresses alone. -/
def places : List Addr := (x.keys ++ (x.signers.sort (· ≤ ·)).map x.key).map addr
@[inherit_doc places]
def only (T : Pairs) : Pairs := fun α => if α ∈ x.places then T α else none
end Claim

/-! ## The check -/

variable {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)]

/-- The trees are 0, 1 and 2, and the levels of the opening from 16 on. Rows are words. -/
abbrev frame : Flat3.Frame where
  hw := c.hw
  small := Fact.out
  Row := ℕ → Word
  tree i := .ofNat _ (if i < 3 then i else 13 + i)
  apart _ _ h := by have := congrArg Fin.val h; simp only [Fin.val_ofNat] at this; split_ifs at this <;> omega
  row _ r j := r.getD j 0
/-- A check that reads each opened row through `f`. -/
def through {R R' S : Type} (f : ℕ → R → R') : Iop R' S → Iop R S
  | .done o => .done o
  | .send M k => .send M fun m => through f (k m)
  | .commit i M k => .commit i M fun m => through f (k m)
  | .chal C μ k => .chal C μ fun x => through f (k x)
  | .read i t xs k => .read i t xs fun rows => through f (k fun h => f i (rows h))
/-- Both tables hold words, and the levels hold elements. -/
def Coins.row (i : ℕ) (r : ℕ → Word) (j : ℕ) : E :=
  if i < 3 then algebraMap K E (Fields.word (r j)) else c.limbs fun k => r (c.d * j + k)

/-- What the rounds hand on when the link is absorbed: both samples and the three claims of the trees. -/
structure Carried (E : Type) where
  (p₁ p₂ : ℕ → E)
  (v₁ v₂ : E)
  link : Inner.Link E × OnEntries E × OnEntries E
variable (y : Sys) (P : Pub)
/-- The nonce of the first draws over the prime fields. -/
def Coins.nonce : Option ℕ := if c.g₂ = 0 then none else some c.g₂
/-- The rounds up to the link: the sample of the slots, the rounds on them, the second table with its sample, the
queries to the keys, the rounds on the folds, and the product trees. -/
def front : Iop (ℕ → Word) (Carried E) :=
  .after (Iop.draw (Fin (P.n + 13) → E) fun p₁ => .send E fun v₁ =>
    (P.first nine five c.nonce).map fun o => (p₁, v₁, o)) fun a => .commit 2 Unit fun _ =>
  .after (Iop.draw (Fin (P.n + 6 + 3) → E) fun p₂ => .send E fun v₂ =>
    ground y.gr (P.Query nine five) fun d => .ret (p₂, v₂, d)) fun b =>
  .read 0 P.tq (fun i => position (b.2.2.1 i)) fun rows =>
  .after ((P.second nine five a.2.2 b.2.2 fun i j => rows i j).bind fun u =>
    (P.rows nine five u).trees (P.top - c.less)) fun l => .done (some ⟨Inner.point a.1, Inner.point b.1, a.2.1, b.2.1, l⟩)
/-- The zerocheck on the words `w` of the message, and the opening. -/
def back (w : ℕ → BitVec 64) (a : Carried E) : Iop (ℕ → Word) Unit :=
  .after (boolean c.Y P.n P.s y.lo w a.link.1 a.p₁ a.v₁) fun o =>
    through c.row (y.opening P.slots o a.p₂ a.v₂ a.link.2.1 a.link.2.2)
/-- Both parts. -/
def listing (w : ℕ → BitVec 64) : Iop (ℕ → Word) Unit := andThen (front c y P) (back c y P w)
/-- The steps and grinding values of both parts, and the trees. -/
def early : List Step := .draw (Decode.pi (P.n + 13) c.el) :: .msg c.el :: P.firstSteps nine five c.nonce
@[inherit_doc early]
def frontSteps : List Step := early c P ++ .msg c.root :: ([.draw (Decode.pi (P.n + 6 + 3) c.el), .msg c.el,
  .draw (Decode.word.pair (P.queryDec nine five))] ++ (P.secondSteps nine five ++ treeSteps c.el P.r (P.e - 4)))
@[inherit_doc early]
def frontGrinds : List ℕ := 0 :: c.g₂ :: List.replicate (WordReading.rounds (early c P) - 2) 0 ++ 0 :: y.gr ::
  List.replicate (P.n + 6) 0 ++ (P.top - c.less) :: List.replicate (WordReading.rounds (treeSteps c.el P.r (P.e - 4)) - 1) 0
@[inherit_doc early]
def backSteps : List Step := booleanSteps P.n c.el c.list ++ c.openSteps y
@[inherit_doc early]
def backGrinds : List ℕ := List.replicate (WordReading.rounds (booleanSteps P.n c.el c.list)) 0 ++ y.openGrinds
@[inherit_doc early]
def trees : Plan where
  trees := 3 + y.levels.length
  depth i := if i = 0 then 23 else y.treeCodes[i - 1]?.elim 0 fun d => d.n + d.rate
  width i := if i = 0 then 136 else y.width c.d P.slots i
  queries i := if i = 0 then P.tq else y.treeCodes[i - 1]?.elim 0 Open.Code.queries
  round i := if i < 2 then 0 else if i = 2 then WordReading.rounds (early c P) else
    (starts (WordReading.rounds (frontSteps c P) + WordReading.rounds (booleanSteps P.n c.el c.list) + y.lead) y.levels).getD (i - 3) 0

section
variable [F : Flat3.Frame]
/-- The digest at height `h` and index `i` of tree 0. -/
def register (rows : ℕ → List Word) : ℕ → ℕ → Calls Flat3.Dig
  | 0, i => .ask (.leaf 0 (leaf i) (cut (rows i))) fun u => .ret (dig u)
  | h + 1, i => (register rows h (2 * i)).bind fun a => (register rows h (2 * i + 1)).bind fun b =>
      .ask (.node ⟨0, .ofNat _ (h + 1), leaf i⟩ a b) fun u => .ret (dig u)
end

/-- The check after the known words, under the root `rg` of the keys: four words of salt and the root of the slots, the
rounds up to the link, whose words are absorbed, and the rest. It refuses words that are left over. -/
def run (w : ℕ → BitVec 64) (rg : Flat3.Dig (F := frame c)) : Act (F := frame c) Unit := letI := frame c; do
  let m ← recv (4 + c.hw)
  playOn (trees c y P) (fun a roots => do
      absorb (c.absorbed P.n a.link.1)
      playOn (trees c y P) (fun _ _ t => need (t.rest = []) t) (back c y P w a) (backSteps c y P) (backGrinds c y P) roots)
    (front c y P) (frontSteps c P) (frontGrinds c y P) fun i j => if i = 0 then rg j else m.getD (4 + j) 0

/-- The inputs of the hash, and the byte of a claim's system. -/
abbrev In : Type := Option ((Fin 8 → Word) ⊕ (Fin 8 → Word)) × Cell (Srt (F := frame c))
@[inherit_doc In]
def byte (x : Claim) : Cls := .ofNat _ (c.byte + x.n + if x.rounded then 0 else 32)
/-- A program whose calls carry the key `k` or the name `n`. -/
def keyed {α : Type} (k n : Fin 8 → Word) (a : Calls (F := frame c) α) : Prog (In c) (fun _ => Val) α :=
  a.via fun i => call (R := fun _ => Val) (Outer.twoKeys (T := Srt (F := frame c)) k n i)
/-- The words whose hash is the name of the list. The first word, 0 here and 1 for a header, stands for the label. -/
def Claim.hashes (x : Claim) : Words Nw := cut (0 :: x.keys.flatMap fun pk => wordsOf (real.h pk 64))
/-- What the check reads from a header with `w` words of name and root: the count of keys, and the label of index `i`. -/
def countOf (cb : List Word) : ℕ := (cb.getD 0 0).val % 2 ^ 32
@[inherit_doc countOf]
def labelOf (cb : List Word) (w n i : ℕ) : ℕ := if (cb.getD 0 0).val / 2 ^ 32 = 0 then i else
  Nat.ofDigits (2 ^ 64) ((cb.drop (1 + w)).map Fin.val) / 2 ^ (n * i) % 2 ^ n
/-- The claim as the check sees it: no key, and the count of the header. -/
def Claim.seen (x : Claim) (cb : List Word) : Claim := { x with keys := List.replicate (countOf cb) [] }
/-- The tests on the header, the bitmap, the message and the digest. Signers have distinct labels. -/
def Tests (v : Claim) (cb : List Word) : Prop := let fl := (cb.getD 0 0).val / 2 ^ 32
  v.keys.length ≤ 2 ^ 14 ∧ fl ≤ 1 ∧ cb.length = 9 + c.hw + fl * ((v.n * v.keys.length + 63) / 64) ∧ v.signers.Nonempty ∧
    v.signers ⊆ range v.keys.length ∧ v.message.length ≤ 207 ∧ v.ct.length = digestWords v.n v.rounded ∧
    Set.InjOn (labelOf cb (8 + c.hw) v.n) v.signers
/-- The check. A proof shows a header, whose hash must be the identifier. The rounds run under the name and root of that
header, with the hash of the byte and the known words as their key. -/
def checked (id : Fin 8 → Word) (v : Claim) (π : List Word × List Word) : Prog (In c) (fun _ => Val) Prop :=
  letI := frame c
  (c.systems.lookup (byte c v).val).elim (.ret False) fun y =>
  .ask (none, .keys (cut (1 :: π.1))) fun id' =>
  if Tests c v π.1 ∧ cv id' = id then
    let known := v.known ((π.1.drop 1).take (8 + c.hw))
    .ask (none, .round (byte c v) 0 0 (cut known)) fun st =>
    keyed c (cv st) (fun j => π.1.getD (1 + j) 0) ((· ≠ none) <$> run c y.1 (pubOf y #v.signers v.index v.ct)
      (sw v.message) (fun j => π.1.getD (9 + j) 0) ⟨⟨byte c v, none, 0, known⟩, π.2, fun _ _ => none, fun _ => none⟩)
  else .ret False
/-- Registration, then the check. -/
def verify (x : Pairs × Claim) (π : List Word × List Word) : Prog (In c) (fun _ => Val) Prop :=
  letI := frame c
  if x.2.keys.length ≤ 2 ^ 14 ∧ ∀ pk ∈ x.2.keys, pk.length = 1952 ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome then
  .ask (none, .keys x.2.hashes) fun name =>
  (keyed c 0 (cv name) (register ((x.2.listed x.1).leaf x.2.n) 23 0)).bind fun rg =>
  .ask (none, .keys (cut (1 :: x.2.header (List.ofFn (cv name) ++ List.ofFn rg)))) fun id =>
  checked c (cv id) (x.2.seen π.1) π
  else .ret False

/-! ## The extractor -/

/-- The slots are a witness for the rows `L`. -/
def Witness (L : Keys) (w : ℕ → BitVec 64) (z : ℕ → ℕ → BitVec 64) : Prop :=
  P.Holds L z ∧ ∀ j < P.s, ((bool8 c.Y P.s w).inSlot j).check (z j)
/-- The place after the bitmap in the first message, and the data of the rounds read from that message. -/
def past (m : Words Nw) : ℕ := 1 + ((m.at 0).val + 63) / 64
@[inherit_doc past]
def pubAt (y : Sys × Bool) (m : Words Nw) : Pub :=
  pubOf y (m.at (past m)).val (Nat.nth fun i => i < (m.at 0).val ∧ (m.at (1 + i / 64)).val.testBit (i % 64))
    ((m.1.drop (past m + 36 + c.hw)).take (digestWords y.1.n y.2))
@[inherit_doc past]
def wordsAt (m : Words Nw) (i : ℕ) : BitVec 64 := if i < 27 then .ofFin (m.at (past m + 9 + c.hw + i)) else 0
/-- How the game reads a system. A table of slots is a witness if it serves each list whose rows tree 0 holds. -/
def reader (y : Sys × Bool) : Reader (F := frame c) := letI := frame c; {
  plan m := trees c y.1 (pubAt c y m)
  steps := let P := pubOf y 0 0 []; frontSteps c P ++ backSteps c y.1 P
  check _ m := let P := pubAt c y m
    (if P.Ok then listing c y.1 P (wordsAt c m) else Iop.done none : Iop (ℕ → Word) Unit)
  kd m := past m + 1
  near m := y.1.near₁ (pubAt c y m).slots
  wit _ m rows a := ∀ L : Keys, L.Tree y.1.n (fun x j => ((rows (leaf x)).at j).val) →
    Witness c (pubAt c y m) L (wordsAt c m) (y.1.slot a)
  first := 2
  other m := past m + 9 }
@[inherit_doc reader]
def gameOf : Game (Srt (F := frame c)) := Flat3.game (F := frame c) c.κ fun b => (c.systems.lookup b.val).map (reader c)
/-- The code of the slots as a level of the list decoder. -/
def Sys.level (y : Sys) : Lv := Decode.level y.t₁.group
/-- The decoder's counts for the slots. -/
def counts : Decode.Counts := [(93402, 61, 692, 5697461), (264189, 61, 692, 16115468), (747244, 61, 692, 45581823),
  (2988990, 61, 692, 182328329), (11955964, 53, 298, 633666039), (1056765, 61, 692, 64462604),
  (4231751, 61, 692, 258136750), (8481812, 49, 392, 415608739)]
/-- The counts serve the decoder at each class, which puts one decoding under 2^106 gates, at 2^15 gates a product. -/
def Decoded : Prop := ∀ y ∈ classes3 ++ classes1, Decode.Serves (y.n + 13) y.level 106 counts
/-- The extractor reads the word under the root of the slots from the database, decodes the list of tables near that
word, and gives the last words of each signer's slot in a witness for the registered rows among them. -/
def extract (log record : In c → Option Val) (x : Pairs × Claim) (π : List Word × List Word) :
    ℕ → ℕ → BitVec 64 :=
  let known := x.2.known ((π.1.drop 1).take (8 + c.hw))
  let st := (log (none, .round (byte c x.2) 0 0 (cut known))).getD 0
  let rows := ((gameOf c).flat (record ∘ Outer.twoKeys (cv st) fun j => π.1.getD (1 + j) 0)
    (.first (byte c x.2) (cut (known ++ π.2.take (4 + c.hw))))).words 1
  (c.systems.lookup (byte c x.2).val).elim 0 fun y => let P := pubOf y #x.2.signers x.2.index x.2.ct
  let slots (W : ℕ → K) := y.1.slot fun c k => W (c * 2 ^ y.1.first.n + k)
  let W := Decode.decode (y.1.n + 13) y.1.level 106 counts
    (fun W => Witness c P (x.2.listed x.1) (sw x.2.message) (slots W))
    fun r j => if j < y.1.cols P.slots then tabOf rows r j else 0
  fun i => Decode.blk (slots W (x.2.rank i))

instance : Fintype (Cell (Srt (F := frame c))) := @Fintype.ofFinite _ (finite_cells _)
/-- The check with its relation and its extractor, and the proof system. The relation holds the tests on the true keys,
which the check cannot run. -/
abbrev compiled : Outer.Compiled (In c) Val (Pairs × Claim) :=
  ⟨ℕ → ℕ → BitVec 64, List Word × List Word, fun x w => x.2.Sized ∧ x.2.Holds x.1 w, verify c, extract c⟩
@[inherit_doc compiled]
def system : ProofSystem (Pairs × Claim) := (compiled c).system

/-! ## The forms and the claims -/

variable (b : Bound)
/-- The aggregate on all lists, read by its digest. The verifier is given the pairs of the list alone. -/
def byDigest : Form (mldsa65 real b) sized where
  Stmt := Pairs × Claim
  Sub := Claim
  List' := Empty
  Salt := Unit
  proof := system c
  hashed _ := False
  admitted _ _ _ := True
  stmt T _ x := (x.only fun α => Ring.source.read (T α), x)
  asserts := Claim.pairs
  place _ e := addr e.1
  cover x _ := x.signers.image fun i => addr (x.key i)
  digest x _ _ := ⟨x.size, x.value⟩
  unpack pk M X := Flat.unpack pk M (inSevens X)
/-- The aggregate on all lists under any fixed table, read by extraction. It reads the least signer with the key, and
signers have distinct keys. -/
def byExtraction (T : Pairs) : Form (mldsa65 real b) (noDigest Bytes) where
  Stmt := Pairs × Claim
  Sub := Claim
  List' := Empty
  Salt := Unit
  proof := system c
  hashed _ := False
  admitted _ _ _ := True
  stmt _ _ x := (T, x)
  asserts := Claim.pairs
  place _ _ := ()
  cover _ _ := {()}
  digest x w e := Flat.unpack e.1 e.2 (digitsOf (w (sInf {i | i ∈ x.signers ∧ x.key i = e.1})))
  unpack _ _ s := s

/-- The numbers of the game, and the errors after `n` classical calls, and after `q` calls in superposition in `d`
layers beside them. Registration and the check make at most 2^25 calls. The quantum error holds for each `a, e > 0`. At
their best values, `q = d = 2^64` and `n` up to 2^96 it is about 2^-74 at category 3 and 2^-13 at category 1. At category 3 and
`q = d = 2^96` it is about 2^-10. -/
def nums : NumsFR := numsOf (F := frame c) c.κ 1024 (2 ^ 30)
@[inherit_doc nums]
def error (n : ℕ) : ℝ := (n + 2 ^ 25) / 2 ^ c.bits + (n + 2 ^ 25) ^ 2 / 2 ^ (64 * c.hw + 1)
@[inherit_doc nums]
def quantumError (a e : ℝ) (q d n : ℕ) : ℝ := yFR (nums c) q d (n + 2 ^ 25) ((n + 2 ^ 25) / 2 ^ c.bits) a e ^ 2

/-- A control: statements that meet the verifier's tests exist, and for each of them some values of the hash and some
proof make it accept. It holds for false statements too, on a hash whose tree digests all clash, and excludes only a
check that refuses all. -/
def Accepts : Prop := (∃ x : Claim, x.Sized) ∧ ∀ T x, x.Sized → ∃ R π, Outer.Ends R (verify c (T, x) π) True

/-- The members are those whose tails `RingTails` bounds. -/
def Members : Prop := member 0 = flatRing ∧ member 1 = flat12 ∧ member 2 = flat14
/-- No slot serves an absent index. -/
def Absent : Prop := ∀ (x : Claim) T (P : Pub) j z, ¬ x.Present T (P.index j) → ¬ P.Tr (x.listed T) j z
/-- A control: the weighted error digits reach each value that rounding drops. -/
def Covers : Prop := ∀ n ∈ [10, 12, 14], ∀ (h : Fin 2), ∀ τ < 2 ^ dropped n true h, let w := (cutOf n).weights
  ∃ d : ℕ → ℕ, (∀ k, d k < 2 ^ (cutOf n).bd) ∧ ∑ k : Fin w.length, (if w[k].1 = h then w[k].2 * d k else 0) = τ

/-- **Extraction,** for classical and for quantum provers. -/
def Extracts : Prop := (system c).Extracts (error c) ∧
  ∀ [Fintype (system c).In] [AddCommGroup (system c).Out] (a e : ℝ), 0 < a → 0 < e →
    Quantum.QExtracts (system c) (extract c) (quantumError c a e)
/-- **The bounds for classical adversaries.** By the digest they take ring-LWE at the ring of the flat forms, and the chance
that a trapdoor is wide for one of the members. The error is paid once if the testers extract, and for each honest key
if they do not. By extraction the bound takes EUF-CMA alone. -/
def Bounds : Prop := ∀ b,
  Classically (byDigest c b) (byExtraction c b) addr (3 / 2 ^ 276) (Streams.lweOf Ring.source) (error c)
/-- The planted table, entry by entry, as for each member. -/
def entries : Lazy.Pointwise sized where
  Secret := (Streams.pointwise Ring.source Addr).Secret
  Coins := (Streams.pointwise Ring.source Addr).Coins
  trapdoor := (Streams.pointwise Ring.source Addr).trapdoor
  make := (Streams.pointwise Ring.source Addr).make
  bump := (Streams.pointwise Ring.source Addr).bump
/-- **The same bounds by the digest, with streams on demand,** for an adversary that reads `t` of them. Each tester asks
for at most `t + 32768` samples, and each forger makes as many streams, if a submission has at most 32,768 keys and signers together. -/
def OnDemand : Prop := ∀ b,
  Lazily (byDigest c b) addr (3 / 2 ^ 276) entries Claim.places 32768 (Streams.written Ring.source) (error c)
variable [Fintype (system c).In] [AddCommGroup (system c).Out]
instance : Fintype (byDigest c b).proof.In := inferInstanceAs (Fintype (system c).In)
instance : AddCommGroup (byDigest c b).proof.Out := inferInstanceAs (AddCommGroup (system c).Out)
instance (T) : Fintype (byExtraction c b T).proof.In := inferInstanceAs (Fintype (system c).In)
instance (T) : AddCommGroup (byExtraction c b T).proof.Out := inferInstanceAs (AddCommGroup (system c).Out)
/-- **The bounds for quantum adversaries.** The reductions here are classical runs on the shadow or beside the compressed
oracle, and `Readers` is the bound with named quantum programs. By the digest the
forgers need no record of the adversary's calls (`Aggregate.Unread`), the testers keep one if the error is paid once, and
a tester needs quantum access to all 2^64 samples. By extraction each forger simulates the compressed oracle, and that it gains
nothing on SHAKE from its record is a heuristic. -/
def QuantumBounds : Prop := ∀ b (a e : ℝ), 0 < a → 0 < e → Quantumly (byDigest c b) (byExtraction c b) addr (3 / 2 ^ 276)
  (Streams.lweOf Ring.source) (extract c) (fun _ => extract c) (quantumError c a e)

end Aggregate.Registered
