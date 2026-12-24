import Aggregate.Built.Statement.Keys
import Aggregate.Decoder.Statement.Decode
import Aggregate.Flat.Statement.Rounds
import Aggregate.Outer.Statement.Built
import Aggregate.Outer.Statement.Named
open Aggregate.Iop.Fields

/-!
# Flat Moraine with no digest

The verifier holds up to 1,024 keys. It gets the set of signers, their messages and one proof. The proof shows that each
signer has a signature that ML-DSA-65 accepts. Its transcript, proof of work and opening are those of the outer proof,
and no circuit evaluates its hash. So the classical bound takes the random oracle model and EUF-CMA alone, in the game of
hedged `Sign_internal` and `Verify_internal` on all strings `M'`, with SHAKE as a fixed function and a verifier whose loops
have no bound. Each forger runs the adversary and the check once, and decodes one list (`Decode.decode`).

The parameters aim at category 1, with an error of 2^-142 a round, while ML-DSA-65 aims at category 3. The proof's error
is 2^-78 after 2^64 classical calls and 2^-1 after 2^128.

The oracle stands for framed SHA-512 and is independent of SHAKE. All blocks of one output count as one call, and the
calls of honest provers count among the adversary's. The statement is given in parsed form, and the proof as words.
Sums over tables are written whole, where the code has closed forms. That valid signatures give an accepted proof is
`Accepted`, where SampleInBall ends within 264 bytes. Its prover is shown to exist and is not tied to the code's.
-/

noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Reader Aggregate.Form
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Rounds.Prot (check)
open Aggregate.Iop.Fields (K E2)
open Fips204 (real Bound expandA ml65 pkDecode verifyInternal)

/-! ## Statements -/

/-- The keys, the indices of the signers, their strings `M'` of any form and length, and the choice of the smaller and
slower parameters. -/
structure Claim where
  keys : List Bytes
  signers : Finset ℕ
  message : ℕ → Bytes
  small : Bool

/-- The six systems as tuples: the byte, log2 of the slots and of the link rows, and for each level of the opening the folds, log2
of the inverse rate, the grinding value, the queries, the agreement and the list size. The check reads neither of the
last two. The agreement of the first level fixes the extractor's list. -/
def systems : List (ℕ × ℕ × ℕ × List Lv) := [
  (230, 6, 5, [⟨6, 7, 20, 35, 93558, 567⟩, ⟨4, 11, 85, 22, 23255, 32578⟩]),
  (231, 6, 5, [⟨6, 10, 470, 24, 268872, 619⟩, ⟨4, 12, 86, 20, 32907, 24509⟩]),
  (232, 8, 6, [⟨6, 7, 148, 35, 376142, 358⟩, ⟨4, 10, 145, 25, 65701, 8763⟩, ⟨3, 12, 272, 21, 16502, 9730⟩]),
  (233, 8, 6, [⟨6, 8, 470, 30, 535028, 371⟩, ⟨4, 12, 86, 20, 131636, 8856⟩, ⟨4, 15, 214, 16, 23546, 19988⟩]),
  (234, 10, 7, [⟨6, 7, 88, 34, 1517413, 224⟩, ⟨5, 11, 85, 22, 186058, 6816⟩, ⟨4, 15, 150, 16, 46837, 18639⟩]),
  (235, 10, 6, [⟨6, 8, 279, 30, 2171011, 217⟩, ⟨4, 12, 86, 20, 526552, 7637⟩, ⟨5, 16, 150, 15, 66285, 35173⟩])]
/-- The parameters of the opening. -/
def kind (y : ℕ × ℕ × List Lv) : Kind := ⟨y.1 + 13, 0, 0, y.2.2⟩
/-- What the rounds read of the keys and message representatives of the `s` signers. -/
def pub (y : ℕ × ℕ × List Lv) (s : ℕ) (key : ℕ → Bytes) (mu : ℕ → Fin 8 → Word) : Pub where
  n := y.1
  r := y.2.1
  s := s
  A j := if j < s then Built.expand (pkDecode ml65 (key j)).1 else 0
  t j k i := if j < s then transform (fun u => if h : u < 256 then 2 ^ 13 * (pkDecode ml65 (key j)).2[k][u] else 0) i else 0
  mu j := if j < s then mu j else 0

namespace Claim
variable (x : Claim)
/-- The key of index `i`, and the index of signer `j`. -/
def key (i : ℕ) : Bytes := x.keys.getD i []
@[inherit_doc key]
def index (j : ℕ) : ℕ := (x.signers.sort (· ≤ ·)).getD j 0
/-- The words of the message representative of index `i`. -/
def mu (i : ℕ) : List Word := wordsOf (real.h (real.h (x.key i) 64 ++ x.message i) 64)
/-- The tests on sizes, and that ExpandA ends on each key. The code also bounds that loop, so it refuses more. -/
def Sized : Prop := x.keys.length ≤ 1024 ∧ x.signers.Nonempty ∧ x.signers ⊆ range x.keys.length ∧
  ∀ pk ∈ x.keys, pk.length = 1952 ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome
/-- The byte of the system. -/
def byte : Cls := .ofNat _ (224 + (if #x.signers ≤ 64 then 6 else if #x.signers ≤ 256 then 8 else 10) + x.small.toNat)
/-- The words that open the transcript: the hash of the keys, their count, the bitmap, the count of signers and the
message representatives. -/
def known (id : Val) : List Word :=
  List.ofFn (cv id) ++ .ofNat _ x.keys.length :: (List.range ((x.keys.length + 63) / 64)).map (fun a =>
    .ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ x.signers then 2 ^ b else 0)) ++
    .ofNat _ #x.signers :: (List.range #x.signers).flatMap fun j => x.mu (x.index j)
/-- Each signer has a signature that `Verify_internal` accepts on its string `M'`, under some bound on its loops. -/
def Holds (sig : ℕ → Bytes) : Prop :=
  ∀ i ∈ x.signers, ∃ b, verifyInternal ml65 real b (x.key i) (x.message i) (sig i) = some true
end Claim

/-! ## The check -/

/-- The check after the known words: a counter word, the first root, the first points with their halves, the rounds
of `front`, and the opening on `cols` columns. It refuses words or bits of nonces that are left over. -/
def afterKnown (front : Prot (E2 × (ℕ → E2))) (steps : List Step) (grinds : List ℕ) (kd : Kind) (cols bits : ℕ) :
    Act Unit := do
  let _ ← recv Decode.word
  let root ← recv quad
  let pt ← draws 0 (Decode.points e2 5)
  need (Distinct pt)
  let hv ← recv (Decode.points e2 5)
  let o ← walk front steps grinds
  Reader.levels cols (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels root
    ⟨o.1, [], [], [], [], pt, hv, pt, 0⟩
  fun t => need (t.taken = bits ∧ t.rest = []) t

/-- A family of systems by byte, with the steps and grinding values of the rounds before the opening. From the byte, the
words of the keys and the first message it reads the slots in use, these rounds and their relation. -/
structure Suite where
  systems : List (ℕ × ℕ × ℕ × List Lv)
  steps : ℕ × ℕ × List Lv → List Step
  grinds : ℕ × ℕ × List Lv → List ℕ
  slots : ℕ → Words Nw → ℕ
  front : ℕ → ℕ × ℕ × List Lv → Words Nw → Words Nw → Prot (E2 × (ℕ → E2))
  holds : ℕ → ℕ × ℕ × List Lv → Words Nw → Words Nw → (ℕ → K) → Prop

/-- The decoder's counts for the first level of each system. -/
def counts : Decode.Counts := [(93558, 55, 627, 5145415), (268872, 20, 655, 5375592), (376142, 35, 401, 13161834),
  (535028, 25, 407, 13370364), (1517413, 22, 254, 33366121), (2171011, 15, 247, 32506476)]

namespace Suite
variable (Z : Suite)
/-- The check of system `b` on the known words. The proof opens with the block of nonces, whose spare bits are zero. -/
def run (b : Cls) (front : ℕ × ℕ × List Lv → Prot (E2 × (ℕ → E2))) (slots : ℕ) (known proof : List Word) :
    Calls (Option Tx) :=
  (Z.systems.lookup b.val).elim (.ret none) fun y =>
  let bits : ℕ := ((Z.grinds y ++ y.2.2.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++
    List.replicate (lastVars (y.1 + 13) y.2.2) (powG 2)).map width).sum
  let m := (bits + 63) / 64
  if m ≤ proof.length ∧ Nat.ofDigits (2 ^ 64) ((proof.take m).map Fin.val) < (2 ^ bits : ℕ) then
    (afterKnown (front y) (Z.steps y) (Z.grinds y) (kind y) ((slots + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6)) bits
      ⟨⟨b, none, 0, 0, known⟩, proof.take m, 0, proof.drop m, fun _ _ => none, fun _ => none⟩).bind
        fun r => .ret (r.map Prod.snd)
  else .ret none
/-- How the game of chained rounds and Merkle trees reads a system. The first root ends the first message. The extractor
reads `cols`, `wit`, `rowK`, `root` and `kd`, and the other fields serve the proof. -/
def reading (b : ℕ) (y : ℕ × ℕ × List Lv) : OuterCheck (wordSorts Nw) (Fin 1280 → Word) K E2 where
  front := Z.front b y
  fl := List.replicate (rounds (Z.steps y)) (1 / 2 ^ 142)
  cols := 64
  wit := Z.holds b y
  q l m := openQ e2 5 1280 102 Reader.cm (kind y) (Z.front b y l m) (Z.steps y)
  items m _ j := m.at j
  rowK r t := word (r.at t)
  rowE r j := e2 (r.at (2 * j), r.at (2 * j + 1))
  root i m _ j := m.at ((if i = 0 then m.1.length - 4 else 0) + j)
  kd m j := m.at j
/-- The game. A row of the first tree has one word for each column in use. -/
def game : Game Srt where
  dig := dig
  cv := cv
  stream u j := u (Fin.natAdd 8 j)
  len r := r.1.length
  fill := cut []
  V b := let V (y) := ((Z.reading b y).reading 5 Fields.cm (kind y)).V (cut [])
    (Z.systems.lookup b.val).elim (idle (V (0, 0, []))) fun y => { V y with
      rowLen := fun m t => if t = 1 then (Z.slots b m + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) else (V y).rowLen m t }
/-- The extractor replays the check on the log of classical calls. It reads the word under the first root from the
database, decodes the list of tables near that word, and gives the slots of a witness among them. -/
def found (log record : Cell Srt → Option Val) (keys : Words Nw) (check : Val → Calls (Option Tx)) :
    ℕ → ℕ → BitVec 64 :=
  let g (c : Cell Srt) := (log c).getD 0
  (((check (g (.keys keys))).on g).bind (·.link.past)).elim 0 fun ch =>
  (Z.systems.lookup ch.cls.val).elim 0 fun y => y.2.2.head?.elim 0 fun l =>
  slotOf y.1 (Decode.decode (y.1 + 13) l 95 counts (Z.holds ch.cls y keys ch.start.msg) fun r =>
    (Z.reading ch.cls y).first ((Z.game.flat record ch.start).words 1 (leaf r)))
end Suite

/-- Key `i` in a list of words. -/
def keyAt (keys : Words Nw) (i : ℕ) : Bytes :=
  if h : ∃ pk : Bytes, pk.length = 1952 ∧ wordsOf pk = (keys.1.drop (244 * i)).take 244 then h.choose else []
/-- The count of signers in the first message of a transcript, and the key of signer `j`. -/
def countOf (m : Words Nw) : ℕ := (m.at (9 + ((m.at 8).val + 63) / 64)).val
@[inherit_doc countOf]
def keyOf (keys m : Words Nw) (j : ℕ) : Bytes :=
  keyAt keys (Nat.nth (fun i => i < (m.at 8).val ∧ (m.at (9 + i / 64)).val.testBit (i % 64)) j)
/-- The data of the rounds, read from the words of the keys and the first message. -/
def pubOf (y : ℕ × ℕ × List Lv) (keys m : Words Nw) : Pub :=
  pub y (countOf m) (keyOf keys m) fun j i => m.at (9 + ((m.at 8).val + 63) / 64 + 1 + 8 * j + i)
/-- The six systems with no digest. -/
def plain : Suite where
  systems := systems
  steps y := (pub y 0 (fun _ => []) 0).steps
  grinds y := (pub y 0 (fun _ => []) 0).grinds
  slots _ := countOf
  front _ y l m := check (pubOf y l m).Ok (pubOf y l m).front
  holds _ y l m := (pubOf y l m).Holds

namespace Claim
variable (x : Claim)
/-- The words of the keys and of their hashes, the data of the rounds, and the slot of index `i`. -/
def words : Words Nw := cut (x.keys.flatMap wordsOf)
@[inherit_doc words]
def hashes : Words Nw := cut (x.keys.flatMap fun pk => wordsOf (real.h pk 64))
@[inherit_doc words]
def data (y : ℕ × ℕ × List Lv) : Pub :=
  pub y #x.signers (fun j => x.key (x.index j)) fun j i => (x.mu (x.index j)).getD i 0
@[inherit_doc words]
def rank (i : ℕ) : ℕ := #{i' ∈ x.signers | i' < i}
end Claim
/-- The check once the keys are hashed to `id`. -/
def verify (x : Claim) (proof : List Word) (id : Val) : Calls (Option Tx) :=
  if x.Sized then plain.run x.byte (fun y => (x.data y).front) #x.signers (x.known id) proof else .ret none
/-- The signature in the slot of index `i`. -/
def extract (log record : Cell Srt → Option Val) (x : Claim) (proof : List Word) : ℕ → Bytes :=
  let slots := plain.found log record x.words (verify x proof)
  fun i => signatureOf real (x.key i) (x.message i) (.of fun c g => .of fun u =>
    Decode.digit (Decode.blk (slots (x.rank i))) (g + 6 * c) u)

/-- The check with its relation and its extractor, on one copy of the hash. -/
abbrev core : Outer.Check Srt Claim where
  Wit := ℕ → Bytes
  Pf := List Word
  rel := Claim.Holds
  list := Claim.words
  name x _ id := .round x.byte 0 0 (cut (x.known id))
  rest x proof id := (· ≠ none) <$> Outer.prog (verify x proof id)
  extract := extract
/-- The check on the hash. A first call names the list by the keys' hashes, and its value keys the call on the keys' words.
Calls on rounds and trees carry a key, which is the hash of the byte and the known words. -/
abbrev compiled := core.named Claim.hashes cv
/-- The proof system. -/
def system : ProofSystem Claim := compiled.system

/-- The aggregate. The adversary picks the other keys and the system. In place of a digest stands the extracted
signature of the least index that asserts the pair, which exists wherever it is read. `b` bounds the loops of honest
signers. -/
def form (b : Bound) : Form (mldsa65 real b) (noDigest Bytes) where
  Stmt := Claim
  Sub := Claim
  List' := Empty
  Salt := Unit
  proof := system
  hashed _ := False
  admitted _ _ _ := True
  stmt _ _ x := x
  asserts x := (x.signers.sort (· ≤ ·)).map fun i => (x.key i, x.message i)
  place _ _ := ()
  cover _ _ := {()}
  digest x sig e := sig (sInf {i | i ∈ x.signers ∧ (x.key i, x.message i) = e})
  unpack _ _ s := s

/-! ## The claims -/

/-- A slot that meets the circuit and the ring rows, on the key's own matrix and the message's own representative,
unpacks to a signature that the standard's verifier accepts. -/
def Meaning : Prop := ∀ y s key mu j (M : Bytes) (z : ℕ → BitVec 64), j < s → (key j).length = 1952 →
  (∃ b, (expandA ml65 real b (pkDecode ml65 (key j)).1).isSome) →
  (∀ i : Fin 8, mu j i = (wordsOf (real.h (real.h (key j) 64 ++ M) 64)).getD i 0) →
  circuit.check z → (pub y s key mu).Mu j z → (pub y s key mu).Ring j z →
  ∃ b, verifyInternal ml65 real b (key j) M (signatureOf real (key j) M (.of fun c g => .of fun u =>
    Decode.digit (Decode.blk z) (g + 6 * c) u)) = some true

/-- The counts serve the decoder at each system, which puts one decoding under 2^95 gates. -/
def Decoded : Prop := ∀ x ∈ systems, ∀ l ∈ x.2.2.2.head?, Decode.Serves (x.2.1 + 13) l 95 counts

/-- The errors after `n` classical calls, and after `q` calls in superposition in `d` layers beside them. The check makes
at most 2,048 calls in at most 356 rounds. The quantum error holds for each `a, e > 0`. At `n = q = 2^64` it is about 2^-13
for `d = 2^64` (`a = 2^-22`, `e = 2^-34`), and 2^-37 for `d = 2^40` (`a = 2^-14`, `e = 2^-26`). -/
def error (n : ℕ) : ℝ := (n + 2048) / 2 ^ 142 + (n + 2048) ^ 2 / 2 ^ 257
@[inherit_doc error]
def quantumError (a e : ℝ) (q d n : ℕ) : ℝ := Chains.yFR (nums 356) q d (n + 2048) ((n + 2048) / 2 ^ 142) a e ^ 2

/-- **Extraction,** for classical and for quantum provers. -/
def Extracts : Prop := system.Extracts error ∧ ∀ [Fintype system.In] [AddCommGroup system.Out] (a e : ℝ), 0 < a → 0 < e →
  Quantum.QExtracts system compiled.extract (quantumError a e)
/-- **The bound for classical adversaries** against `U` honest keys. -/
def ClassicalBound : Prop := ∀ b U (A : (form b).Adversary U) n, Hashes A n →
  advantage A.machine ≤ error n + ∑ u, (mldsa65 real b).euf .closed (forger A.machine (fun _ => ()) (· = u) u)
/-- **The bound for quantum adversaries.** Each forger runs the adversary against the compressed oracle on all its calls (`Readers`).
So EUF-CMA is read for that program, which is far larger than the adversary. That it gains nothing on SHAKE from its
record is a heuristic. -/
def QuantumBound : Prop := ∀ b U [Fintype (form b).proof.In] [AddCommGroup (form b).proof.Out] (W : Type) [Fintype W] N
  (A : Quantum.Adversary (form b) U W N) q d n (a e : ℝ), 0 < a → 0 < e → A.Meets q d n →
  advantage A.shadow.machine ≤ quantumError a e q d n +
    ∑ u, (mldsa65 real b).euf .closed (forger (A.machine compiled.extract) (fun _ => ()) (· = u) u)

end Aggregate.Flat
