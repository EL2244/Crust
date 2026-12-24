import Aggregate.Flat.Statement.DigestGames
import Aggregate.Flat3.Proof.Fields
import Aggregate.Flat3.Statement.Game
import Aggregate.Flat3.Statement.Levels
open Aggregate.Iop.Chains Aggregate.Iop.WordReading

/-!
# Flat Moraine with a digest at category 3

The verifier holds up to 1,024 keys and reads each signer's pair of polynomials from a table of streams. It gets the
set of signers, their messages, a digest of their signatures and one proof. Each round of the proof errs with at most
2^-203. No circuit evaluates the proof's hash. EUF-CMA is the game of hedged `Sign_internal` and `Verify_internal` on
all strings `M'`. This asks more than EUF-CMA of the external algorithms. The bound `b` limits the loops of honest
parties, and the verifier's loops have no bound, so an extracted signature may read 264 bytes in SampleInBall. SHAKE is
a fixed function. The bounds by the digest also take ring-LWE. A forger by extraction runs the adversary once and
decodes one list (`Decode.decode`). So does a tester where the error is paid once, and against quantum adversaries both keep
the compressed oracle and testers need all 2^64 ring-LWE samples in superposition. The field `small` of a claim is not read, and the frame is the
instance `whole`.

The parameters aim at category 3, as ML-DSA-65 does. The proof's error is 2^-75 after 2^128 classical calls and 2^-1
after 2^192. These figures hold where the error is paid once. One form of each bound by the digest pays it for each of the `U`
honest keys.

The oracle stands for framed SHA-512 and is independent of SHAKE and of the streams. All blocks of one output count as
one call, and the calls of honest provers count among the adversary's. The statement is given in parsed form, and the
proof as words. Sums over tables are written whole, where the code has closed forms. The tie Refine.Flat203
joins the listing to the verifier's code. That valid signatures and a digest of their digits
give an accepted proof is `OnHash` (in the statement of the hashed provers), where SampleInBall ends within 264 bytes. Its prover is shown to exist and is not tied to the
code's.
-/

noncomputable section
namespace Aggregate.Flat3
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Flat Digest.Family
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut wordsOf)

/-! ## The check -/

/-- What the rounds read of the keys, message representatives and digest of the `s` signers. -/
def digestOf (y : Sys) (T : Table) (s : ℕ) (key : ℕ → Bytes) (mu : ℕ → Fin 8 → Word) (ct : List Word) : Digested where
  toPub := pub (y.n, y.r, []) s key mu
  rounded := y.spare ≠ 0
  mat h j t := if j < s then T (addr (key j)) (Flat.half h) 0 (.ofNat _ t) else 0
  shown := coefficient (y.spare ≠ 0) ct
/-- The steps before and after the words of the links are absorbed, and the trees. -/
def Sys.before (y : Sys) : List Step := firstSteps nine five (digestOf y 0 0 (fun _ => []) 0 [])
@[inherit_doc Sys.before]
def Sys.after (y : Sys) : List Step := secondSteps (pub (y.n, y.r, []) 0 (fun _ => []) 0) ++ openSteps y
@[inherit_doc Sys.before]
def Sys.trees (y : Sys) (s : ℕ) : Plan :=
  plan y s (WordReading.rounds y.before + WordReading.rounds (secondSteps (pub (y.n, y.r, []) 0 (fun _ => []) 0)))
/-- The zerocheck and the opening. -/
def rest (y : Sys) (S : Digested) (c : Carried) : Iop (ℕ → E4) Unit := .after (second S.toPub y.lo c) (opening y S.s)

/-- The byte of the system, and the words of its digest. -/
def byte (x : Flat.Shown) : Cls :=
  if #x.signers + 10 ≤ 64 then 134 else if #x.signers + 10 ≤ 256 then 136 else if #x.signers + 10 ≤ 1024 then 138 else 170
@[inherit_doc byte]
def Sys.digestWords (y : Sys) : ℕ := if y.spare = 0 then 5248 else 1920
/-- The words that open the transcript: the count of keys, the bitmap, the count of signers, the hash of the keys, the
message representatives and the digest. -/
def known (x : Flat.Shown) (id : Val) : List Word :=
  .ofNat _ x.keys.length :: (List.range ((x.keys.length + 63) / 64)).map (fun a =>
    .ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ x.signers then 2 ^ b else 0)) ++ .ofNat _ #x.signers ::
    (List.ofFn (cv id) ++ ((List.range #x.signers).flatMap (fun j => x.mu (x.index j)) ++ x.ct))

/-- The check after the known words: four words of salt and the first root, the rounds up to the links, whose words
are absorbed, and the rest. It refuses words that are left over. -/
def run (y : Sys) (S : Digested) : Act Unit := do
  let w ← recv 10
  let roots : ℕ → Dig := fun _ j => w.getD (4 + j) 0
  let c ← play (y.trees S.s) (.after (first nine five S) fun c => .done (some c)) y.before (firstGrinds nine five S) roots
  absorb (absorbed S.n c)
  play (y.trees S.s) (rest y S c) y.after (secondGrinds S.toPub ++ openGrinds y) roots
  fun t => need (t.rest = []) t
/-- The check once the keys are hashed to `id`. It refuses two signers with one address. -/
def verify (T : Table) (x : Flat.Shown) (proof : List Word) (id : Val) : Calls Prop :=
  (systems.lookup (byte x).val).elim (.ret False) fun y =>
  if x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧ x.ct.length = y.digestWords then
    (· ≠ none) <$> run y (digestOf y T #x.signers (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct)
      ⟨⟨byte x, none, 0, known x id⟩, proof, fun _ _ => none, fun _ => none⟩
  else .ret False

/-! ## The extractor -/

/-- The count of signers in the first message of a transcript. -/
def count (m : Words Nw) : ℕ := (m.at (1 + ((m.at 0).val + 63) / 64)).val
/-- The data of the rounds, read from the words of the keys and the first message. -/
def digestAt (y : Sys) (T : Table) (keys m : Words Nw) : Digested :=
  let nk := (m.at 0).val
  let past := 1 + (nk + 63) / 64
  let s := count m
  let index := Nat.nth fun i => i < nk ∧ (m.at (1 + i / 64)).val.testBit (i % 64)
  digestOf y T s (fun j => keyAt keys (index j)) (fun j i => m.at (past + 9 + 8 * j + i))
    ((m.1.drop (past + 9 + 8 * s)).take y.digestWords)
/-- How the game reads a system under the matrices `T`. -/
def reader (T : Table) (y : Sys) : Reader where
  plan m := y.trees (count m)
  steps := y.before ++ y.after
  check l m := let S := digestAt y T l m
    if S.Ok then .after (first nine five S) (rest y S) else .done none
  kd m := 2 + ((m.at 0).val + 63) / 64
  near m := y.near (count m)
  wit l m _ a := Witness (digestAt y T l m) (y.slot a)
@[inherit_doc reader]
def gameAt (T : Table) : Game Srt := game (1 / 2 ^ 203) fun b => (systems.lookup b.val).map (reader T)
/-- The code of the committed slots as a level of the list decoder. -/
def Sys.level (y : Sys) : Lv := Decode.level y.group
/-- The decoder's counts for the committed slots. -/
def counts : Decode.Counts := [(132089, 63, 1007, 8321544), (373620, 59, 667, 22043521), (747244, 59, 665, 44087337)]

/-- The extractor reads the word under the first root from the database, decodes the list of tables near that word, and
gives the digits of each signer's slot in a witness among them. -/
def extract (log record : Cell Srt → Option Val) (x : Table × Flat.Shown) (proof : List Word) : ℕ → Digits flatRing :=
  let m := cut (known x.2 ((log (.keys x.2.words)).getD 0) ++ proof.take 10)
  let rows := ((gameAt x.1).flat record (.first (byte x.2) m)).words 1
  (systems.lookup (byte x.2).val).elim 0 fun y =>
  let slots (W : ℕ → K) := y.slot fun c k => W (c * 2 ^ y.group.logMsg + k)
  let W := Decode.decode (y.n + 13) y.level 101 counts (fun W => Witness (digestAt y x.1 x.2.words m) (slots W))
    fun r c => if c < y.cols (count m) then Fields.word ((rows (leaf r)).at c) else 0
  fun i => digitsOf (Decode.blk (slots W (x.2.rank i)))

/-- The check with its relation and its extractor, on one copy of the hash. -/
abbrev core : Outer.Check Srt (Table × Flat.Shown) where
  Wit := ℕ → Digits flatRing
  Pf := List Word
  rel x := x.2.Holds x.1
  list x := x.2.words
  name x _ id := .round (byte x.2) 0 0 (cut (known x.2 id))
  rest x := verify x.1 x.2
  extract := extract
/-- The check on the hash. A first call names the list by the keys' hashes, and its value keys the call on the keys' words.
Calls on rounds and trees carry a key, which is the hash of the byte and the known words. -/
abbrev compiled := core.named (·.2.hashes) cv
/-- The proof system. -/
def system : ProofSystem (Table × Flat.Shown) := compiled.system

/-! ## The claims -/

/-- Rounds err with 2^-203, and digests have 384 bits. -/
abbrev nums : NumsFR := numsOf (1 / 2 ^ 203) 400 (2 ^ 26)

/-- The counts serve the decoder at each system, which puts one decoding under 2^101 gates. -/
def Decoded : Prop := ∀ x ∈ systems, Decode.Serves (x.2.n + 13) x.2.level 101 counts
/-- A control: for each statement that meets the verifier's tests, some values of the hash and some proof make it
accept, and such statements exist. It holds for false statements too, and excludes only a check that refuses all. -/
def Accepts : Prop := let Fit (x : Flat.Shown) := x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
    x.ct.length = if x.rounded then 1920 else 5248
  (∃ x, Fit x) ∧ ∀ T x, Fit x → ∃ R π, Outer.Ends R (system.verify (T, x) π) True

/-- The errors after `n` classical calls, and after `q` calls in superposition in `d` layers beside them. The check makes
at most 4,096 calls in at most 400 rounds. The quantum error holds for each `a, e > 0`. At their best values and `n = 2^64` it is
about 2^-10 at `q = d = 2^96`, 2^-66 at `q = 2^96` and `d = 2^40`, and 2^-74 at `q = d = 2^64`, with at most 2^96 classical calls. -/
def error (n : ℕ) : ℝ := (n + 4096) / 2 ^ 203 + (n + 4096) ^ 2 / 2 ^ 385
@[inherit_doc error]
def quantumError (a e : ℝ) (q d n : ℕ) : ℝ := yFR nums q d (n + 4096) ((n + 4096) / 2 ^ 203) a e ^ 2

/-- **Extraction under each table of matrices,** for classical and for quantum provers. -/
def Extracts : Prop := ∀ T, let S := system.on (Under T)
  S.Extracts error ∧ ∀ [Fintype S.In] [AddCommGroup S.Out] (a e : ℝ), 0 < a → 0 < e →
    Quantum.QExtracts S compiled.extract (quantumError a e)
/-- **The bounds for classical adversaries,** by the digest and by extraction. -/
def Bounds : Prop := ∀ b, DigestBounds b system id error ∧ DigestOnDemand b system error
/-- **The bounds for quantum adversaries.** `Readers` names the reductions as quantum programs. By extraction a forger
simulates the compressed oracle, so EUF-CMA is read for that program alone, which is a heuristic. -/
def QuantumBounds : Prop := ∀ b [Fintype system.In] [AddCommGroup system.Out] (a e : ℝ), 0 < a → 0 < e →
  DigestQuantumBounds b system id compiled.extract (quantumError a e)

end Aggregate.Flat3
