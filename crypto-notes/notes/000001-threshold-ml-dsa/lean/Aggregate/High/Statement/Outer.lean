import Aggregate.Decoder.Statement.Routine
import Aggregate.Flat3.Statement.Game
import Aggregate.High.Statement.Rounds
import Aggregate.Outer.Statement.Compile
open Aggregate.Iop.Chains Aggregate.Iop.Fields

/-!
# The outer proof near category 3, as a proof system in the random oracle model

The verifier holds the identifier of a registered key list, which is the hash of its commitment. It is handed a
commitment, a message and the aggregate's bytes. Each round of the proof errs with at most 2^-206, and digests have 384
bits. The oracle stands for framed SHA-512, and all blocks of one output count as one call. The check leaves out tests
of the code that only refuse more: the form of the commitment, the length of the aggregate, the weight of the signers,
and that some coins and values are not zero. Sums over tables are written whole, where the code has closed forms. Lean
ties the listing to the code by counts of words alone. Runs of transcriptions test the statement and the values of the
rounds, and leave out hashing, Merkle paths, the tests of the table and the first elements of the last rows.
-/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner
open Aggregate.Flat3 hiding Plan
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut)

/-! ## The check -/

variable (F : Fixed) (y : More.Pinned)
/-- The messages of the rounds that have ended. -/
def said : Chain Srt → List (Words Nw)
  | .first _ m => [m]
  | .next ch _ _ m => said ch ++ [m]
/-- The root of the second tree opens the message of its round. -/
def secondRoot (t : Tx) : Dig := fun j => ((t.link.past.elim [] said).getD ((trees y).round 1) (cut [])).at j
/-- A row of the second tree comes without its first element. This is the element that makes it fold to the code's value. -/
def firstOf (a : Last y) (x : ℕ) (w : List Word) : List Word := List.ofFn <| Reader.e4.symm <|
  (a.code y x + Open.ext y.plan.k₁ (Frame.row 1 (List.replicate 4 0 ++ w)) a.coins) / eqv y.plan.k₁ a.coins 0
/-- The proof words with the rows at the rising places `xs` made whole. -/
def whole' (a : Last y) : List ℕ → List Word → List Word
  | [], π => π
  | x :: xs, π => let n := 4 * 2 ^ y.plan.k₁ - 4
      firstOf y a x (π.take n) ++ π.take n ++ whole' a xs (π.drop n)

/-- The check after the known words: one word of salt and the first root, the rounds up to the rows of the second tree,
and the rest. It refuses words that are left over. -/
def run (X : More.System K E4) : Act Unit := do
  let w ← recv 7
  let a ← play (trees y) (.after (front X) (upTo y)) (frontSteps y.ly ++ upSteps y) (nonces y) fun _ j => w.getD (1 + j) 0
  fun t => play (trees y) (finish y a) (endSteps y) (List.replicate y.plan.c₁.n 0) (fun _ => secondRoot y t)
    { t with rest := whole' y a ((univ.image fun i => (a.rows i).val).sort (· ≤ ·)) t.rest }
  fun t => need (t.rest = []) t

/-- The words that open the transcript: the identifier, a zero word for table 0, and the statement after word 0. -/
def known (x : Claim) (id : Val) : List Word := List.ofFn (cv id) ++ 0 :: (x.statement F y).tail
/-- The check once the registered commitment is hashed to `id`. The shown commitment must hash to the same value. -/
def verify (x : Claim) (id : Val) : Calls Prop := .ask (.keys x.shown) fun u =>
  (systems.lookup x.cls.val).elim (.ret False) fun s =>
  if cv u = cv id ∧ x.Fits s.1 ∧ x.AccTrue F s.2 then
    (· ≠ none) <$> run s.2 (x.system F s.2) ⟨⟨x.cls, none, 0, known F s.2 x id⟩, x.proof, fun _ _ => none, fun _ => none⟩
  else .ret False

/-! ## The extractor -/

/-- The system `s` of byte `b` on the statement in the first message `m`. -/
def systemAt (b : Cls) (s : ℕ × More.Pinned) (m : Words Nw) : More.System K E4 :=
  s.2.system 0 (F.Ms b) ((1 :: (m.1.drop 9).take (35 + 4 * (s.2.MU + s.2.M + 6) + 2 ^ s.1 / 64 + 2091)).map
    fun w => Fields.word w.val)
/-- How the game reads a system. -/
def reader (b : Cls) (s : ℕ × More.Pinned) : Reader where
  plan _ := trees s.2
  steps := frontSteps s.2.ly ++ upSteps s.2 ++ endSteps s.2
  check _ m := andThen (.after (front (systemAt F b s m)) (upTo s.2)) (finish s.2)
  kd _ := 0
  near _ := Inner.listAt cm s.2.plan.group (range s.2.cols)
  wit _ m _ a := (systemAt F b s m).sys.Witness (s.2.plan.words a)
@[inherit_doc reader]
def gameAt : Game Srt := Flat3.game (1 / 2 ^ 206) fun b => (systems.lookup b.val).map (reader F b)
/-- The code of the committed table as a level of the list decoder. -/
def level : Lv := ⟨y.plan.k₀, y.plan.c₀.rate, 0, 0, y.plan.c₀.agree + 1, 0⟩
/-- The multiplicity, the degree and the weighted degree of the interpolation, by the rate of the code. -/
def counts : ℕ × ℕ × ℕ := if y.plan.c₀.rate = 12 then (8, 506, 8912624) else (24, 755, 12844680)
/-- The extractor reads the word under the first root from the database, decodes the list of tables near that word, and
gives a witness among them. -/
def extract (log record : Cell Srt → Option Val) (x : Claim) : ℕ → K := (systems.lookup x.cls.val).elim 0 fun s =>
  let m := cut (known F s.2 x ((log (.keys x.com)).getD 0) ++ x.proof.take 7)
  let rows := ((gameAt F).flat record (.first x.cls m)).words 1
  Decode.listDecode 20 (level s.2) (counts s.2) 98 (x.system F s.2).sys.Witness
    fun r c => if c < s.2.cols then Fields.word ((rows (leaf r)).at c) else 0

/-- The check with its relation and its extractor, on one copy of the hash. The key comes from the system's byte and the
known words. -/
abbrev core : Outer.Check Srt Claim where
  Wit := ℕ → K
  Pf := Unit
  rel := Relation F
  list x := x.com
  name x _ id := .round x.cls 0 0 (cut ((systems.lookup x.cls.val).elim [] fun s => known F s.2 x id))
  rest x _ := verify F x
  extract log record x _ := extract F log record x
/-- The verifier. Calls on rounds and trees carry a key of eight words. -/
def engine : Engine where
  In := Option (Fin 8 → Word) × Cell Srt
  Out := Val
  verify x := ((core F).keyed cv).verify x ()
  extract R x := ((core F).keyed cv).extract R R x ()

/-! ## The claims -/

/-- Rounds err with 2^-206, digests have 384 bits, and there are at most 210 rounds and 2^27 + 2^25 places in trees. -/
abbrev nums : NumsFR := numsOf (1 / 2 ^ 206) 210 (2 ^ 27 + 2 ^ 25)
/-- The errors after `n` classical calls, and after `q` calls in superposition in `d` layers beside them. The check makes
at most 2,048 calls. The quantum error holds for each `a, e > 0`. -/
def error (n : ℕ) : ℝ := (n + 2048) / 2 ^ 206 + (n + 2048) ^ 2 / 2 ^ 385
@[inherit_doc error]
def quantumError (a e : ℝ) (q d n : ℕ) : ℝ := yFR nums q d (n + 2048) ((n + 2048) / 2 ^ 206) a e ^ 2

/-- **The decoder.** The counts meet the premises of `Decode.Written`, which put one decoding under 2^98 gates. -/
def Decoded : Prop := ∀ y ∈ More.highs, Decode.Priced 20 (level y) (counts y) 98
/-- **Extraction,** for classical and for quantum provers, whatever the roots, keys and matrices are. -/
def Extracts : Prop := ∀ F, let S := (engine F).system F
  S.Extracts error ∧ ∀ [Fintype S.In] [AddCommGroup S.Out] (a e : ℝ), 0 < a → 0 < e →
    Quantum.QExtracts S ((core F).keyed cv).extract (quantumError a e)
/-- A control: at each system the check accepts some statement on some values of the hash. It excludes only a check that
refuses all. -/
def Accepts : Prop := ∀ s ∈ systems, ∃ F x R, x.cls.val = s.1 ∧ Outer.Ends R ((engine F).verify x) True

end Aggregate.High
