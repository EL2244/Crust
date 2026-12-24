import Refine.Flat203.Statement.Calls
import Refine.Flat.Statement.Game

/-! # The game on the forms on held keys at 203 bits

Each game plays one check, in the whole form or in the half form, and Flat/Statement/Game gives the limits that all games
share. The 203 bits are the error of one round. The error of the classical bounds is 2^-139 at 2^64 calls, 2^-75 at 2^128
and 1/2 at 2^192. HeldQuantum has the quantum bounds. -/

noncomputable section
namespace Refine.Flat203
open Aeneas Aeneas.Std Result Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Flat aggregate_flat_verify_203
open Refine.Aggregate (Sha Block bytes slice)
open Aggregate.Iop (Word)
open Aggregate.Flat3 (Val error)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Fips204 (real)

/-- The inputs of a check. -/
structure Play where
  list : Slice (Array U8 1952#usize)
  messages : statement.held.Messages
  object : Slice U8
/-- The keys as bytes. A list that is too long to hold counts as empty. -/
def Play.keys (y : Play) : List Bytes := if y.list.length ≤ 1024 then y.list.val.map fun k => bytes k.val else []
/-- The code holds the keys and checks the object in the given form. It gives the pairs at the returned indices. -/
def code (form : pins.Form) (h : Sha) (y : Play) : Result (Option (List (Bytes × Bytes))) :=
  letI : Ext := ⟨h, slice Tables.terms, slice Tables.constants⟩
  let serial : run.Runner Unit := ⟨⟩
  Std.bind (keys.Held.hold serial y.list ()) fun
    | .Err _ => ok none
    | .Ok kept => Std.bind (held.level3.verify own serial form kept y.messages y.object ()) fun
      | .Err _ => ok none
      | .Ok indices => ok (some (indices.val.map fun i => (y.keys.getD i.val [], textOf y.messages i.val)))
/-- The inputs as a statement and a proof of the model. -/
def Play.whole (y : Play) := wholeOf y.keys (textOf y.messages) (bytes y.object.val)
@[inherit_doc Play.whole]
def Play.half (y : Play) := halfOf y.keys (textOf y.messages) (bytes y.object.val)
/-- **The whole run.** The code accepts exactly where the keys can be held and the verdict accepts. -/
def Refined : Prop := ∀ form h G T, cells.withStreams.Frames h (both G T) → ∀ y : Play,
  let o := bytes y.object.val; let s := signersOf y.keys.length o
  code form h y = ok (if Holdable y.keys ∧ verdict y.keys.length o (countOf y.messages) (Placed T y.keys s)
      (Passed y.keys (textOf y.messages) o G T form) = .accepted
    then some ((s.sort (· ≤ ·)).map fun i => (y.keys.getD i [], textOf y.messages i)) else none)
/-- The four forms of the model: whole or half, read by the digest or by extraction under the pairs of T. -/
abbrev wholeD (b : Fips204.Bound) := Aggregate.Flat.byDigest b Aggregate.Flat3.system
@[inherit_doc wholeD]
abbrev wholeE (b : Fips204.Bound) (T : Addr → Stream) :=
  Aggregate.Flat.byExtraction b Aggregate.Flat3.system id (Streams.matrices Aggregate.Flat.Ring.source T)
@[inherit_doc wholeD]
abbrev halfD (b : Fips204.Bound) := Aggregate.Half.byDigest b
@[inherit_doc wholeD]
abbrev halfE (b : Fips204.Bound) (T : Addr → Stream) :=
  Aggregate.Half.byExtraction b (Streams.matrices Aggregate.Flat.Ring.source T)

/-- **The game carries, for adversaries that call the model's hash.** The code runs on the function that G, the streams
and any r give. Nothing is claimed for calls of SHA-512 on bytes in superposition. -/
def Carried : Prop := ∀ b U (r : Sha),
  let sha (G : In → Val) (T : Addr → Stream) := cells.withStreams.patch (both G T) r
  (∀ [Fintype (wholeD b).proof.In] (A : OnCells (wholeD b) U Play),
    onCells (F := wholeD b) (code .Whole) sha A ≤ advantage (A.model Play.whole).machine) ∧
  (∀ T [Fintype (wholeE b T).proof.In] (A : OnCells (wholeE b T) U Play),
    onCells (F := wholeE b T) (code .Whole) (fun G _ => sha G T) A ≤ advantage (A.model Play.whole).machine) ∧
  (∀ [Fintype (halfD b).proof.In] (A : OnCells (halfD b) U Play),
    onCells (F := halfD b) (code .Half) sha A ≤ advantage (A.model Play.half).machine) ∧
  ∀ T [Fintype (halfE b T).proof.In] (A : OnCells (halfE b T) U Play),
    onCells (F := halfE b T) (code .Half) (fun G _ => sha G T) A ≤ advantage (A.model Play.half).machine

section
variable [Fintype (Slice U8)] [Fintype Block] {b : Fips204.Bound} {U : ℕ}
/-- The model's adversaries for one that calls SHA-512. By the digest they read the streams on demand, and by
extraction the streams are fixed. -/
def readingWhole (A : OnBytes (wholeD b) U Play) : Lazy.Reader (wholeD b) U := fun pk _ =>
  relayed Play.whole cells.withStreams (fun c => call (Sum.inl (Sum.inl c)))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => padded <$> call (Sum.inl (Sum.inr α))) A pk
@[inherit_doc readingWhole]
def fixedWhole (T : Addr → Stream) (A : OnBytes (wholeE b T) U Play) : (wholeE b T).Adversary U := fun pk _ _ =>
  relayed Play.whole cells.withStreams (fun c => call (Sum.inl c))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) A pk
@[inherit_doc readingWhole]
def readingHalf (A : OnBytes (halfD b) U Play) : Lazy.Reader (halfD b) U := fun pk _ =>
  relayed Play.half cells.withStreams (fun c => call (Sum.inl (Sum.inl c)))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => padded <$> call (Sum.inl (Sum.inr α))) A pk
@[inherit_doc readingWhole]
def fixedHalf (T : Addr → Stream) (A : OnBytes (halfE b T) U Play) : (halfE b T).Adversary U := fun pk _ _ =>
  relayed Play.half cells.withStreams (fun c => call (Sum.inl c))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) A pk
end

/-- **The bounds on the code of the whole form,** for classical adversaries that call SHA-512, as a random oracle on byte
strings, n times. By the digest they take ring-LWE, EUF-CMA and 2^-276 a key, where each tester asks for n + 1,024 samples
at most and each forger makes as many streams. By extraction they hold for each fixed table of streams, which the forger
holds, and take EUF-CMA alone. The forgers by extraction and the first testers decode one list in under 2^101 gates. The
one form that does not pays the error U times, which passes 1 at n = 2^188 for U = 1,024. -/
def WholeBound : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block],
  let Γ := mldsa65 real b
  (∀ A : OnBytes (wholeD b) U Play, (∀ pk, (A pk).Calls (·.isRight) n) →
    let P := Streams.pointwise Aggregate.Flat.Ring.source Addr; let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    let test u good r := Lazy.mix flatRing r (Streams.written Aggregate.Flat.Ring.source
      (Lazy.tester P Aggregate.Flat.Shown.places (readingWhole A) (aim u) (· = u) good))
    let uf (u : Fin U) := Γ.euf .closed (Lazy.forger P Aggregate.Flat.Shown.places (readingWhole A) (aim u) (· = u) u)
    (onBytes (code .Whole) id A ≤
      error n + ∑ u, (∑ r, Lazy.lwe flatRing (test u Aggregate.Flat3.system.rel r) + uf u + 1 / 2 ^ 276)) ∧
    (onBytes (code .Whole) id A ≤ ∑ u, (∑ r, Lazy.lwe flatRing (test u ⊤ r) + uf u + (error n + 1 / 2 ^ 276))) ∧
    ∀ u, (∀ good r, (test u good r).Calls (fun _ => true) (n + 1024)) ∧ ∀ pk k,
      (Lazy.forging P Aggregate.Flat.Shown.places (readingWhole A) (aim u) (· = u) u pk k).Calls (·.isRight) (n + 1024)) ∧
  ∀ T (A : OnBytes (wholeE b T) U Play), (∀ pk, (A pk).Calls (·.isRight) n) → onBytes (code .Whole) (withStreams T) A ≤
    error n + ∑ u, Γ.euf .closed (forger (fixedWhole T A).machine (fun _ => ()) (· = u) u)
/-- **The same for the half form,** with 2^102 gates a decoding. It takes the model's relaxed unforgeability at SHAKE itself,
which EUF-CMA does not give. The model's step to lattice problems takes SHAKE256 as an oracle and does not reach it. -/
def HalfBound : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block],
  let Γ := Aggregate.Half.relaxed b
  (∀ A : OnBytes (halfD b) U Play, (∀ pk, (A pk).Calls (·.isRight) n) →
    let names (x : Aggregate.Half.Shown) := x.places; let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    let test u good r := Lazy.mix flatRing r (Streams.written Aggregate.Flat.Ring.source
      (Lazy.tester Aggregate.Half.planted names (readingHalf A) (aim u) (· = u) good))
    let uf (u : Fin U) := Γ.euf .closed (Lazy.forger Aggregate.Half.planted names (readingHalf A) (aim u) (· = u) u)
    (onBytes (F := halfD b) (code .Half) id A ≤
      error n + ∑ u, (∑ r, Lazy.lwe flatRing (test u Aggregate.Half.system.rel r) + uf u + 1 / 2 ^ 276)) ∧
    (onBytes (F := halfD b) (code .Half) id A ≤
      ∑ u, (∑ r, Lazy.lwe flatRing (test u ⊤ r) + uf u + (error n + 1 / 2 ^ 276))) ∧
    ∀ u, (∀ good r, (test u good r).Calls (fun _ => true) (n + 1024)) ∧ ∀ pk k,
      (Lazy.forging Aggregate.Half.planted names (readingHalf A) (aim u) (· = u) u pk k).Calls (·.isRight) (n + 1024)) ∧
  ∀ T (A : OnBytes (halfE b T) U Play), (∀ pk, (A pk).Calls (·.isRight) n) →
    onBytes (F := halfE b T) (code .Half) (withStreams T) A ≤
      error n + ∑ u, Γ.euf .closed (forger (fixedHalf T A).machine (fun _ => ()) (· = u) u)
/-- **The bounds by extraction with all of SHA-512 random.** Each forger draws the table of streams whole,
2^79.4 bytes, beside the function on all other byte strings. No lemma draws either on demand. -/
def Averaged : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block],
  (∀ A : OnBytes (wholeD b) U Play, (∀ pk, (A pk).Calls (·.isRight) n) → onBytes (code .Whole) id A ≤
    error n + ∑ u, (mldsa65 real b).euf .closed
      (drawing fun T => forger (fixedWhole T (A.moved id _)).machine (fun _ => ()) (· = u) u)) ∧
  ∀ A : OnBytes (halfD b) U Play, (∀ pk, (A pk).Calls (·.isRight) n) → onBytes (F := halfD b) (code .Half) id A ≤
    error n + ∑ u, (Aggregate.Half.relaxed b).euf .closed
      (drawing fun T => forger (fixedHalf T (A.moved id _)).machine (fun _ => ()) (· = u) u)
/-- **Extraction.** After n classical calls, under each table of streams, the code accepts with a chance of at most the error unless
the model's extractor reads from the log digits that open the digest and give each set index a signature on its message,
which is relaxed in the half form. A may make keys and signatures itself, since these call no SHA-512.
The calls of provers count among the n, and Verifies makes the returned indices the set ones. -/
def Counted : Prop := ∀ n T [Fintype In] [Fintype (Slice U8)] [Fintype Block] (A : Prog (Slice U8) (fun _ => Block) Play),
  A.Calls (fun _ => true) n → let M := Streams.matrices Aggregate.Flat.Ring.source T
  missed (w := 216) cells T (code .Whole) (fun y => Aggregate.Flat3.system.verify (M, y.whole.1) y.whole.2)
    (fun y log => y.whole.1.Holds M (Aggregate.Flat3.system.extract log (M, y.whole.1) y.whole.2)) A ≤ error n ∧
  missed (w := 216) cells T (code .Half) (fun y => Aggregate.Half.system.verify (M, y.half.1) y.half.2)
    (fun y log => y.half.1.Holds M (Aggregate.Half.system.extract log (M, y.half.1) y.half.2)) A ≤ error n

end Refine.Flat203
