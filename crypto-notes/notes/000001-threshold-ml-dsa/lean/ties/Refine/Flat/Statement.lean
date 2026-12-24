import Refine.Flat.Statement.Calls
import Refine.Flat.Statement.Game

/-! # The crate aggregate-flat-verify refines the checks of flat Moraine at 142 bits

The claims of refinement bind the calls Held::hold, hold_bytes, keys and digest, formatted, the crate's own messages and
verify. They hold for each function in place of SHA-512. The kinds of refusals and their order are the specification's,
and the name of the failed test in a refused proof is not bound.

The claims read the default build, which has neither of the features threads and vector. There the macro spread is a
loop, the macro both is two checks that each run to their end, and Runner has no method. A program that links the
prover gets both features. The transcript and the opening are those of aggregate-verify, read with neither vector nor
clmul, which another crate of a program can turn on. The constant PROVED_BUILD tells whether these features are off.
The crates mldsa and ct below are read under the translator's flag cfg(lean), which leaves out wiping and barriers.
The claims take that the crate's two files are the tables of Refine.Flat.Tables and that its test of these files passes,
so the refusal on changed files is not bound. The compiler tests the same digests, by a second SHA-512 that no claim reads.
They take too that a caller's views of keys and messages return with one answer each, and that memory does not run out.

Each game plays one check, with a digest or without, and Statement/Game gives the limits that all games share. With no
digest a list may repeat a key, so indices do not count signers. The 142 bits are the error of one round. The error of the
classical bounds is 2^-78 at 2^64 calls and 1/2 at 2^128, so the level is category 1 at best. Statement/Quantum has the
quantum bounds. -/

noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Result Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate aggregate_flat_verify
open Aggregate.Iop (Word)
open Aggregate.Reader (Val)
open Aggregate.Flat (Addr addr form byDigest byExtraction digestSystem error)
open Aggregate.Flat.Ring (Stream)
open Fips204 (real)

/-- **Refinement.** These calls return on all bytes, formatted on texts of 2^30 bytes at most, and give the verdict of
Statement/Object, whose last test is the model's check.
Frames are one to one, and each function frames some hash and streams. -/
def Claim : Prop := Holds ∧ HoldsBytes ∧ Listed ∧ Formats ∧ Verifies ∧ cells.withStreams.Apart ∧ Kept ∧ Framed

/-! ## The game -/

/-- The inputs of a check. -/
structure Play where
  list : Slice (Array U8 1952#usize)
  small : Bool
  messages : statement.held.Messages
  object : Slice U8
/-- The keys as bytes. A list that is too long to hold counts as empty. -/
def Play.keys (y : Play) : List Bytes := if y.list.length ≤ 1024 then y.list.val.map fun k => bytes k.val else []
/-- The code holds the keys and checks the object, with a digest or without. It gives the pairs at the returned indices. -/
def code (dig : Bool) (h : Sha) (y : Play) : Result (Option (List (Bytes × Bytes))) :=
  letI : Ext := ⟨h, slice Tables.terms, slice Tables.constants⟩
  let serial : run.Runner Unit := ⟨⟩
  let kind : pins.level1.Kind := match dig, y.small with
    | true, false => .WithDigest | true, true => .WithDigestSmall | false, false => .NoDigest | false, true => .NoDigestSmall
  Std.bind (keys.Held.hold serial y.list ()) fun
    | .Err _ => ok none
    | .Ok kept => Std.bind (held.level1.verify own serial kind kept y.messages y.object ()) fun
      | .Err _ => ok none
      | .Ok indices => ok (some (indices.val.map fun i => (y.keys.getD i.val [], textOf y.messages i.val)))
/-- The inputs as a statement and a proof of the model. -/
def Play.plain (y : Play) := plainOf y.keys (textOf y.messages) (bytes y.object.val) y.small
@[inherit_doc Play.plain]
def Play.shown (y : Play) := shownOf y.keys (textOf y.messages) (bytes y.object.val) y.small
/-- **The whole run.** The code accepts exactly where the keys can be held and the verdict accepts. -/
def Refined : Prop := ∀ dig h G T, cells.withStreams.Frames h (both G T) → ∀ y : Play,
  let o := bytes y.object.val; let s := signersOf y.keys.length o
  code dig h y = ok (if Holdable y.keys ∧ verdict y.keys.length o (countOf y.messages) (dig → Placed T y.keys s)
      (if dig then Accepts G (digestSystem.verify (Streams.matrices Aggregate.Flat.Ring.source T, y.shown.1) y.shown.2)
        else Accepts G (Aggregate.Flat.system.verify y.plain.1 y.plain.2)) = .accepted
    then some ((s.sort (· ≤ ·)).map fun i => (y.keys.getD i [], textOf y.messages i)) else none)
/-- The form that is read by extraction, under the pairs of the streams T. -/
abbrev extracted (b : Fips204.Bound) (T : Addr → Stream) :=
  byExtraction b digestSystem id (Streams.matrices Aggregate.Flat.Ring.source T)

/-- **The game carries, for adversaries that call the model's hash.** The code runs on the function that G, the streams
and any r give. Nothing is claimed for calls of SHA-512 on bytes in superposition. -/
def Carried : Prop := ∀ b U (r : Sha),
  let sha (G : In → Val) (T : Addr → Stream) := cells.withStreams.patch (both G T) r
  (∀ [Fintype (form b).proof.In] T (A : OnCells (form b) U Play), onCells (F := form b) (code false) (fun G _ => sha G T) A ≤
    advantage (A.model Play.plain).machine) ∧
  (∀ [Fintype (byDigest b digestSystem).proof.In] (A : OnCells (byDigest b digestSystem) U Play),
    onCells (F := byDigest b digestSystem) (code true) sha A ≤
    advantage (A.model Play.shown).machine) ∧
  ∀ T [Fintype (extracted b T).proof.In] (A : OnCells (extracted b T) U Play),
    onCells (F := extracted b T) (code true) (fun G _ => sha G T) A ≤
    advantage (A.model Play.shown).machine

section
variable [Fintype (Slice U8)] [Fintype Block] {b : Fips204.Bound} {U : ℕ}
/-- The model's adversaries for one that calls SHA-512. With no digest, it draws the streams with all other inputs. -/
def plainly (A : OnBytes (form b) U Play) : (form b).Adversary U := fun pk _ _ =>
  relayed Play.plain cells (fun c => call (Sum.inl c)) (fun c => padded <$> call (Sum.inr c)) A pk
/-- By the digest, it reads the streams on demand. -/
def reading (A : OnBytes (byDigest b digestSystem) U Play) : Lazy.Reader (byDigest b digestSystem) U := fun pk _ =>
  relayed Play.shown cells.withStreams (fun c => call (Sum.inl (Sum.inl c)))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => padded <$> call (Sum.inl (Sum.inr α))) A pk
/-- By extraction, the streams are fixed. -/
def fixed (T : Addr → Stream) (A : OnBytes (extracted b T) U Play) : (extracted b T).Adversary U := fun pk _ _ =>
  relayed Play.shown cells.withStreams (fun c => call (Sum.inl c))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) A pk
end

/-- **The bounds on the code,** for classical adversaries that call SHA-512, as a random oracle on byte strings, n times.
With no digest they take EUF-CMA alone. By the digest they take ring-LWE and 2^-276 a key as well, where each tester asks
for n + 1,024 samples at most and each forger makes as many streams. By extraction they hold for each fixed table of
streams, which the forger holds, and take EUF-CMA alone. The forgers with no digest and by extraction, and the first
testers, decode one list in under 2^95 gates. The one form that does not pays the error U times. -/
def Bound : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block],
  let Γ := mldsa65 real b
  (∀ A : OnBytes (form b) U Play, (∀ pk, (A pk).Calls (·.isRight) n) → onBytes (code false) id A ≤
    error n + ∑ u, Γ.euf .closed (forger (plainly A).machine (fun _ => ()) (· = u) u)) ∧
  (∀ A : OnBytes (byDigest b digestSystem) U Play, (∀ pk, (A pk).Calls (·.isRight) n) →
    let P := Streams.pointwise Aggregate.Flat.Ring.source Addr; let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    let test u good r := Lazy.mix flatRing r
      (Streams.written Aggregate.Flat.Ring.source (Lazy.tester P Aggregate.Flat.Shown.places (reading A) (aim u) (· = u) good))
    let uf (u : Fin U) := Γ.euf .closed (Lazy.forger P Aggregate.Flat.Shown.places (reading A) (aim u) (· = u) u)
    (onBytes (code true) id A ≤ error n + ∑ u, (∑ r, Lazy.lwe flatRing (test u digestSystem.rel r) + uf u + 1 / 2 ^ 276)) ∧
    (onBytes (code true) id A ≤ ∑ u, (∑ r, Lazy.lwe flatRing (test u ⊤ r) + uf u + (error n + 1 / 2 ^ 276))) ∧
    ∀ u, (∀ good r, (test u good r).Calls (fun _ => true) (n + 1024)) ∧
      ∀ pk k, (Lazy.forging P Aggregate.Flat.Shown.places (reading A) (aim u) (· = u) u pk k).Calls (·.isRight) (n + 1024)) ∧
  ∀ T (A : OnBytes (extracted b T) U Play), (∀ pk, (A pk).Calls (·.isRight) n) → onBytes (code true) (withStreams T) A ≤
    error n + ∑ u, Γ.euf .closed (forger (fixed T A).machine (fun _ => ()) (· = u) u)
/-- **The bound by extraction with all of SHA-512 random.** Each forger draws the table of streams whole,
2^79.4 bytes, beside the function on all other byte strings. No lemma draws either on demand. -/
def Averaged : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block] (A : OnBytes (byDigest b digestSystem) U Play),
  (∀ pk, (A pk).Calls (·.isRight) n) → onBytes (code true) id A ≤ error n + ∑ u, (mldsa65 real b).euf .closed
    (drawing fun T => forger (fixed T (A.moved id _)).machine (fun _ => ()) (· = u) u)
/-- **Extraction.** After n classical calls, under each table of streams, the code accepts with a chance of at most the error unless
the model's extractor reads from the log a signature for each set index on its message, or digits that give these and
open the digest. A may make keys and signatures itself, since these call no SHA-512.
The calls of provers count among the n, and Verifies makes the returned indices the set ones. -/
def Counted : Prop := ∀ n T [Fintype In] [Fintype (Slice U8)] [Fintype Block] (A : Prog (Slice U8) (fun _ => Block) Play),
  A.Calls (fun _ => true) n → let M := Streams.matrices Aggregate.Flat.Ring.source T
  missed (w := 110) cells T (code false) (fun y => Aggregate.Flat.system.verify y.plain.1 y.plain.2)
    (fun y log => y.plain.1.Holds (Aggregate.Flat.system.extract log y.plain.1 y.plain.2)) A ≤ error n ∧
  missed (w := 110) cells T (code true) (fun y => digestSystem.verify (M, y.shown.1) y.shown.2)
    (fun y log => y.shown.1.Holds M (digestSystem.extract log (M, y.shown.1) y.shown.2)) A ≤ error n

end Refine.Flat
