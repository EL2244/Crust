import Aggregate.Flat.Statement.DigestGames
import Aggregate.Flat.Statement.DigestRounds

/-!
# Flat Moraine with a digest, at 142 bits a round

The check is that of the form with no digest, with the digest among the known words and its rounds beside the others.
The level (category 1), the model and the limits are those stated there, and the oracle is independent of the streams.
The check refuses two signers with one address, as the form does. That valid signatures and a digest of their digits give
an accepted proof is stated beside `Accepted`.
-/

noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Reader Digest.Family
open Aggregate.Circuit.Rounds.Prot (check)

/-- What the rounds read of the matrices, the signers' keys and the words of the digest. -/
def digestedOf (T : Table) (P : Pub) (rounded : Bool) (key : ℕ → Bytes) (ct : List Word) : Digested where
  toPub := P
  rounded := rounded
  mat h j t := if j < P.s then T (addr (key j)) (half h) 0 (.ofNat _ t) else 0
  shown := coefficient rounded ct
/-- The words of a digest. -/
def digestWords (rounded : Bool) : ℕ := if rounded then 1920 else 5248
/-- The same data, read from the byte, the words of the keys and the first message. -/
def digestOf (T : Table) (b : ℕ) (y : ℕ × ℕ × List Lv) (keys m : Words Nw) : Digested :=
  digestedOf T (pubOf y keys m) (b < 208) (keyOf keys m)
    ((m.1.drop (10 + ((m.at 8).val + 63) / 64 + 8 * countOf m)).take (digestWords (b < 208)))
/-- The eight systems. Bytes 198 to 203 round the digest, and bytes 218 and 219 do not. The openings are those of the
systems with no digest. -/
def withDigest (T : Table) : Suite where
  systems := systems.map (fun x => (x.1 - 32, x.2.1, x.2.1 / 2 + 2, x.2.2.2)) ++
    (systems.drop 4).map fun x => (x.1 - 16, x.2.1, x.2.1 / 2 + 2, x.2.2.2)
  steps y := (digestedOf 0 (pub y 0 (fun _ => []) 0) false (fun _ => []) []).steps
  grinds y := (digestedOf 0 (pub y 0 (fun _ => []) 0) false (fun _ => []) []).grinds
  slots b m := countOf m + if b < 208 then 10 else 0
  front b y l m := check (digestOf T b y l m).Ok (digestOf T b y l m).front
  holds b y l m := (digestOf T b y l m).Holds

namespace Shown
variable (T : Table) (x : Shown)
/-- The slots in use, the byte of the system, the known words and the data of the rounds. -/
def slots : ℕ := #x.signers + if x.rounded then 10 else 0
@[inherit_doc slots]
def byte : Cls := .ofNat _ (192 + (if x.rounded then 0 else 16) +
  (if x.slots ≤ 64 then 6 else if x.slots ≤ 256 then 8 else 10) + x.small.toNat)
@[inherit_doc slots]
def known (id : Val) : List Word := x.toClaim.known id ++ x.ct
@[inherit_doc slots]
def data (y : ℕ × ℕ × List Lv) : Digested := digestedOf T (x.toClaim.data y) x.rounded (fun j => x.key (x.index j)) x.ct
/-- The check once the keys are hashed to `id`. -/
def verify (proof : List Word) (id : Val) : Calls (Option Tx) :=
  if x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧ x.ct.length = digestWords x.rounded then
    (withDigest T).run x.byte (fun y => (x.data T y).front) x.slots (x.known id) proof else .ret none
end Shown

/-- The check with its relation and its extractor, on one copy of the hash. -/
abbrev digestCore : Outer.Check Srt (Table × Shown) where
  Wit := ℕ → Digits flatRing
  Pf := List Word
  rel y := y.2.Holds y.1
  list y := y.2.words
  name y _ id := .round y.2.byte 0 0 (cut (y.2.known id))
  rest y proof id := (· ≠ none) <$> Outer.prog (y.2.verify y.1 proof id)
  extract log record y proof := let slots := (withDigest y.1).found log record y.2.words (y.2.verify y.1 proof)
    fun i => digitsOf (Decode.blk (slots (y.2.rank i)))
/-- The check on the hash, with the calls of `compiled`, and the proof system. -/
abbrev digestCompiled := digestCore.named (·.2.hashes) cv
@[inherit_doc digestCompiled]
def digestSystem : ProofSystem (Table × Shown) := digestCompiled.system

/-- The error after `q` calls in superposition in `d` layers and `n` classical calls. The check has at most 378 rounds.
The classical error is `error`. -/
def digestQuantumError (a e : ℝ) (q d n : ℕ) : ℝ := Chains.yFR (nums 378) q d (n + 2048) ((n + 2048) / 2 ^ 142) a e ^ 2
/-- **Extraction under each table of matrices,** for classical and for quantum provers. -/
def DigestExtracts : Prop := ∀ T, (digestSystem.on (Under T)).Extracts error ∧
  ∀ [Fintype digestSystem.In] [AddCommGroup digestSystem.Out] (a e : ℝ), 0 < a → 0 < e →
    Quantum.QExtracts (digestSystem.on (Under T)) digestCompiled.extract (digestQuantumError a e)
/-- **The bounds,** by the digest and by extraction. -/
def DigestBound : Prop := ∀ b, DigestBounds b digestSystem id error ∧ DigestOnDemand b digestSystem error ∧
  ∀ [Fintype digestSystem.In] [AddCommGroup digestSystem.Out] (a e : ℝ), 0 < a → 0 < e →
    DigestQuantumBounds b digestSystem id digestCompiled.extract (digestQuantumError a e)

end Aggregate.Flat
