import Refine.GlazeProof.Statement.Sound
import Rust.GlazeProof.Funs
/-! # The verifier of glaze-proof computes its specification

The crate glaze-proof is translated to Lean by Charon and Aeneas (Rust.GlazeProof), down to Keccak-p in the crate mldsa.
Verifies says that verify computes the verdict of Statement/Verifier at cSHAKE256, with the kind of refusal, on a machine
with words of 64 bits, for all proofs below 2^32 bytes and all statements that meet InputOk. It never panics. It runs without end exactly where a challenge that is drawn by rejection does not
exist. Statement/Relation lists the constraints that the verifier tests, and Statement/Sound says what they give.

What the claims leave open:
* **Soundness of the argument.** No claim says that a proof which this verifier accepts has a witness. Extracts names that
  step. Glaze.Game proves it, as Lemma P, for a model of the argument with typed random oracles at 192 bits.
  Statement/Game joins the two verifiers on the table that a hash gives, in one direction, and does not carry the bound over.
* **The caller's duties.** verify compares and hashes only the first 48 or 64 bytes of the block's digest. It checks
  neither the digest of the leaf, nor the root of the pool, nor the toss.
* **The lift of the score.** Its equation holds modulo P. No claim lifts the test on the window to the integers.
* **The prover.** prove, leaf and block_commit are outside calls here. Refine.Glaze.Laws.prover bounds their bodies; completeness and zero knowledge lie outside.
* **The numbers of the two sets.** Params::level192 and level228 hold them as constants, and only a test derives the counts, in floating point.
* **The rotation and the rows.** Integers, Forced and Total ask for a well-formed statement and for the bound on the rotation.
  Forced and Total also ask for the scale, half_b2 and the ends of the shells as in AtRow, and Tight for three ranges. The
  claims Refine.Glaze.ownParts and Refine.Glaze.listedParts put the rows of the crate glaze under these premises. The game's bound on the rotation, Tame, is a little weaker than Bounded.
* **A run.** No proof shows that the code accepts a proof at cSHAKE256. A test runs the translated verifier and prover on
  recorded proofs (test/glaze-proof-run.sh).
* **Tools and machine.** The compiler, the translators, the models of Rust's library, allocation, timing and wiping. -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_proof

/-- The two parameter sets. -/
def levels : List Level := [level192, level228]

/-- **verify**, on a machine with words of 64 bits, for proofs below 2^32 bytes. -/
def Verifies : Prop := System.Platform.numBits = 64 → ∀ L ∈ levels, ∀ p, ParamsIs p L → ∀ st, InputOk st →
  ∀ pr : Slice U8, pr.length < 2 ^ 32 → Runs (proof.verify p st pr) (verify cshake L (input st) (bytes pr.val)) (· = ·)

/-- **verify refuses all other parameters** as malformed, on any statement and bytes. -/
def Refuses : Prop := ∀ p, (∀ L ∈ levels, ¬ ParamsIs p L) → ∀ st pr, proof.verify p st pr = .ok (.Err .Malformed)

/-- **leaf_digest** returns on all inputs below 2^30 entries. -/
def Digests : Prop := ∀ L ∈ levels, ∀ p, ParamsIs p L → ∀ (context : Slice U8) (place : U64) (values : Slice field.Fp)
  (x : List F) (salt : Slice U8), Holds values.val x → context.length < 2 ^ 30 → values.length < 2 ^ 30 → salt.length < 2 ^ 30 →
  proof.leaf_digest p context place values salt ⦃ d =>
    bytes d.val = leafDigest cshake L (bytes context.val) place.val x (bytes salt.val) ⦄

/-- Two constants of the field are words below P, and nine calls give words below P and compute in F. -/
def Makes : Prop := Canon field.Fp.ZERO ∧ Canon field.Fp.ONE ∧ (∀ x, field.Fp.new x ⦃ r => Canon r ∧ fp r = (x.val : F) ⦄) ∧
  (∀ x : I64, |x.val| < 2 ^ 62 → field.Fp.from_i64 x ⦃ r => Canon r ∧ fp r = (x.val : F) ⦄) ∧
  (∀ x, field.Fp.from_canonical x ⦃ r => (r.isSome ↔ x.val < Moulin.P) ∧ ∀ y ∈ r, Canon y ∧ fp y = (x.val : F) ⦄) ∧
  ∀ a b, Canon a → Canon b →
    field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => Canon r ∧ fp r = fp a + fp b ⦄ ∧
    field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => Canon r ∧ fp r = fp a - fp b ⦄ ∧
    field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => Canon r ∧ fp r = fp a * fp b ⦄ ∧
    field.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => Canon r ∧ fp r = -fp a ⦄ ∧
    field.Fp.inverse a ⦃ r => Canon r ∧ fp r = (fp a)⁻¹ ⦄ ∧ field.Fp.to_u64 a ⦃ r => r.val = (fp a).val ⦄

/-- The claims on the code. -/
def Claim : Prop := Verifies ∧ Digests ∧ Makes ∧ Refuses
/-- The claims on the relation and on the IOP. -/
def Sound : Prop := Integers ∧ Forced ∧ Total ∧ Tight ∧ Paired ∧ Placed ∧ OnColumns ∧ FewChallenges ∧ FewRows

/-! ## Witnesses -/
/-- Both sets have values of Params, and some statement meets InputOk and is well formed. -/
def Premises : Prop := (∀ L ∈ levels, ∃ p, ParamsIs p L) ∧ ∃ st, InputOk st ∧ WellFormed (input st)
/-- Some matrix meets the constraints of a statement under the premises of Forced and of Tight, with a nonzero n1. In the proof
the challenge is 1, kappa is 100 and the rotation has one row, so the statement is not one of the crate glaze. -/
def Satisfiable : Prop := ∃ s w S B top h, AtRow s S B top h ∧ 4000 ≤ S ∧ top ≤ 2 ^ 15 ∧
  |B ^ 2 / 2 - Glaze.unit * h| ≤ 1 / 10 ^ 6 ∧ Meets s w ∧ half 6 < |inner s w|
/-- Under some hash the specification accepts a proof, and it refuses the proof that differs in Q1 alone. In the proof the
digests are constant and the challenges of the combination are zero, so no constraint is tested. -/
def Reached : Prop := ∃ H s B B' m q, decode level192 B = some m ∧ decode level192 B' = some { m with q1 := q } ∧
  verify H level192 s B = some (.Ok ()) ∧ verify H level192 s B' = some (.Err .Relation)
/-- Control: without the bound on the rotation, a matrix meets the constraints while the cut of the inner product wraps
modulo P, with entries of 16 bits in the rotation. -/
def BoundNeeded : Prop := ∃ s w, WellFormed s ∧ (∀ x ∈ s.rotation, |x| < 2 ^ 15) ∧ Meets s w ∧ 9 ^ 6 * half 8 + half 6 < |inner s w|
end Refine.Glaze.Argument
