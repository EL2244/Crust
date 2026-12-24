import Common.Hops.Proof.Eval
import Common.Hops.Statement.ExpandA
import Common.Tools.Prog
import Fips204.Statement.Algorithms
import Rust.MoulinCore.Funs
import Shared.Games.Signatures.FormatHint
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Shared.Ntt.Spec
open Common Shared.Games.Strong.HintBytes
/-! # Keys, matrices, challenges and signatures of ML-DSA-65 -/
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
section
open Aeneas Aeneas.Std Shared.Games Shared.Games.Rust
open Common.ExpandA (rej taken)
namespace Fips
variable {n : ℕ}
/-- The transform, and its inverse, on each polynomial of a vector. -/
def nttVec (v : Vec n Fq) : Vec n Fq := fun c => Ntt.ntt (Ntt.elt v c.divNat) c.modNat
def inttVec (v : Vec n Fq) : Vec n Fq := fun c => Ntt.intt (Ntt.elt v c.divNat) c.modNat
end Fips
/-- The 30 entries of A in a row, row by row. -/
def Fips.flat (A : Mat) : Vec (6 * 5) Fq := fun x => A x.divNat.divNat x.divNat.modNat x.modNat
/-- The value m holds the seed rho and the transform of each entry of A. -/
def MatrixIs (m : fips.Matrix) (rho : Fin 32 → Fin 256) (A : Mat) : Prop :=
  Rust.fixed 32 m.rho.val = rho ∧ Below q m.entries.val (Fips.nttVec (Fips.flat A))
/-- The value ch holds the transform of the challenge c. -/
def Fips.ChallengeIs (ch : fips.Challenge) (c : Fin 256 → ℤ) : Prop := Below q ch.val (Ntt.ntt fun k => (c k : Fq))
/-- The value k holds A, the whole vector T, and the bytes of the public key that they give. -/
def PublicKeyIs (k : fips.PublicKey) (rho : Fin 32 → Fin 256) (A : Mat) (T : Vec 6 Fq) : Prop :=
  MatrixIs k.matrix rho A ∧ Below q k.t.val T ∧ Rust.bytes k.bytes.val = (⟨rho, A, high T⟩ : PK).encode
namespace Fips
/-- The input of SHAKE128 for the entry of A in row r and column s: rho, and then s and r in one byte each (ExpandA,
Algorithm 32 of FIPS 204). -/
def entryInput (rho : Fin 32 → Fin 256) (r : Fin 6) (s : Fin 5) : Bytes := List.ofFn rho ++ [.ofNat 256 s, .ofNat 256 r]
/-- SHAKE128 gives the matrix A at the seed rho: at the input of each entry, its first 1,344 bytes hold at least 256 values
below q, and the first 256 of them (RejNTTPoly, Algorithm 30) are the transform of that entry. -/
def Expands (X : moulin_core.Ext) (rho : Fin 32 → Fin 256) (A : Mat) : Prop :=
  ∀ r s, ∃ x : ExpandA.Stream, (∀ i : Fin 1344, X.shake128 (entryInput rho r s) i = x i) ∧ 256 ≤ (taken x).length ∧
    rej x = Ntt.ntt (A r s)
end Fips
end
section
open Classical Shared.Games
/-- H of FIPS 204 at 256 bytes: the first 256 bytes of SHAKE256. -/
def _root_.moulin_core.Ext.H (X : moulin_core.Ext) (y : Bytes) : Out := fun i => X.shake256 y i.val
namespace Fips
variable (H : Bytes → Out)
/-- The message representative. -/
def muOf (pk : PK) (M : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ M))
/-- A z - c t1 2^13. -/
def nearOf (pk : PK) (ct : Bytes) (z : Vec 5 Fq) : Vec 6 Fq :=
  pk.A.app z - scale (sampleInBall (H ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
/-- The verifier's test on mu and a decoded signature. -/
def Accepts (pk : PK) (mu : Bytes) (s : Sig) : Prop := size (centred s.z) < 524288 - 196 ∧
  s.ct = take 48 (H (mu ++ w1Encode fun i => useHint (s.h i) (nearOf H pk s.ct s.z i)))
/-- The signature with a hint at each place where the verifier's high bits differ from w1. -/
def hintedSig (pk : PK) (ct : Bytes) (z : Vec 5 Fq) (w1 : Vec 6 (ZMod 16)) : Sig :=
  ⟨ct, z, fun i => decide (useHint false (nearOf H pk ct z i) ≠ w1 i)⟩
end Fips
/-- sigDecode (Algorithm 27), which refuses each false form. -/
noncomputable def sigOf : Bytes → Option Sig := Shared.GamesMoulin.Strong.sigDecode
end
open Shared.Games Shared.Games.Strong
/-- sigEncode (Algorithm 26). -/
def sigEncode (s : Sig) : Bytes :=
  Fips204.sigEncode Fips204.ml65 s.ct (Standard.polys (centred s.z)) (Standard.polys s.h)
end Refine.Moulin
