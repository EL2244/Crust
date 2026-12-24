import Refine.MoulinMajorityFull.Proof.FipsMath
import Rust.MoulinMajorityFull.Types.Fips
import Rust.Std.SpecFuns
/-! # How the values of fips.rs are read

Each word of a value holds the least residue mod q. -/
open Common
open Rust
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Shared.Games Shared.Games.Rust moulin_majority_full

/-- The 30 ring elements of a matrix, row by row, as one vector. -/
def Fips.flat (A : Mat) : Vec (6 * 5) Fq := fun x => A x.divNat.divNat x.divNat.modNat x.modNat
/-- The value m holds ρ and the transforms of the elements of A. -/
def MatrixIs (m : fips.Matrix) (rho : Fin 32 → Fin 256) (A : Mat) : Prop :=
  _root_.Rust.fixed 32 m.rho.val = rho ∧ Below q m.entries.val (Fips.nttVec (Fips.flat A))
/-- The value ch holds the transform of the challenge c. -/
def Fips.ChallengeIs (ch : fips.Challenge) (c : Fin 256 → ℤ) : Prop := Below q ch.val (Ntt.ntt fun k => (c k : Fq))
/-- The value k holds ρ and the matrix A, the whole vector T, and the encoded key of ρ and the high part of T. -/
def PublicKeyIs (k : fips.PublicKey) (rho : Fin 32 → Fin 256) (A : Mat) (T : Vec 6 Fq) : Prop :=
  MatrixIs k.matrix rho A ∧ Below q k.t.val T ∧ bytes k.bytes.val = (⟨rho, A, high T⟩ : PK).encode
end Refine.MoulinMajorityFull
