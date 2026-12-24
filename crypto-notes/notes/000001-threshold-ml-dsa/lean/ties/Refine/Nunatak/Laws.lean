import Refine.Nunatak.Statement.JoinedKmac
import Refine.Nunatak.Statement.Total
import Refine.Nunatak.Proof.JoinedKmac.Designed
import Refine.Nunatak.Proof.Joins.Keygen
import Rust.NunatakExt.Funs
/-! # Laws on outside calls, for the crate's own bodies -/
noncomputable section
namespace Refine.Nunatak.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust

/-- The constants of ext.rs are those that `KemRuns.sizes` and `Keygen.Runs.sizes` name. -/
theorem sizes : nunatak_ext.ext.EK_LEN = 1568#usize ∧ nunatak_ext.ext.CT_LEN = 1568#usize := by
  unfold nunatak_ext.ext.EK_LEN nunatak_ext.ext.CT_LEN; exact ⟨rfl, rfl⟩

/-- With the crate's own hashes, any two calls expand keys alike and hash a batch alike, whatever ML-KEM answers in each. -/
theorem same (kem kem' : nunatak.Ext) : SameSeeds (made kem) (made kem') ∧ SameHashes (made kem) (made kem') :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The crate's calls for streams and names are KMACXOF256 and SHA3-512 as the design frames them, and for all hashes of the design,
which `keygenBodies` gives, the records of the bounds at KMAC meet `Expands`. -/
theorem expands :
    (∀ k s l n, nunatak_hash.hash.stream k s l n ⦃ st => Mldsa.Gives st (prf (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄) ∧
    (∀ x, nunatak_hash.hash.sid x ⦃ r => bytes r.val = Fips204.Keccak.sha3 64 (bytes x.val) ⦄) ∧
    ∀ H pk en de, Keygen.IsDesign H pk en de → Keygen.Game.Expands H (Joined.kmacJoint H) :=
  ⟨bodies.1.stream, bodies.1.sid, fun _ _ _ _ d =>
    Joined.expands_design d.str (fun x _ => by rw [d.sha]; simp [Fips204.Keccak.sha3]) _ fun _ => rfl⟩
end Refine.Nunatak.Laws
