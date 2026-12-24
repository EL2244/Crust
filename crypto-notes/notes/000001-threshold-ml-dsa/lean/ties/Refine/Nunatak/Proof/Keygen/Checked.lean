import Refine.Nunatak.Proof.Keygen.Proofs
import Refine.Nunatak.Proof.Check.All
/-! # The check holds over Fq11 -/
namespace Refine.Nunatak.Keygen

theorem checked [nunatak.Ext] {H : Hashes} (R : Runs H) : Checked :=
  have L := Eleven.fqLaws R.belowQ
  ⟨L, Check.checks _ _ L⟩

end Refine.Nunatak.Keygen
