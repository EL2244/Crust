import Refine.Nunatak.Proof.Keygen.Calls
import Refine.Nunatak.Proof.Keygen.Honest
import Refine.Nunatak.Proof.Keygen.Reads
import Refine.Nunatak.Proof.Keygen.Share
import Refine.Nunatak.Proof.Party.Drop
/-! # Key generation refines the model -/
namespace Refine.Nunatak.Keygen

theorem generates : Generates := fun _ _ H R =>
  ⟨Eleven.fqLaws, calls R, shares (fun O K p => begins O K p) H, Honest.completes R (calls R) (reads H), reads H⟩

end Refine.Nunatak.Keygen
