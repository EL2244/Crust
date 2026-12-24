import Refine.Nunatak.Proof.Keygen.Import
import Refine.Nunatak.Proof.Keygen.ImportHonest
import Refine.Nunatak.Proof.Keygen.Owner
import Refine.Nunatak.Proof.Keygen.Relay
import Refine.Nunatak.Proof.Keygen.Seal
import Refine.Nunatak.Proof.Keygen.Start
/-! # The import -/
namespace Refine.Nunatak.Keygen

theorem imports [nunatak.Ext] {H : Hashes} (R : Runs H) : Imports H :=
  ⟨split_spec R, start_spec R, imports_advance R, imports_finish R, imports_length R, imports_outbound R, imports_relay R,
    seals_of R below_q_spec⟩
theorem imported : Imported := fun _ _ H R => ⟨imports R, Honest.Import.importCompletes R (imports R), Honest.Import.splits H, owner_names⟩

end Refine.Nunatak.Keygen
