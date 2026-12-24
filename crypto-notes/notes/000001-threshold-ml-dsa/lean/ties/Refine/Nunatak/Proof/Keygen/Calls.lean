import Refine.Nunatak.Proof.Keygen.Checked
import Refine.Nunatak.Proof.Keygen.Finish
import Refine.Nunatak.Proof.Keygen.Hello
import Refine.Nunatak.Proof.Keygen.Kem
import Refine.Nunatak.Proof.Keygen.Relay
import Refine.Nunatak.Proof.Keygen.RoundsFour
/-! # The calls of key generation -/
namespace Refine.Nunatak.Keygen

theorem calls [nunatak.Ext] {H : Hashes} (R : Runs H) : Calls H :=
  ⟨calls_new R, calls_advance R fun s l => if one : s ≤ 1 then acts_first R one else acts_late R (checked R) (by omega) l,
    calls_finish R, calls_length R, calls_outbound R, calls_relay R⟩

end Refine.Nunatak.Keygen
