import Refine.Nunatak.Proof.Keygen.Bind.Calls
import Refine.Nunatak.Proof.Keygen.Bind.Names
import Refine.Nunatak.Proof.Keygen.Bind.Drives
/-! # The binding of a run, from the claims on its four calls -/
namespace Refine.Nunatak.Keygen

theorem bound_of
    (G : ∀ [nunatak.Ext] {H : Hashes}, Runs H → ∀ own,
      BindCalls H (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles)
    (J : ∀ [nunatak.Ext] {H : Hashes}, Runs H → ∀ own K,
      BindCalls H (HoldsImport H own K) (fun _ st => importNext H own K st) 4 fun _ => 0) : Bound :=
  fun _ _ H R => ⟨G R, J R, names H, Drive.drives_of R (G R) (J R)⟩
theorem bound : Bound := bound_of (fun R own => bindCalls R own) fun R own K => importBindCalls R own K

end Refine.Nunatak.Keygen
