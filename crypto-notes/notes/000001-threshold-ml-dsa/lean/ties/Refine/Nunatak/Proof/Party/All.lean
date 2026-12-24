import Refine.Nunatak.Proof.Party.First
import Refine.Nunatak.Proof.Party.Second
import Refine.Nunatak.Proof.Party.Abandon
import Refine.Nunatak.Proof.Party.Keep
import Refine.Nunatak.Proof.Party.Forget
/-! # The party refines the model -/
namespace Refine.Nunatak

theorem parties : Parties := fun w _ O K p R => ⟨begins O K p, fun c _ _ _ T =>
  ⟨calls_sign w R T, calls_signing w R T, Second.calls_cosign w R c T, fun _ _ => rfl, calls_abandon T,
    calls_discard T, calls_forget T, calls_approve T.1.number, calls_drop T, fun _ _ _ _ _ P => calls_keep T P⟩⟩

end Refine.Nunatak
