import Refine.Nunatak.Proof.Dealer.Top
import Refine.Nunatak.Proof.Check.All
import Refine.Nunatak.Proof.CheckGf
/-! # The dealer's side of the engine -/
namespace Refine.Nunatak.Engine

theorem dealt : Dealt := ⟨readsNamed, ⟨forms, deals (Check.checks _ _ Check.gf_laws.1) Check.gf_laws⟩⟩

end Refine.Nunatak.Engine
