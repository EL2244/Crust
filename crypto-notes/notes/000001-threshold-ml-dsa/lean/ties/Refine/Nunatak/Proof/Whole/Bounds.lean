import Refine.Nunatak.Proof.Whole.Top
import Nunatak.Engine.Main
/-! # The bounds on the code, from Carried and the engine's theorems -/
namespace Refine.Nunatak.Whole
open _root_.Nunatak.Engine

theorem bounds_of (a : Carried) : Reduced ∧ ReducedKmac ∧ Secure :=
  ⟨reduced_of a wireBounded', reducedKmac_of a boundedKmac', secure_of a wireUnforgeable' wireStrongUnforgeable' badBound'⟩

end Refine.Nunatak.Whole
