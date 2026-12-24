import Refine.Nunatak.Proof.Signer.Exchange
import Refine.Nunatak.Proof.Signer.All
/-! # The calls of a signer -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}

theorem signs : Signs := fun W _ _ _ _ _ _ R h => exchanges W R (methods W R proofs) h

end Refine.Nunatak.Engine.Exchange
