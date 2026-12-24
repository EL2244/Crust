import Refine.SeedEngine.Proof.K.Bytes
import Refine.SeedEngine.Proof.K.Basis
import Refine.SeedEngine.Proof.K.Pack
/-! # The field K -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

theorem inK : InK := fun a b s e i =>
  ⟨elK_zero, elK_one, elK_gen, plusK_spec a b, timesK_spec a b, squareK_spec a, powerK_spec a e, inverseK_spec a, nodeK_spec i,
    is_nodeK_spec a, basisK_spec i a, add_productK_spec s a b, reduceK_spec s, decodeK_spec, encodeK_spec a,
    fun st _ _ h => drawK_spec st h⟩

end Refine.SeedEngine.Proof
