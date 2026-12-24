import Refine.SeedEngine.Proof.Fields
/-! # The rings are those of the table -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Rings

theorem fields : Fields :=
  ⟨isField_K, card_K, order_gen, isField_F, card_F, nodes_K, nodes_F, fun m h => ⟨zeta_root h, fun a ha =>
    ⟨coords_inE h ha, fun b _ => ⟨mulE m a b, mulE_lt h ha b, (inE_mulE h a b).symm⟩, inverse_inE h ha⟩⟩⟩
theorem fields_holds : Fields := fields
theorem faithful_holds : Faithful := faithful

end Refine.SeedEngine.Proof
