import Refine.OutsideTables.Proof.Draw.Batch
namespace Refine.OutsideTables.Proof

theorem draws_holds : Draws := fun _ _ R _ hk => ⟨Draw.locks_spec R hk, fun _ _ rid without row sv f => Draw.batch_spec R hk row sv f rid without⟩

end Refine.OutsideTables.Proof
