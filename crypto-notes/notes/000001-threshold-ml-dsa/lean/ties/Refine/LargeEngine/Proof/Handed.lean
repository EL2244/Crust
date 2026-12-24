import Refine.LargeEngine.Proof.Handed.Hand
namespace Refine.LargeEngine.Proof
open Slices large_engine
theorem handed_holds : Handed := ⟨fun _ => by
  simp [supply.Fits.Insts.CoreDefaultDefault.default, supply.Turns.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, FitsOk, TurnsOk], fun B _ _ _ _ shift v fr use gate hs =>
  ⟨fun _ count _ _ _ _ _ _ hf hl hx hy feeds => hand_spec B v fr use gate shift count hs hf hl hx hy feeds,
    fun _ me _ _ _ _ ht hl hme hr => turns_take B v fr use gate shift me hs ht hl hme hr⟩⟩
end Refine.LargeEngine.Proof
