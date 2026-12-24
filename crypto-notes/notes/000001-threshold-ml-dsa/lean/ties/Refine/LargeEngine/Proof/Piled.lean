import Refine.LargeEngine.Proof.Supply.Mix
namespace Refine.LargeEngine.Proof
open Supply
theorem piled_holds : Piled := fun B ρ L t count first hp =>
  have : Laws B (Pool.mk t ρ count.val first.val).ρ := L
  ⟨fun columns h => new_spec B hp count first columns rfl rfl h, fun _ _ _ hd => ⟨words_spec B hp hd.sizes.1, mix_spec B hp hd, fun j hj =>
    ⟨deals_spec B hp hd.sizes.2.1 hd.sizes.2.2 j hj, fun hj' => ⟨fun c x _ hc hx => add_one B hp hd j c hj hj' hc x hx,
      fun x _ hx hc hw => add_all_spec B hp hd j hj hj' x hx hc hw⟩⟩⟩⟩
end Refine.LargeEngine.Proof
