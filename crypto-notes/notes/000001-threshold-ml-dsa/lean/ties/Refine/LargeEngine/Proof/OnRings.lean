import Refine.LargeEngine.Proof.OnRings.Basis
import Refine.LargeEngine.Proof.OnRings.Split
/-! # The calls on top of the trait Check -/
namespace Refine.LargeEngine
open Aeneas.Std.WP Calls

theorem onRings_holds : OnRings := fun C _ _ _ =>
  ⟨minus_spec C, fun a x h => ⟨split_spec C a x h, vanishes_spec C a x h⟩,
    fun a f h => ⟨fun p v => embed_spec C a p f v h, fun p y => scale_spec C a p f y h, fun b g m => join_spec C a b m f g h⟩,
    fun n hn => spec_mono (denominators_spec C n hn) fun d h =>
      ⟨h.2.1, fun a x => basis_spec C d.deref a n.val x (by rwa [Rust.deref_val])⟩⟩

end Refine.LargeEngine
