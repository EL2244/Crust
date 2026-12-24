import Refine.RimeStamped.Witness.Toy
/-! # The toy values at 3 of 4 -/
namespace Rime.Mldsa87.StampedTie.Witness
open Common Finset Rime.Lemmas.Sampler
attribute [local irreducible] gaussianSample keyCheckOne
theorem toyThree_core : gaussianSample (32 * 77300000, 1) (77300000, 1) (fun _ _ => 255) = some (fun _ => -94122, fun _ => -17194) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyThree_free : gaussianSample (1630000000, 1) (24300000, 1) (fun _ _ => 255) = some (fun _ => -77222, fun _ => -9398) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyThree_column : gaussianSample (57500, 1) (863, 1) (fun _ _ => 255) = some (fun _ => -470, fun _ => -59) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyThree : Toy rowThree (-94122) (-17194) (-77222) (-9398) :=
  ⟨List.mem_of_getElem? (i := 5) rfl, gauss_zero 311 (.inr rfl), check_zero _ _ _ _ (by decide), toyThree_core, toyThree_free,
    Option.isSome_of_eq_some toyThree_column, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Rime.Mldsa87.StampedTie.Witness
