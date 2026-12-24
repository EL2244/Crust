import Refine.RimeStamped.Witness.Toy
/-! # The toy values at 2 of 3 -/
namespace Rime.Mldsa87.StampedTie.Witness
open Common Finset Rime.Lemmas.Sampler
attribute [local irreducible] gaussianSample keyCheckOne
theorem toyFew_core : gaussianSample (32 * 93200000, 1) (93200000, 1) (fun _ _ => 255) = some (fun _ => -107434, fun _ => -18795) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyFew_free : gaussianSample (2750000000, 1) (51400000, 1) (fun _ _ => 255) = some (fun _ => -103338, fun _ => -13946) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyFew_column : gaussianSample (56000, 1) (1040, 1) (fun _ _ => 255) = some (fun _ => -454, fun _ => -65) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyFew : Toy rowFew (-107434) (-18795) (-103338) (-13946) :=
  ⟨List.mem_of_getElem? (i := 1) rfl, gauss_zero 261 (.inl rfl), check_zero _ _ _ _ (by decide), toyFew_core, toyFew_free,
    Option.isSome_of_eq_some toyFew_column, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Rime.Mldsa87.StampedTie.Witness
