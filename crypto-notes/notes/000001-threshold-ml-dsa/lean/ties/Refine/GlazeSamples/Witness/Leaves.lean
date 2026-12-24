import Refine.GlazeSamples.Proof.Leaves
/-! # The premises on the sums over leaves are met -/
noncomputable section
namespace Refine.GlazeSamples.Leaves
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples

/-- On the laws of this layer, the code makes a label and gives two sums of three entries over five nodes with the weights -32 and 31. -/
theorem met [L : Laws] : ∃ (p : _) (r : Array setup.leaves.Sums 2#usize), setup.leaves.label (Array.repeat 64#usize 1#u8) 2#usize 3#usize 0#u8 = .ok p ∧ ∃ out,
    setup.leaves.sums p (Array.repeat 160#usize 7#u8).to_slice (Array.repeat 5#usize 9#u64).to_slice
      (Array.repeat 5#usize (Array.make 2#usize [(-32)#i32, 31#i32])).to_slice 3#usize out = .ok r ∧
    ∀ s ∈ r.val, ∃ long masks, SumsAre s long masks ∧ long.length = 3 ∧ masks.length = 4 := by
  obtain ⟨p, e, hp⟩ := spec_imp_exists (L.label (Array.repeat 64#usize 1#u8) 2#usize 3#usize 0#u8)
  obtain ⟨s, -, -⟩ := spec_imp_exists L.empty
  obtain ⟨r, e', hr⟩ := spec_imp_exists (L.sums (Array.repeat 160#usize 7#u8).to_slice (Array.repeat 5#usize 9#u64).to_slice
    (Array.repeat 5#usize (Array.make 2#usize [(-32)#i32, 31#i32])).to_slice 3#usize (Array.repeat 2#usize s) hp (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [Array.repeat]))
  refine ⟨p, r, e, _, e', fun z m => ?_⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem m
  exact ⟨_, _, hr k z hk, by simp, by simp⟩

end Refine.GlazeSamples.Leaves
