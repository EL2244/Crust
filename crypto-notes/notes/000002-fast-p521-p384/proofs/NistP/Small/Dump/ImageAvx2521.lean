import NistP.Small.Dump.EntriesAvx2521img
import NistP.Small.Words.Avx2
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def avx2521_entry (l : List Isa.W) (v : ℕ) : Bool := @decide (Avx2.Plain Avx2.layout521 0 l (v : ZMod params521.p)) (by simp only [Avx2.Plain, Avx2.Fits]; infer_instance)
def avx2521_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all fun i => avx2521_entry (Avx2.entry Avx2.layout521 l i) (t.getD i 0)
theorem avx2521_sound {dg} (k l t) (h : avx2521_is k l t = true) : (Avx2.format521 dg).is k l t := by
  simp only [avx2521_is, avx2521_entry, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem avx2521_image {dg} : Image P521 avx2521 (Avx2.format521 dg) avx2521_img :=
  .of avx2521_ok residues_avx2521_img ((show avx2521.consts.shape 1 = avx2521.consts.shape 1 by kernel_eval) ▸ entries_avx2521_img) avx2521_sound (by kernel_decide)

end NistP.Small.Dumps
