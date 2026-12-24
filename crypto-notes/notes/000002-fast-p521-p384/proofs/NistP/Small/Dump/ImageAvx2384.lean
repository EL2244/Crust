import NistP.Small.Dump.EntriesAvx2384img
import NistP.Small.Words.Avx2
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def avx2384_entry (l : List Isa.W) (v : ℕ) : Bool := @decide (Avx2.Plain Avx2.layout384 0 l (v : ZMod params384.p)) (by simp only [Avx2.Plain, Avx2.Fits]; infer_instance)
def avx2384_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all fun i => avx2384_entry (Avx2.entry Avx2.layout384 l i) (t.getD i 0)
theorem avx2384_sound (k l t) (h : avx2384_is k l t = true) : Avx2.format384.is k l t := by
  simp only [avx2384_is, avx2384_entry, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem avx2384_image : Image P384 avx2384 Avx2.format384 avx2384_img :=
  .of avx2384_ok residues_avx2384_img ((show avx2384.consts.shape 1 = avx2384.consts.shape 1 by kernel_eval) ▸ entries_avx2384_img) avx2384_sound (by kernel_decide)

end NistP.Small.Dumps
