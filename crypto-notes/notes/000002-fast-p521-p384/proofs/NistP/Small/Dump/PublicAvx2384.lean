import NistP.Small.Dump.EntriesAvx2384pub
import NistP.Small.Words.Avx2
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def avx2384_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (Avx2.Plain Avx2.layout384 0 l (v : ZMod params384.p)) (by simp only [Avx2.Plain, Avx2.Fits]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem avx2384_public : PublicImage P384 avx2384 Avx2.format384 avx2384_pub :=
  .of avx2384_ok residues_avx2384_pub ((show avx2384.consts.shape 0 = avx2384.consts.shape 0 by kernel_eval) ▸ entries_avx2384_pub) (test := avx2384_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
