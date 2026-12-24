import NistP.Small.Dump.EntriesAvx2521pub
import NistP.Small.Words.Avx2
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def avx2521_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (Avx2.Plain Avx2.layout521 0 l (v : ZMod params521.p)) (by simp only [Avx2.Plain, Avx2.Fits]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem avx2521_public {dg} : PublicImage P521 avx2521 (Avx2.format521 dg) avx2521_pub :=
  .of avx2521_ok residues_avx2521_pub ((show avx2521.consts.shape 0 = avx2521.consts.shape 0 by kernel_eval) ▸ entries_avx2521_pub) (test := avx2521_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
