import NistP.Small.Dump.EntriesAvx2521pub
import NistP.Small.Words.Ifma
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def ifma128521_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (X86.formatIfma521.rep 0 l (v : ZMod params521.p)) (by
  unfold X86.formatIfma521; simp only [X86.raised, limbFormat, Class.Fits, if_pos (show 0 < 200 by decide), if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem ifma128521_public : PublicImage P521 ifma128521 X86.formatIfma521 ifma128521_pub :=
  .of ifma128521_ok residues_avx2521_pub ((show avx2521.consts.shape 0 = ifma128521.consts.shape 0 by kernel_eval) ▸ entries_avx2521_pub) (test := ifma128521_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
