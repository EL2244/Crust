import NistP.Small.Dump.EntriesAvx2521pub
import NistP.Small.Words.Signed
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def sve521_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (Small.sve521.rep 0 l (v : ZMod params521.p)) (by
  unfold Small.sve521; simp only [Tabled, Signed.format, Signed.Fits, if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem sve521_public : PublicImage P521 sve521 Small.sve521 sve521_pub :=
  .of sve521_ok residues_avx2521_pub ((show avx2521.consts.shape 0 = sve521.consts.shape 0 by kernel_eval) ▸ entries_avx2521_pub) (test := sve521_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
