import NistP.Small.Dump.EntriesAvx2521pub
import NistP.Small.Words.Halves
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def neon521_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (Small.neon521.rep 0 l (v : ZMod params521.p)) (by
  unfold Small.neon521; simp only [halves521, Tabled, Fits29, if_neg (show ¬ 0 = 9 by decide), if_neg (show ¬ 0 = 10 by decide), if_neg (show ¬ 0 = 4 by decide), if_neg (show ¬ 0 = 5 by decide), if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem neon521_public : PublicImage P521 neon521 Small.neon521 neon521_pub :=
  .of neon521_ok residues_avx2521_pub ((show avx2521.consts.shape 0 = neon521.consts.shape 0 by kernel_eval) ▸ entries_avx2521_pub) (test := neon521_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
