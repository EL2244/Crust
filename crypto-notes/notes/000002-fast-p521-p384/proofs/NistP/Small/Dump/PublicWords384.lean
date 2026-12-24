import NistP.Small.Dump.EntriesMulx384pub
import NistP.Small.Words.Format
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def words384_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (Small.words384.rep 0 l (v : ZMod params384.p)) (by
  unfold Small.words384; simp only [Tabled, format384, limbFormat, Class.Fits, if_neg (show ¬ 0 = 9 by decide), if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem words384_public : PublicImage P384 words384 Small.words384 words384_pub :=
  .of words384_ok residues_mulx384_pub ((show mulx384.consts.shape 0 = words384.consts.shape 0 by kernel_eval) ▸ entries_mulx384_pub) (test := words384_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
