import NistP.Small.Dump.EntriesMulx384pub
import NistP.Small.Words.Avx2
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def mulx384_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (formatMulx384.rep 0 l (v : ZMod params384.p)) (by
  unfold formatMulx384; simp only [format384, limbFormat, Class.Fits, if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem mulx384_public : PublicImage P384 mulx384 formatMulx384 mulx384_pub :=
  .of mulx384_ok residues_mulx384_pub ((show mulx384.consts.shape 0 = mulx384.consts.shape 0 by kernel_eval) ▸ entries_mulx384_pub) (test := mulx384_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
