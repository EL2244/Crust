import NistP.Small.Dump.EntriesMulx384pub
import NistP.Small.Words.Format
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def portable384_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (format384.rep 0 l (v : ZMod params384.p)) (by
  unfold format384; simp only [limbFormat, Class.Fits, if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem portable384_public : PublicImage P384 portable384 format384 portable384_pub :=
  .of portable384_ok residues_mulx384_pub ((show mulx384.consts.shape 0 = portable384.consts.shape 0 by kernel_eval) ▸ entries_mulx384_pub) (test := portable384_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
