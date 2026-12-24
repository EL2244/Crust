import NistP.Small.Dump.EntriesMulx384pub
import NistP.Small.Words.Signed
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def sve384_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (Small.sve384.rep 0 l (v : ZMod params384.p)) (by
  unfold Small.sve384; simp only [Tabled, Signed.format, Signed.Fits, if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem sve384_public : PublicImage P384 sve384 Small.sve384 sve384_pub :=
  .of sve384_ok residues_mulx384_pub ((show mulx384.consts.shape 0 = sve384.consts.shape 0 by kernel_eval) ▸ entries_mulx384_pub) (test := sve384_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
