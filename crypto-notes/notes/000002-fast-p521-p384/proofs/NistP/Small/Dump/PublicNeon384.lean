import NistP.Small.Dump.EntriesMulx384pub
import NistP.Small.Words.Signed
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def neon384_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (Small.neon384.rep 0 l (v : ZMod params384.p)) (by
  unfold Small.neon384; simp only [Small.sve384, Tabled, Signed.format, Signed.Fits, if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem neon384_public : PublicImage P384 neon384 Small.neon384 neon384_pub :=
  .of neon384_ok residues_mulx384_pub ((show mulx384.consts.shape 0 = neon384.consts.shape 0 by kernel_eval) ▸ entries_mulx384_pub) (test := neon384_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
