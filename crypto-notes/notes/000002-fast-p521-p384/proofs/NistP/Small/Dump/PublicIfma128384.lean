import NistP.Small.Dump.EntriesAvx2384pub
import NistP.Small.Words.Ifma
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def ifma128384_fits (l : List Isa.W) (v : ℕ) : Bool := @decide (X86.formatIfma384.rep 0 l (v : ZMod params384.p)) (by
  unfold X86.formatIfma384; simp only [X86.raised, limbFormat, Class.Fits, if_pos (show 0 < 200 by decide), if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem ifma128384_public : PublicImage P384 ifma128384 X86.formatIfma384 ifma128384_pub :=
  .of ifma128384_ok residues_avx2384_pub ((show avx2384.consts.shape 0 = ifma128384.consts.shape 0 by kernel_eval) ▸ entries_avx2384_pub) (test := ifma128384_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)

end NistP.Small.Dumps
