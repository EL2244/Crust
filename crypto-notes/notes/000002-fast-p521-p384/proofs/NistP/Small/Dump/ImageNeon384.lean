import NistP.Small.Dump.EntriesNeon384img
import NistP.Small.Words.Signed
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def neon384_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, Small.neon384.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def neon384_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (neon384_at.1 k l t i) (by
  unfold neon384_at; simp only [Small.sve384, Tabled, Signed.format, Signed.Fits]; infer_instance)
def neon384_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (neon384_entry k l t)
theorem neon384_sound (k l t) (h : neon384_is k l t = true) : Small.neon384.is k l t := by
  simp only [neon384_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact neon384_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem neon384_image : Image P384 neon384 Small.neon384 neon384_img :=
  .of neon384_ok residues_neon384_img ((show neon384.consts.shape 1 = neon384.consts.shape 1 by kernel_eval) ▸ entries_neon384_img) neon384_sound (by kernel_decide)

end NistP.Small.Dumps
