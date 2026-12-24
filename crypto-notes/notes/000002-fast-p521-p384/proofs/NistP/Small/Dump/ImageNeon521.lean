import NistP.Small.Dump.EntriesNeon521img
import NistP.Small.Words.Halves
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def neon521_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, Small.neon521.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def neon521_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (neon521_at.1 k l t i) (by
  unfold neon521_at; simp only [halves521, Tabled, Fits29, if_neg (show ¬ 0 = 9 by decide), if_neg (show ¬ 0 = 10 by decide), if_neg (show ¬ 0 = 4 by decide), if_neg (show ¬ 0 = 5 by decide)]; infer_instance)
def neon521_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (neon521_entry k l t)
theorem neon521_sound (k l t) (h : neon521_is k l t = true) : Small.neon521.is k l t := by
  simp only [neon521_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact neon521_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem neon521_image : Image P521 neon521 Small.neon521 neon521_img :=
  .of neon521_ok residues_neon521_img ((show neon521.consts.shape 1 = neon521.consts.shape 1 by kernel_eval) ▸ entries_neon521_img) neon521_sound (by kernel_decide)

end NistP.Small.Dumps
