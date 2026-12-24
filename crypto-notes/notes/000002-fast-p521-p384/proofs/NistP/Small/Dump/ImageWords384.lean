import NistP.Small.Dump.EntriesMulx384img
import NistP.Small.Words.Format
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def words384_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, Small.words384.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def words384_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (words384_at.1 k l t i) (by
  unfold words384_at; simp only [Tabled, format384, limbFormat, Class.Fits, if_neg (show ¬ 0 = 9 by decide)]; infer_instance)
def words384_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (words384_entry k l t)
theorem words384_sound (k l t) (h : words384_is k l t = true) : Small.words384.is k l t := by
  simp only [words384_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact words384_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem words384_image : Image P384 words384 Small.words384 words384_img :=
  .of words384_ok residues_mulx384_img ((show mulx384.consts.shape 1 = words384.consts.shape 1 by kernel_eval) ▸ entries_mulx384_img) words384_sound (by kernel_decide)

end NistP.Small.Dumps
