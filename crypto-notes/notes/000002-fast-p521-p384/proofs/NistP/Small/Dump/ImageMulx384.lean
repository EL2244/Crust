import NistP.Small.Dump.EntriesMulx384img
import NistP.Small.Words.Avx2
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def mulx384_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, formatMulx384.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def mulx384_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (mulx384_at.1 k l t i) (by
  unfold mulx384_at; simp only [format384, limbFormat, Class.Fits]; infer_instance)
def mulx384_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (mulx384_entry k l t)
theorem mulx384_sound (k l t) (h : mulx384_is k l t = true) : formatMulx384.is k l t := by
  simp only [mulx384_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact mulx384_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem mulx384_image : Image P384 mulx384 formatMulx384 mulx384_img :=
  .of mulx384_ok residues_mulx384_img ((show mulx384.consts.shape 1 = mulx384.consts.shape 1 by kernel_eval) ▸ entries_mulx384_img) mulx384_sound (by kernel_decide)

end NistP.Small.Dumps
