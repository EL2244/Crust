import NistP.Small.Dump.EntriesAvx2521img
import NistP.Small.X86.Mulx521Base
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def mulx521_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, X86.formatMulx521.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def mulx521_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (mulx521_at.1 k l t i) (by
  unfold mulx521_at; simp only [X86.limbsMulx521, limbFormat, Class.Fits]; infer_instance)
def mulx521_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (mulx521_entry k l t)
theorem mulx521_sound (k l t) (h : mulx521_is k l t = true) : X86.formatMulx521.is k l t := by
  simp only [mulx521_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact mulx521_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem mulx521_image : Image P521 mulx521 X86.formatMulx521 mulx521_img :=
  .of mulx521_ok residues_avx2521_img ((show avx2521.consts.shape 1 = mulx521.consts.shape 1 by kernel_eval) ▸ entries_avx2521_img) mulx521_sound (by kernel_decide)

end NistP.Small.Dumps
