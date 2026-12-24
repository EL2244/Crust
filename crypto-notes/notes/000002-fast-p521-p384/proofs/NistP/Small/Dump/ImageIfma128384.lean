import NistP.Small.Dump.EntriesAvx2384img
import NistP.Small.Words.Ifma
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def ifma128384_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, X86.formatIfma384.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def ifma128384_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (ifma128384_at.1 k l t i) (by
  unfold ifma128384_at; simp only [X86.raised, limbFormat, Class.Fits, if_pos (show 0 < 200 by decide)]; infer_instance)
def ifma128384_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (ifma128384_entry k l t)
theorem ifma128384_sound (k l t) (h : ifma128384_is k l t = true) : X86.formatIfma384.is k l t := by
  simp only [ifma128384_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ifma128384_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem ifma128384_image : Image P384 ifma128384 X86.formatIfma384 ifma128384_img :=
  .of ifma128384_ok residues_avx2384_img ((show avx2384.consts.shape 1 = ifma128384.consts.shape 1 by kernel_eval) ▸ entries_avx2384_img) ifma128384_sound (by kernel_decide)

end NistP.Small.Dumps
