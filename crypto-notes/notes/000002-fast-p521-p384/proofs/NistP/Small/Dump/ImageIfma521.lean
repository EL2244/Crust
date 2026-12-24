import NistP.Small.Dump.EntriesIfma128521img
import NistP.Small.Words.Ifma
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def ifma521_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, X86.formatIfma521.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def ifma521_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (ifma521_at.1 k l t i) (by
  unfold ifma521_at; simp only [X86.raised, limbFormat, Class.Fits, if_pos (show 0 < 200 by decide)]; infer_instance)
def ifma521_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (ifma521_entry k l t)
theorem ifma521_sound (k l t) (h : ifma521_is k l t = true) : X86.formatIfma521.is k l t := by
  simp only [ifma521_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ifma521_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem ifma521_image : Image P521 ifma521 X86.formatIfma521 ifma521_img :=
  .of ifma521_ok residues_ifma128521_img ((show ifma128521.consts.shape 1 = ifma521.consts.shape 1 by kernel_eval) ▸ entries_ifma128521_img) ifma521_sound (by kernel_decide)

end NistP.Small.Dumps
