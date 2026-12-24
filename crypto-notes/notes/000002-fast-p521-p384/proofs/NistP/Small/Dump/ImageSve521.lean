import NistP.Small.Dump.EntriesNeon521img
import NistP.Small.Words.Signed
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def sve521_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, Small.sve521.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def sve521_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (sve521_at.1 k l t i) (by
  unfold sve521_at; simp only [Tabled, Signed.format, Signed.Fits]; infer_instance)
def sve521_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (sve521_entry k l t)
theorem sve521_sound (k l t) (h : sve521_is k l t = true) : Small.sve521.is k l t := by
  simp only [sve521_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact sve521_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem sve521_image : Image P521 sve521 Small.sve521 sve521_img :=
  .of sve521_ok residues_neon521_img ((show neon521.consts.shape 1 = sve521.consts.shape 1 by kernel_eval) ▸ entries_neon521_img) sve521_sound (by kernel_decide)

end NistP.Small.Dumps
