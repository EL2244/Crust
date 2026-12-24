import NistP.Small.Dump.EntriesNeon384img
import NistP.Small.Words.Signed
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def sve384_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, Small.sve384.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def sve384_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (sve384_at.1 k l t i) (by
  unfold sve384_at; simp only [Tabled, Signed.format, Signed.Fits]; infer_instance)
def sve384_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (sve384_entry k l t)
theorem sve384_sound (k l t) (h : sve384_is k l t = true) : Small.sve384.is k l t := by
  simp only [sve384_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact sve384_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem sve384_image : Image P384 sve384 Small.sve384 sve384_img :=
  .of sve384_ok residues_neon384_img ((show neon384.consts.shape 1 = sve384.consts.shape 1 by kernel_eval) ▸ entries_neon384_img) sve384_sound (by kernel_decide)

end NistP.Small.Dumps
