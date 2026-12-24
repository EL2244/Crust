import NistP.Small.Dump.EntriesPortable384img
import NistP.Small.Words.Format
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def portable384_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, format384.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def portable384_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (portable384_at.1 k l t i) (by
  unfold portable384_at; simp only [limbFormat, Class.Fits]; infer_instance)
def portable384_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (portable384_entry k l t)
theorem portable384_sound (k l t) (h : portable384_is k l t = true) : format384.is k l t := by
  simp only [portable384_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact portable384_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem portable384_image : Image P384 portable384 format384 portable384_img :=
  .of portable384_ok residues_portable384_img ((show portable384.consts.shape 1 = portable384.consts.shape 1 by kernel_eval) ▸ entries_portable384_img) portable384_sound (by kernel_decide)

end NistP.Small.Dumps
