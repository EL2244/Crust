import NistP.Small.Dump.EntriesPortable521img
import NistP.Small.Words.Format
/-! # A witness -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def portable521_at : {Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, format521.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)} := ⟨_, fun _ _ _ => rfl⟩
def portable521_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide (portable521_at.1 k l t i) (by
  unfold portable521_at; simp only [limbFormat, Class.Fits]; infer_instance)
def portable521_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all (portable521_entry k l t)
theorem portable521_sound (k l t) (h : portable521_is k l t = true) : format521.is k l t := by
  simp only [portable521_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact portable521_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem portable521_image : Image P521 portable521 format521 portable521_img :=
  .of portable521_ok residues_portable521_img ((show portable521.consts.shape 1 = portable521.consts.shape 1 by kernel_eval) ▸ entries_portable521_img) portable521_sound (by kernel_decide)

end NistP.Small.Dumps
