import Graupel.Keygen.Program.Statement.Gives
/-! # Blocks laid one after another, for the numbers of the claims and of their digit sums -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Function
open Common Whole
open Checks (count)

section
variable {T : Type} [Fintype T] {no : T → ℕ} (w : T → ℕ)
/-- Blocks of the widths w lie in the order of their numbers. The block of s ends inside each set that holds all blocks up to s. -/
theorem block_le (s : T) {S : Finset T} (h : ∀ t, no t ≤ no s → t ∈ S) : ∑ t with no t < no s, w t + w s ≤ ∑ t ∈ S, w t := by
  rw [add_comm, ← sum_insert (by simp)]
  exact sum_le_sum_of_subset fun t m => h t (by rcases mem_insert.1 m with rfl | m; exacts [le_rfl, (mem_filter.1 m).2.le])
theorem block_inj (inj : Injective no) : Injective fun d : (t : T) × Fin (w t) => ∑ t with no t < no d.1, w t + d.2 := by
  have lt (d d' : (t : T) × Fin (w t)) (h : no d.1 < no d'.1) :
      ∑ t with no t < no d.1, w t + d.2 < ∑ t with no t < no d'.1, w t + d'.2 := by
    have := block_le w (no := no) d.1 (S := {t | no t < no d'.1}) fun t m => by simp; omega
    omega
  rintro ⟨s, i⟩ ⟨t, j⟩ e
  obtain rfl : s = t := inj (le_antisymm (not_lt.1 fun h => (lt _ _ h).ne' e) (not_lt.1 fun h => (lt _ _ h).ne e))
  simpa [Fin.ext_iff] using e
end
theorem target_inj : Injective Target.no := by
  have lt (l : Fin 34) (c : Fin (count l)) : ∑ i with i < l, count i + c < 182 := by
    have := block_le count (no := Fin.val) l (S := univ) (by simp)
    simp only [show ∑ l, count l = 182 by decide +kernel, Fin.val_fin_lt] at this
    omega
  rintro (⟨l, c⟩ | c | ⟨l, c⟩) (⟨l', c'⟩ | c' | ⟨l', c'⟩) e <;> simp only [Target.no] at e
  · cases block_inj count Fin.val_injective (a₁ := ⟨l, c⟩) (a₂ := ⟨l', c'⟩) e; rfl
  all_goals first | (have := lt ‹_› ‹_›; omega) | (simp [Fin.ext_iff]; omega)
theorem digit_lt (d : Digit) : ∑ t : Target with t.no < d.1.no, Nat.clog 3 t.p + d.2 < 4364 := by
  have := block_le (fun t => Nat.clog 3 t.p) (no := Target.no) d.1 (S := univ) (by simp)
  rw [show ∑ t : Target, Nat.clog 3 t.p = 4364 by decide +kernel] at this
  omega
end Graupel.Keygen.Program
