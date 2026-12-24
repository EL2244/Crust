import MoulinHelped.Witness.PackedCoordinator.Spec
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness
open Classical Finset MoulinHelped Moulin.Proof

def nine : Setup := Setup.mk 9 64 1 1 1 32 ({⟨7, by norm_num⟩, ⟨8, by norm_num⟩} : Finset (Fin 9)) (fun _ => 0) (fun j => j.val + 1)
  (fun _ => 7) (fun _ => .c32) (fun _ => 3)

theorem nine_on0 : nine.members 0 = univ := by
  ext j; simp [Setup.members, nine]

theorem nine_onne {ρ : ℕ} (h : ρ ≠ 0) : nine.members ρ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem; intro j hj
  rw [Setup.members, Finset.mem_filter] at hj
  exact h hj.2.symm

theorem nine_C : nine.corrupt = {⟨7, by decide⟩, ⟨8, by decide⟩} := rfl

theorem nine_f (ρ : ℕ) : nine.f ρ = 3 := rfl

theorem nine_ok : nine.Ok := by
  refine ⟨fun j => ⟨by simp [nine], by simp only [nine]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    show a.val + 1 < b.val + 1
    have : a.val < b.val := hab
    omega
  · refine (card_le_card inter_subset_right).trans ?_
    rw [nine_C, nine_f]; decide
  · by_cases h : ρ = 0
    · subst h; right; rw [nine_on0]; refine ⟨by decide, ?_, rfl⟩
      show 7 ≤ #(univ : Finset (Fin 9)); simp
    · left; exact nine_onne h

theorem nine_nine : Nine nine := ⟨nine_ok, rfl, nine_on0, rfl, rfl, by
  intro i hi; rw [nine_C] at hi; simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl <;> decide⟩

theorem nine_sort : (nine.members 0).sort (· ≤ ·) = List.finRange 9 := by
  rw [nine_on0]; exact Fin.sort_univ 9

theorem nine_widen : ({ allowed := (nine.members 0).sort (· ≤ ·) } : Selector nine).widen 0 (((nine.members 0).sort (· ≤ ·)).take 7) =
    (List.finRange 9, 2, 7) := by
  rw [nine_sort]; unfold Selector.widen
  simp [nine_f, MoulinMajority.Check.ceilDiv]
  rfl

theorem nine_hon_card : #(univ \ nine.corrupt) = 7 := by rw [nine_C]; decide
end MoulinHelped.Packed.CoordinatorWitness
