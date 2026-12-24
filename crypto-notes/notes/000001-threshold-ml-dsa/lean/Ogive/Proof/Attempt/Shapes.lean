import Ogive.Proof.Plan.AttemptForms
import Ogive.Proof.Tables
/-! # The hidden groups of a set, and their shares -/
noncomputable section
namespace Ogive.Three
open Classical Function Common
open Finset hiding image
variable {Γ : Setting} {S : Seats Γ}

theorem hidden_iff (g : Fin 3) : Hidden S g ↔ S g ≠ Γ.u ∧ S (g + 1) ≠ Γ.u := by
  have m (p : Fin 3) : p ∈ univ.filter (Form.three.Holds · g) ↔ p = g ∨ p = g + 1 := mem_filter_univ p
  refine ⟨fun h => ⟨fun e => h (mem_image.2 ⟨_, (m _).2 (.inl rfl), e⟩), fun e => h (mem_image.2 ⟨_, (m _).2 (.inr rfl), e⟩)⟩, fun h e => ?_⟩
  obtain ⟨p, hp, e'⟩ := mem_image.1 e
  rcases (m p).1 hp with a | a <;> rw [a] at e'
  exacts [h.1 e', h.2 e']
theorem hidden_of_seat (inj : Injective S) {p : Fin 3} (hp : S p = Γ.u) (g : Fin 3) : Hidden S g ↔ g = p + 1 := by
  rw [hidden_iff, ← hp, inj.ne_iff, inj.ne_iff]
  clear hp; revert g p; decide
theorem last_of_seat (inj : Injective S) {p : Fin 3} (hp : S p = Γ.u) : last S = p + 1 := by
  simp only [last, hidden_of_seat inj hp]
  revert p; intro p _; fin_cases p <;> simp
theorem hiddenSet_of_seat (inj : Injective S) {p : Fin 3} (hp : S p = Γ.u) : hiddenSet S = {p + 1} := by
  ext g; simp [hiddenSet, hidden_of_seat inj hp]
theorem hiddenSet_of_absent (h : ∀ p, S p ≠ Γ.u) : hiddenSet S = univ := by
  ext g; simp [hiddenSet, hidden_iff, h]
theorem outside_update {p : Fin 3} (hp : S p = Γ.u) (r : Γ.Party → Pair) (s : Pair) :
    ∑ v ∈ (univ.image S)ᶜ, update r Γ.u s v = ∑ v ∈ (univ.image S)ᶜ, r v :=
  sum_congr rfl fun _ hv => update_of_ne (fun e => (mem_compl.1 hv) (mem_image.2 ⟨p, mem_univ _, hp.trans e.symm⟩)) _ _
theorem shapes : Shapes := by
  intro Γ k
  have inj : Injective k.1 := StrictMono.injective k.2
  have sp (r) : spare r k.1 = ∑ g ∈ hiddenSet k.1, triple (update r Γ.u 0) k.1 g := rfl
  by_cases h : ∃ p, k.1 p = Γ.u
  · obtain ⟨p, hp⟩ := h
    rw [hiddenSet_of_seat inj hp, last_of_seat inj hp]
    refine ⟨mem_singleton_self _, .inl rfl, fun r s => ⟨fun g hg => ?_, ?_⟩⟩
    · have ne : k.1 (g + 2) ≠ Γ.u := by
        rw [hidden_of_seat inj hp] at hg
        rw [← hp, inj.ne_iff]
        exact (by decide : ∀ p g : Fin 3, ¬ g = p + 1 → g + 2 ≠ p) p g hg
      rw [triple, triple, outside_update hp, outside_update hp, update_of_ne ne, update_of_ne ne]
    · have e : p + 1 + 2 = p := (by decide : ∀ p : Fin 3, p + 1 + 2 = p) p
      rw [sp, hiddenSet_of_seat inj hp, sum_singleton, sum_singleton, triple, triple, outside_update hp, outside_update hp, e, hp,
        update_self, update_self, smul_zero, zero_add, add_comm]
  · have h' (p) : k.1 p ≠ Γ.u := fun e => h ⟨p, e⟩
    rw [hiddenSet_of_absent h']
    refine ⟨mem_univ _, .inr rfl, fun r s => ⟨fun g hg => absurd ((hidden_iff g).2 ⟨h' _, h' _⟩) hg, ?_⟩⟩
    rw [sp, hiddenSet_of_absent h', triple_sum _ k.2, triple_sum _ k.2, sum_update_of_mem (mem_univ _), sum_update_of_mem (mem_univ _),
      zero_add, smul_add, add_comm]
end Ogive.Three
