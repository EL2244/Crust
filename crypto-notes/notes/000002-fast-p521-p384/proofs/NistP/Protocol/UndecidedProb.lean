import NistP.Protocol.ByteGame
import NistP.Protocol.Points
import NistP.Spec.Module
import Mathlib.FieldTheory.Finite.Basic

/-!
# Linear relations between uniform scalars

Keys and nonces are uniform among the non-zero scalars. A linear relation that is not trivial holds for one value
of one of them, whatever the others are.
-/
namespace NistP.Vartime
open Finset ByteGame
open scoped BigOperators
variable {C : Curve}

theorem card_units : (Fintype.card (C.S)ˣ : ℝ) = C.n - 1 := by
  rw [ZMod.card_units, Nat.cast_sub C.n_prime.one_le, Nat.cast_one]

theorem n_sub_one_pos : (0 : ℝ) < C.n - 1 := by
  have : (2 : ℝ) < C.n := by exact_mod_cast C.two_lt_n
  linarith

section
variable {α β : Type} [Fintype α] [Fintype β]

theorem pr_le_of_subset {p : α → Prop} {S : Finset α} (h : ∀ a, p a → a ∈ S) : pr p ≤ #S / Fintype.card α := by
  classical
  rw [pr_eq_card]
  gcongr
  exact fun a ha => h a (mem_filter.1 ha).2

theorem pr_le_of_false {p : α → Prop} {γ : ℝ} (h : ∀ a, ¬ p a) (h0 : 0 ≤ γ) : pr p ≤ γ := by
  simpa [pr, ind_of_not (h _)] using h0

theorem pr_le_of_unique {p : α → Prop} (h : ∀ a b, p a → p b → a = b) : pr p ≤ 1 / Fintype.card α := by
  by_cases hp : ∃ a, p a
  · obtain ⟨a, ha⟩ := hp
    simpa using pr_le_of_subset (S := {a}) fun b hb => mem_singleton.2 (h b a hb ha)
  · exact (pr_le_of_subset (S := ∅) fun a ha => absurd ⟨a, ha⟩ hp).trans (by simp)

theorem pr_exists_finset_le {ι : Type} {p : ι → α → Prop} {γ : ℝ} (S : Finset ι) (h : ∀ i ∈ S, pr (p i) ≤ γ) :
    pr (fun a => ∃ i ∈ S, p i a) ≤ #S * γ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pr, ind]
  | insert i S hi ih =>
    simp only [mem_insert, exists_eq_or_imp, card_insert_of_notMem hi]
    refine (pr_or_le _ _).trans ?_
    push_cast
    linarith [h i (mem_insert_self ..), ih fun j hj => h j (mem_insert_of_mem hj)]

theorem pr_prod_le_of_right [Nonempty α] {p : α × β → Prop} {γ : ℝ} (h : ∀ a, pr (fun b => p (a, b)) ≤ γ) :
    pr p ≤ γ := by
  rw [pr_prod]; exact expect_le univ_nonempty fun a _ => h a

theorem pr_prod_le_of_left [Nonempty β] {p : α × β → Prop} {γ : ℝ} (h : ∀ b, pr (fun a => p (a, b)) ≤ γ) :
    pr p ≤ γ := by
  rw [← pr_equiv (Equiv.prodComm β α)]; exact pr_prod_le_of_right h

/-- An event that an injective map carries into another one has no more cases. -/
theorem pr_le_of_injOn [Nonempty β] {p : α → Prop} {q : β → Prop} (F : α → β) (h : ∀ a, p a → q (F a))
    (hF : ∀ a b, p a → p b → F a = F b → a = b) :
    pr p ≤ Fintype.card β / Fintype.card α * pr q := by
  classical
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [pr_eq_card, pr_eq_card, mul_comm, div_mul_div_cancel₀ hβ.ne']
  gcongr
  exact card_le_card_of_injOn F (fun a ha => by simpa using h a (by simpa using ha))
    fun a ha b hb => hF a b (by simpa using ha) (by simpa using hb)

/-- A value that is drawn through `φ`, none with a probability above `δ`, against a uniform one. -/
theorem pr_through_le {H : Type} [Fintype H] [Nonempty α] (φ : H → α) {δ : ℝ} (hδ : ∀ a, pr (φ · = a) ≤ δ)
    (p : α × β → Prop) : pr (fun x : H × β => p (φ x.1, x.2)) ≤ δ * Fintype.card α * pr p := by
  classical
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [pr_prod, pr_prod, Fintype.expect_eq_sum_div_card (fun a => pr fun b => p (a, b)), mul_assoc,
    mul_div_cancel₀ _ hα.ne', mul_sum]
  calc 𝔼 h, pr (fun b => p (φ h, b)) = 𝔼 h, ∑ a, ind (φ h = a) * pr fun b => p (a, b) :=
        expect_congr rfl fun h _ => by simp [ind]
    _ = ∑ a, pr (φ · = a) * pr fun b => p (a, b) := by
        rw [expect_sum_comm]; exact sum_congr rfl fun a _ => (expect_mul ..).symm
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hδ a) (pr_nonneg _)

end

theorem pr_unit_eq {c c₀ : C.S} (h : ¬ (c = 0 ∧ c₀ = 0)) :
    pr (fun x : (C.S)ˣ => c * x + c₀ = 0) ≤ 1 / (C.n - 1) := by
  rw [← card_units]
  refine pr_le_of_unique fun a b ha hb => Units.ext (mul_left_cancel₀ (a := c) (fun h0 => h ⟨h0, ?_⟩) ?_)
  · simpa [h0] using ha
  · linear_combination ha - hb

/-- STATUS: A linear relation with coefficients that are not all zero holds between independent uniform
non-zero scalars with probability at most `1 / (n - 1)`. -/
theorem pr_linear {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → C.S} {c₀ : C.S} (h : ¬ (c = 0 ∧ c₀ = 0)) :
    pr (fun x : ι → (C.S)ˣ => ∑ i, c i * x i + c₀ = 0) ≤ 1 / (C.n - 1) := by
  by_cases hc : c = 0
  · refine (pr_le_of_subset (S := ∅) fun x hx => absurd ⟨hc, by simpa [hc] using hx⟩ h).trans ?_
    simpa using n_sub_one_pos.le
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  rw [pr, expect_update i, expect_comm]
  refine expect_le univ_nonempty fun x _ => le_trans (pr_mono fun r hr => ?_)
    (pr_unit_eq (c := c i) (c₀ := ∑ j ∈ univ.erase i, c j * x j + c₀) fun e => hi e.1)
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_self, sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_erase hj)]] at hr
  rw [← hr, add_assoc]

/-- The same for a list of relations. -/
theorem pr_linear_any {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ((ι → C.S) × C.S)) (h : 0 ∉ S) :
    pr (fun x : ι → (C.S)ˣ => ∃ r ∈ S, ∑ i, r.1 i * x i + r.2 = 0) ≤ #S / (C.n - 1) :=
  (pr_exists_finset_le S fun r hr => pr_linear fun e => h ((show r = 0 from Prod.ext e.1 e.2) ▸ hr)).trans_eq (mul_one_div ..)

/-- The same for two scalars. -/
theorem pr_pair_any (S : Finset (C.S × C.S × C.S)) (h : 0 ∉ S) :
    pr (fun x : (C.S)ˣ × (C.S)ˣ => ∃ r ∈ S, r.1 * x.1 + r.2.1 * x.2 + r.2.2 = 0) ≤ #S / (C.n - 1) := by
  refine (pr_exists_finset_le S fun r hr => ?_).trans_eq (mul_one_div ..)
  by_cases h1 : r.1 = 0
  · refine pr_prod_le_of_right fun a => ?_
    simp only [h1, zero_mul, zero_add]
    exact pr_unit_eq fun e => h ((show r = 0 from Prod.ext h1 (Prod.ext e.1 e.2)) ▸ hr)
  · refine pr_prod_le_of_left fun b => ?_
    simp only [add_assoc]
    exact pr_unit_eq fun e => h1 e.1

end NistP.Vartime
