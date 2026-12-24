import Common.Tools.Coupled
import Common.Tools.Ratio

/-! # Uniform draws: injections, and coordinates taken from two draws -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Classical Finset
open scoped ENNReal

/-- An injection costs the ratio of the sizes. -/
theorem mean_inj {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α → β) (he : Function.Injective e) (φ : β → ℝ≥0∞) :
    mean (unif α) (fun a => φ (e a)) ≤ (Fintype.card β / Fintype.card α : ℝ≥0∞) * mean (unif β) φ := by
  have hb : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  rw [mean_unif, mean_unif, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm (∑ b, φ b), ← mul_assoc, mul_right_comm (Fintype.card β : ℝ≥0∞),
    ENNReal.mul_inv_cancel hb (by simp), one_mul, mul_comm]
  gcongr
  rw [← sum_image (s := univ) (f := φ) fun a _ b _ h => he h]
  exact sum_le_sum_of_subset (subset_univ _)

variable {ι β β' γ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] [Fintype β'] [Nonempty β'] (J : ι → Prop)
theorem mean_mix (φ : (ι → β) → ℝ≥0∞) :
    mean (unif (ι → β)) (fun m => mean (unif (ι → β)) fun n => φ fun i => if J i then n i else m i) = mean (unif (ι → β)) φ := by
  let s (z : (ι → β) × (ι → β)) : (ι → β) × (ι → β) := (fun i => if J i then z.2 i else z.1 i, fun i => if J i then z.1 i else z.2 i)
  have inv : Function.Involutive s := fun z => by ext i <;> by_cases h : J i <;> simp [s, h]
  have := mean_unif_equiv inv.toPerm fun z => φ z.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa [s, Function.Involutive.toPerm] using this
/-- Coordinates that nothing has read may be drawn again. -/
theorem redraw' (ψ : (ι → β) → (ι → β) → ℝ≥0∞) (h : ∀ m m' n n', (∀ i, ¬ J i → m i = m' i) → (∀ i, J i → n i = n' i) → ψ m n = ψ m' n') :
    mean (unif (ι → β)) (fun m => mean (unif (ι → β)) (ψ m)) = mean (unif (ι → β)) fun m => ψ m m := by
  rw [← mean_mix J fun m => ψ m m]
  exact congrArg _ (funext fun m => congrArg _ (funext fun n => h _ _ _ _ (fun i hi => (if_neg hi).symm) fun i hi => (if_pos hi).symm))
theorem mean_glue (u : ι → β → γ) (u' : ι → β' → γ) (φ : (ι → γ) → ℝ≥0∞) :
    mean (unif (ι → β)) (fun a => mean (unif (ι → β')) fun r => φ fun i => if J i then u i (a i) else u' i (r i)) =
      mean (unif ({i // J i} → β)) fun a => mean (unif ({i // ¬ J i} → β')) fun r => φ fun i => if h : J i then u i (a ⟨i, h⟩) else u' i (r ⟨i, h⟩) := by
  rw [← mean_unif_congr (Equiv.piEquivPiSubtypeProd J fun _ => β).symm, mean_unif_prod]
  refine congrArg _ (funext fun a => ?_)
  refine (congrArg _ (funext fun a' => ?_)).trans (mean_const _ _)
  rw [← mean_unif_congr (Equiv.piEquivPiSubtypeProd J fun _ => β').symm, mean_unif_prod]
  refine (congrArg _ (funext fun r' => ?_)).trans (mean_const _ _)
  refine congrArg _ (funext fun r => congrArg _ (funext fun i => ?_))
  by_cases h : J i <;> simp [h]
/-- Shifts by at most d on the coordinates J, against a wider range there. -/
theorem mean_shift {n d : ℕ} [NeZero n] (l : ι → ℕ) (hl : ∀ i, l i ≤ d) (φ : (ι → ℕ) → ℝ≥0∞) :
    mean (unif (ι → Fin n)) (fun r => φ fun i => if J i then (r i).val + l i else (r i).val) ≤ ((n + d : ℕ) / n : ℝ≥0∞) ^ Fintype.card {i // J i} *
      mean (unif (ι → Fin (n + d))) fun a => mean (unif (ι → Fin n)) fun r => φ fun i => if J i then (a i).val else (r i).val := by
  have e := mean_mix J fun r : ι → Fin n => φ fun i => if J i then (r i).val + l i else (r i).val
  have e' : (fun m : ι → Fin n => mean (unif (ι → Fin n)) fun k => φ fun i => if J i then ((if J i then k i else m i : Fin n)).val + l i
      else ((if J i then k i else m i : Fin n)).val) = fun m => mean (unif (ι → Fin n)) fun k => φ fun i => if J i then (k i).val + l i else (m i).val :=
    funext fun m => congrArg _ (funext fun k => congrArg _ (funext fun i => by by_cases h : J i <;> simp [h]))
  rw [← e, e', mean_comm, mean_glue J (fun i (x : Fin n) => x.val + l i) fun _ (x : Fin n) => x.val,
    mean_glue J (fun _ (x : Fin (n + d)) => x.val) fun _ (x : Fin n) => x.val]
  have := mean_inj (fun (a : {i // J i} → Fin n) i => (⟨(a i).val + l i, by have := (a i).2; have := hl i; omega⟩ : Fin (n + d)))
    (fun a b h => funext fun i => Fin.ext (by simpa using congrFun h i))
    fun a => mean (unif ({i // ¬ J i} → Fin n)) fun r => φ fun i => if h : J i then (a ⟨i, h⟩).val else (r ⟨i, h⟩).val
  refine this.trans (le_of_eq ?_)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

end LargeTables.Run.Blank
