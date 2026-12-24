import ExactSeeds.Proof.OneDriver
/-! # A nonce is a kept part and an independent fresh part -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common
open scoped BigOperators ENNReal

/-- Five polynomials are three and two. -/
def joinEquiv (α : Type) : Vec 3 α × Vec 2 α ≃ Vec 5 α where
  toFun x := fun i => if h : i.val < 768 then x.1 ⟨i, h⟩ else x.2 ⟨i - 768, by have := i.2; omega⟩
  invFun y := (keptOf y, freshOf y)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := i.2
      simp only [keptOf]
      rw [dif_pos (by omega)]
    · simp only [freshOf]
      rw [dif_neg (by omega)]
      exact congrArg _ (Fin.ext (by simp))
  right_inv y := by
    funext i
    by_cases h : i.val < 768
    · simp only [dif_pos h, keptOf]
    · simp only [dif_neg h, freshOf]
      exact congrArg _ (Fin.ext (by simp only; omega))

theorem keptOf_join (k : Vec 3 ℤ) (f : Vec 2 ℤ) : keptOf (join k f) = k := congrArg Prod.fst ((joinEquiv ℤ).left_inv (k, f))
theorem freshOf_join (k : Vec 3 ℤ) (f : Vec 2 ℤ) : freshOf (join k f) = f := congrArg Prod.snd ((joinEquiv ℤ).left_inv (k, f))

/-- A statement holds at all places if it holds at those of both parts. -/
theorem forall_parts {α : Type} (P : α → Prop) (y : Vec 5 α) :
    (∀ i, P (y i)) ↔ (∀ i, P (keptOf y i)) ∧ ∀ i, P (freshOf y i) := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h i => ?_⟩
  rw [← (joinEquiv α).right_inv y]
  show P (if h : i.val < 768 then _ else _)
  split
  · exact h.1 _
  · exact h.2 _

/-- A mean over nonces is a mean over kept parts of a mean over fresh parts. -/
theorem mean_nonce_join (g : Vec 5 ℤ → ℝ≥0∞) :
    mean (nonce 5) g = mean (nonce 3) fun k => mean (nonce 2) fun f => g (join k f) := by
  simp only [nonce, boxInt, mean_map']
  rw [← mean_unif_congr (joinEquiv (Fin (1048575 + 1))), mean_unif_prod]
  refine congrArg _ (funext fun k => congrArg _ (funext fun f => congrArg g (funext fun i => ?_)))
  simp only [joinEquiv, join, Equiv.coe_fn_mk]
  split <;> rfl
end ExactSeeds.Proof.One
