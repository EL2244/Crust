import KeyMoves.Statement.Sizes
import SeedEngine.Specified.Proof.Strings

/-! # The term for layouts -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open SeedEngine.Specified (spared)
open MoulinTables (prime)

/-- Four blocks of values, each with its own rule. -/
theorem spared_four (a₁ a₂ a₃ a₄ k₁ k₂ k₃ k₄ m₁ m₂ m₃ m₄ b₁ b₂ b₃ b₄ s₁ s₂ s₃ s₄ : ℕ) [NeZero m₁] [NeZero m₂] [NeZero m₃] [NeZero m₄]
    (h₁ : 1 ≤ k₁ ∧ k₁ * m₁ ≤ 2 ^ b₁) (h₂ : 1 ≤ k₂ ∧ k₂ * m₂ ≤ 2 ^ b₂) (h₃ : 1 ≤ k₃ ∧ k₃ * m₃ ≤ 2 ^ b₃) (h₄ : 1 ≤ k₄ ∧ k₄ * m₄ ≤ 2 ^ b₄) :
    statDist ((unif (Strings a₁ s₁ b₁ × Strings a₂ s₂ b₂ × Strings a₃ s₃ b₃ × Strings a₄ s₄ b₄)).map fun t => (fun i => spared k₁ m₁ (t.1 i),
      fun i => spared k₂ m₂ (t.2.1 i), fun i => spared k₃ m₃ (t.2.2.1 i), fun i => spared k₄ m₄ (t.2.2.2 i))) (unif _) ≤
      a₁ * (1 - (k₁ * m₁ : ℝ) / 2 ^ b₁) ^ (s₁ + 1) + (a₂ * (1 - (k₂ * m₂ : ℝ) / 2 ^ b₂) ^ (s₂ + 1) +
        (a₃ * (1 - (k₃ * m₃ : ℝ) / 2 ^ b₃) ^ (s₃ + 1) + a₄ * (1 - (k₄ * m₄ : ℝ) / 2 ^ b₄) ^ (s₄ + 1))) := by
  let ι := Fin a₁ ⊕ Fin a₂ ⊕ Fin a₃ ⊕ Fin a₄
  let pick (x y z u : ℕ) : ι → ℕ := Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (Sum.elim (fun _ => z) fun _ => u))
  have : ∀ i, NeZero (pick m₁ m₂ m₃ m₄ i) := by rintro (i | i | i | i) <;> assumption
  let split (F : ι → Type) := (Equiv.sumPiEquivProdPi F).trans (Equiv.prodCongr (.refl _)
    ((Equiv.sumPiEquivProdPi fun i => F (.inr i)).trans (Equiv.prodCongr (.refl _) (Equiv.sumPiEquivProdPi fun i => F (.inr (.inr i))))))
  refine (SeedEngine.Specified.Proof.sparedAll ι _ Unit _ (pick k₁ k₂ k₃ k₄) (pick m₁ m₂ m₃ m₄) (pick b₁ b₂ b₃ b₄) (pick s₁ s₂ s₃ s₄)
    (by rintro (i | i | i | i) <;> assumption) ((split _).symm.trans (Equiv.prodUnique _ _).symm) (split _)).trans_eq ?_
  simp [ι, pick, Fintype.sum_sum_type]

set_option exponentiation.threshold 1200 in
theorem layoutFigure : LayoutFigure := fun n a b => by
  refine (spared_four _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by norm_num [q]) (by norm_num [q, prime])).trans ?_
  norm_num [q, prime]

end KeyMoves
