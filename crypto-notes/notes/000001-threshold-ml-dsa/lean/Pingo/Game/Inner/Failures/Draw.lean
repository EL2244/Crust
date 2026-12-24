import Pingo.Game.Inner.Drawn

/-! # Pingo: an honest proof fails with chance at most 2⁻¹⁵⁹, for a pending direction -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function MeasureTheory
open Common Coin Relation JointTest JointTest.Proof
open scoped ENNReal

theorem finish_fails {Γ : Family} (D : Γ.Drawn) {A : Mat} {x : Part} {w u c y h₁ n h₂} (hA : Smooths A) (hx : x.Passes Γ.row) (fit : Fit c)
    (void : ¬ Γ.tw.void w) (hu : 0 ≤ u ∧ u < 2 ^ 32) (m₁ : (y, h₁) ∈ (lateCommit Γ A x w u Γ.draws.start).support)
    (m₂ : (n, h₂) ∈ (lateScore Γ x c h₁).support) {sums known : Fin 13 → ℤ} (hk : Squares.Known known sums) {o}
    (sent : o = Coin.shown n (∑ l : Fin 13, 2 ^ l.val * (sums l % 2) : ℤ)) :
    mean (finish h₂) (fun p => ind (Fails Γ.row (publicOf c w o) known ⟨x.kappa, p.1, u, p.2, n, sums⟩)) ≤ 2⁻¹ ^ 159 := by
  obtain ⟨z₁, e₁⟩ := mem_apartFrom _ m₁
  obtain ⟨z₂, e₂⟩ := mem_apartFrom _ m₂
  dsimp only at z₁ z₂ e₁ e₂
  generalize PMF.map Prod.fst _ y = a₁ at z₁ e₁
  generalize PMF.map Prod.fst _ n = a₂ at z₂ e₂
  have key (P : (Fin 257 → ℤ) × ℤ → Prop) : a₁ * a₂ * mean (finish h₂) (fun p => ind (P p)) =
      mean (Γ.draws.run A x w u c) fun z => ind (z.1 = y ∧ z.2.1 = n ∧ P z.2.2) := by
    rw [mul_assoc, finish, mean_bind, e₂, mean_bind, e₁]
    simp only [Draws.run, mean_bind, mean_map, mean_bind', mean_pure', ind_and, mean_mul]
  have one := key fun _ => True
  have bound := D.proves A x w u c y n sums known hA hx fit void hu hk
  simp only [ind_true, mean_const, mul_one, and_true] at one
  dsimp only at bound
  rw [← one, ← sent, ← key fun p => Fails Γ.row (publicOf c w o) known ⟨x.kappa, p.1, u, p.2, n, sums⟩, mul_comm (_ ^ _)] at bound
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero z₁ z₂) (one ▸ ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => ind_le_one _))).1 bound

theorem mask_cast {T f : ℕ} (j : Fin T) (b : Fin 13 → Sets T f → Bool) :
    ((Coin.mask j b : ℕ) : ℤ) = ∑ l : Fin 13, 2 ^ l.val * (value (without j fun U => ((b l U).toNat : ℤ)) % 2) := by
  simp only [Coin.mask, maskBit, bitSum, value, without, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Int.natCast_mod, Nat.cast_ite,
    Nat.cast_ofNat, Nat.cast_zero]
theorem mem_shift {u : ℤ} (h : u ∈ Scores.shift.support) : 0 ≤ u ∧ u < 2 ^ 32 := by
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have := v.2
  simp only [Scores.ranks] at this
  omega
end Pingo.Game
