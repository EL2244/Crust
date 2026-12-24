import SeedEngine.MoreRings.Proof
import SeedEngine.Witness.Figures

/-! # The cap on further rings counts -/
noncomputable section
namespace SeedEngine.MoreRings.Witness
open Common Finset Function Classical Setting SeedEngine.Proof Proof
set_option exponentiation.threshold 600

/-- **Control.** With rows in `K`, `F` and ten further rings of `2²⁵⁶` residues, the bound at `2¹²⁸` calls passes `2⁻¹²⁰`. -/
theorem ten_rings : ∃ (G : Setting) (X : G.Profile), G.Sized 256 ∧ X.rowed = univ ∧ Fintype.card G.R = 10 ∧
    (∀ r, residues (G.more r).Λ = 2 ^ 256) ∧ Counts.Capped ⟨2 ^ 128, 0, 0, 0, 0⟩ X ∧
    ∀ link, 1 / 2 ^ 120 < bound X ⟨2 ^ 128, 0, 0, 0, 0⟩ (q ^ 11) link := by
  obtain ⟨G₀, -, -, s₀, -, -, r₀, -, k₀⟩ := SeedEngine.Witness.exists_alone 256 (by norm_num)
  obtain ⟨G, s, ten, k⟩ : ∃ G : Setting, G.Sized 256 ∧ Fintype.card G.R = 10 ∧ ∀ r, residues (G.more r).Λ = 2 ^ 256 :=
    ⟨{ G₀ with R := Fin 10, rings := inferInstance, more := fun _ => G₀.more r₀ }, ⟨s₀.two, s₀.odd, s₀.star, s₀.digest, s₀.mac⟩,
      Fintype.card_fin 10, fun _ => k₀⟩
  obtain ⟨X, all, w⟩ : ∃ X : G.Profile, X.rowed = univ ∧ X.width = 2 := ⟨⟨fun _ => none, fun _ _ _ => none, univ, univ, 2⟩, rfl, rfl⟩
  have c : Counts.calls ⟨2 ^ 128, 0, 0, 0, 0⟩ G = 2 ^ 128 := by rw [Counts.calls, Nat.mul_zero, Nat.add_zero]
  refine ⟨G, X, s, all, ten, k, ⟨c.le, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, w.trans_le (by norm_num)⟩, fun link => ?_⟩
  obtain ⟨m, ⟨-, odd⟩, one⟩ := s.odd
  have a : 1 / 2 ^ 248 < X.perCall := by
    rw [Profile.perCall, all, sum_all]
    show _ < 14 * (1 / (residues G.K.Λ : ℝ) + ∑ m, 1 / (residues (G.F m).Λ : ℝ) + ∑ r, 1 / (residues (G.more r).Λ : ℝ))
    simp only [k]
    rw [univ_one one, sum_singleton, s.two, odd, sum_const, card_univ, ten]
    norm_num
  rw [bound, c, add_assoc, add_assoc]
  refine lt_add_of_nonneg_of_lt (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero]
  refine lt_of_eq_of_lt (by norm_num) (mul_lt_mul_of_pos_left a (by positivity))

end SeedEngine.MoreRings.Witness
