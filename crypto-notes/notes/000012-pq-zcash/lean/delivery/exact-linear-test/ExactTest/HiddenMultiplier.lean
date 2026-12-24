import ExactTest.Units

/-! The tag h = -Φ_γ⁻¹ z, and the share of invertible γ. -/
open Finset
open scoped Classical
namespace ExactLinearTest
variable {p k m : ℕ} [Fact p.Prime]

/-- h = -Φ_γ⁻¹ z. -/
noncomputable def hOf (m : ℕ) (γ : Pair (ZMod p) k) (z : Fin k → ZMod p) : Pair (ZMod p) m :=
  -Function.invFun (Mv γ) z

theorem hOf_iff {γ : Pair (ZMod p) k} (hγ : Reg m γ) (z : Fin k → ZMod p) (h : Pair (ZMod p) m) :
    hOf m γ z = h ↔ z = -Mv γ h := by
  have n : ∀ x : Pair (ZMod p) m, Mv γ (-x) = -Mv γ x := fun x => map_neg (ML γ m) x
  constructor
  · rintro rfl
    rw [hOf, n, neg_neg, Function.rightInverse_invFun hγ.2 z]
  · rintro rfl
    rw [hOf, ← n, Function.leftInverse_invFun hγ.1 (-h), neg_neg]

/-- μ = Φ_γ(h' - h) = z + Φ_γ(h'). -/
theorem Mv_sub_hOf {γ : Pair (ZMod p) k} (hγ : Reg m γ) (z : Fin k → ZMod p)
    (h' : Pair (ZMod p) m) : Mv γ (h' - hOf m γ z) = z + Mv γ h' := by
  have e : Mv γ (h' - hOf m γ z) = Mv γ h' - Mv γ (hOf m γ z) := map_sub (ML γ m) _ _
  rw [e]; nth_rewrite 2 [(hOf_iff hγ z _).mp rfl]; abel

/-- The invertible γ. -/
noncomputable def regs (p k m : ℕ) [Fact p.Prime] : Finset (Pair (ZMod p) k) := {γ | Reg m γ}

theorem regs_pos (P : Par p k m) : (0 : ℚ) < #(regs p k m) := by
  have h := card_reg P
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast P.five_le
  have h1 : (0 : ℚ) < (p : ℚ) ^ k * p ^ k * (p - 2) := mul_pos (by positivity) (by linarith)
  exact (mul_pos_iff_of_pos_right (by linarith)).mp (h1.trans h)

theorem ratio_le (P : Par p k m) {a : ℚ} (ha : a ≤ (p : ℚ) ^ k) :
    a / #(regs p k m) ≤ 1 / (p : ℚ) ^ k * ((p - 1) / (p - 2)) := by
  have h := (card_reg P).le
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast P.five_le
  have h1 : (0 : ℚ) < (p : ℚ) ^ k * (p - 2) := mul_pos (by positivity) (by linarith)
  rw [div_mul_div_comm, div_le_div_iff₀ (regs_pos P) h1]
  have := mul_le_mul_of_nonneg_right ha h1.le
  unfold regs; linarith

end ExactLinearTest
