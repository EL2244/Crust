import RimeCapped.Proof.Any.Rows.Plan
import RimeCapped.Proof.Any.Rows.RestCount
/-! # The variance of a rest at the nineteen rows, and the widths -/
namespace RimeCapped.Any.Rows
open Finset Real

theorem cast_classes (T N : ℕ) (γ : ℚ) (sizes : Finset ℕ) (w : ℕ → ℕ → ℚ) (v : ℕ → ℚ) :
    ((classes T N γ sizes w v : ℚ) : ℝ) = classes T N (γ : ℝ) sizes (fun k k' => w k k') fun k => v k := by
  simp only [classes, count]
  push_cast [apply_ite ((↑) : ℚ → ℝ)]
  rfl
/-- The variance of a rest from the integers of a sharing. -/
def restOf (T : ℕ) (s : Shape) : ℚ := classes T s.N (if s.gam = 0 then 1 else s.gam / 2 ^ 8) (s.sizes.map (·.1)).toFinset
  (fun k k' => ((s.sizes.lookup k).elim 0 (·.2.getD (k' - 1) 0) : ℕ) / 2 ^ 12) fun k => ((s.sizes.lookup k).elim 0 (·.1) : ℕ) / 2 ^ 8
theorem rest_ok : ∀ r ∈ rows, restOf r.T r.shape = r.shape.m0 := by decide +kernel
/-- A control: the sum moves once one weight is higher by 2^-12. -/
theorem rest_control : restOf 3 { threeOfFive with sizes := [(2, 1059, [1393, 521])] } ≠ threeOfFive.m0 := by decide +kernel

theorem rests : Rests := fun r hr t C i S hi => by
  rw [restVar_eq hi, ← rest_ok r hr, restOf, cast_classes]
  push_cast [apply_ite ((↑) : ℚ → ℝ)]
  rfl

/-- R is the variance rounded up, and w lies under the width that g budgets leave. -/
def WidthOk (r : Ints) (X R : ℕ) (pool w : ℚ) : Prop := let x : ℚ := 2 ^ 20 * (r.shape.m0 * r.variance X)
  R ≠ 0 ∧ 0 ≤ r.shape.m0 ∧ 0 ≤ r.variance X ∧ (R - 1 : ℕ) < x ∧ x ≤ R ∧
    (r.shape.gam ≠ 0 → w ^ 2 ≤ (1 / r.variance X + (r.shape.N - r.T + 1 : ℕ) * pool)⁻¹ - 1 / 2 ^ 18)
instance (r : Ints) (X R : ℕ) (pool w : ℚ) : Decidable (WidthOk r X R pool w) := by unfold WidthOk; infer_instance
theorem width_ok : ∀ r ∈ rows, WidthOk r r.X1 r.R1 ((1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48) r.hat.1 ∧
    WidthOk r r.X2 r.R2 ((1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40) r.hat.2 := by decide +kernel
theorem WidthOk.sound {r : Ints} {X R : ℕ} {pool w : ℚ} (h : WidthOk r X R pool w) :
    ⌈(2 ^ 20 * √(r.shape.m0 * r.variance X) ^ 2 : ℝ)⌉₊ = R ∧
      (r.shape.gam ≠ 0 → (w : ℝ) ≤ √(kept √(r.variance X) ((r.shape.N - r.T + 1 : ℕ) * pool) - 1 / 2 ^ 18)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have h1' : (0 : ℝ) ≤ r.shape.m0 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ r.variance X := by exact_mod_cast h2
  refine ⟨?_, fun g => le_sqrt_of_sq_le ?_⟩
  · rw [sq_sqrt (mul_nonneg h1' h2'), Nat.ceil_eq_iff h0]
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  · have k := (Rat.cast_le (K := ℝ)).2 (h5 g)
    rw [kept, sq_sqrt h2']
    simpa only [Rat.cast_pow, Rat.cast_sub, Rat.cast_inv, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_ofNat] using k

theorem widths_ok : Widths := fun r hr t C => by
  obtain ⟨a, b⟩ := width_ok r hr
  refine ⟨⟨a.sound.1, b.sound.1⟩, fun g => ?_⟩
  have g' : r.shape.gam ≠ 0 := fun e => g (decide_eq_true e)
  have a' := a.sound.2 g'; have b' := b.sound.2 g'
  simp only [Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] at a' b'
  exact ⟨a', b'⟩

theorem parties_le : ∀ r ∈ rows, r.shape.N ≤ 10 := by decide +kernel
theorem card_small {r : Ints} (hr : r ∈ rows) (t : Tests r) (C) :
    Fintype.card (PieceSet (r.sharing t C)) + Fintype.card (Group (r.sharing t C)) ≤ 2 ^ 12 := by
  have k : Fintype.card (Finset (Fin r.shape.N)) ≤ 2 ^ 10 := by
    rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (parties_le r hr)
  exact (add_le_add ((Fintype.card_subtype_le _).trans k) ((Fintype.card_subtype_le _).trans k)).trans (by norm_num)
end RimeCapped.Any.Rows
