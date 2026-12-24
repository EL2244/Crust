import RimeCapped.Statement.Keygen.Figures
/-! # The bound in numbers -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common

theorem row_sizes : ∀ r ∈ rows, r.T ≤ 17 ∧ r.K ≤ 337 := by decide
theorem layer_le {ρ : Row} (a : ρ.T ≤ 17) (b : ρ.K ≤ 337) : stepCalls ρ ≤ 1033 ∧ layerCalls ρ ≤ 2 ^ 19 := by
  have : (2 * ρ.T + 1) ^ 2 ≤ 35 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  unfold layerCalls stepCalls; omega
theorem unit_le {ρ : Row} (a : ρ.T ≤ 17) (b : ρ.K ≤ 337) {W : World ρ.T} (c : W.qRun ≤ 2 ^ 24) {q N : ℕ} (d : q + 2 ^ 110 ≤ 2 ^ 128)
    (e : N ≤ 2 ^ 63) : unit W q N ≤ 1 / 2 ^ 128 := by
  have l := (layer_le a b).2
  have m : layerCalls ρ * (N + 2) ≤ 2 ^ 19 * 2 ^ 64 := Nat.mul_le_mul l (by omega)
  have n : layerCalls ρ * (layerCalls ρ * (N + 2) + 2) ≤ 2 ^ 19 * 2 ^ 84 := Nat.mul_le_mul l (by omega)
  have u : W.qRun * (layerCalls ρ * (N + 2) + W.qRun) ≤ 2 ^ 24 * 2 ^ 84 := Nat.mul_le_mul c (by omega)
  have v : (ρ.T + 1) ^ 4 ≤ 18 ^ 4 := Nat.pow_le_pow_left (by omega) 4
  unfold unit
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (2 : ℝ) ^ 256 = (2 ^ 128 : ℕ) * 2 ^ 128 by norm_num]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
theorem hashes_le {ρ : Row} (a : ρ.T ≤ 17) (b : ρ.K ≤ 337) {q N : ℕ} (d : q + 2 ^ 110 ≤ 2 ^ 128) (e : N ≤ 2 ^ 63) :
    hashes ρ (stageCalls ρ q N) (N + 4) ≤ 2 ^ 128 := by
  have m : 2 * (stepCalls ρ + 1) * (N + 4) ≤ 2 * 1034 * 2 ^ 64 := Nat.mul_le_mul (by have := (layer_le a b).1; omega) (by omega)
  have n : (ρ.T + 3 * ρ.K + 7) * (N + 4 + 1) ≤ 1035 * 2 ^ 64 := Nat.mul_le_mul (by omega) (by omega)
  unfold hashes stageCalls; omega
theorem small {T u p : ℝ} (a : T ≤ 17) (t : 0 ≤ T) (b : 0 ≤ u) (c : u ≤ 1 / 2 ^ 128) (d : 0.36 ≤ p) :
    T * u + u ^ 2 ≤ 18 / 2 ^ 128 ∧ (T + 2) * u + (T + 1) ^ 3 * u ^ 2 + (1 / 2 ^ 189 + 1 / 2 ^ 124 / p) ≤ 3.97 / 2 ^ 124 := by
  have h₁ : T * u ≤ 17 * (1 / 2 ^ 128) := mul_le_mul a c b (by norm_num)
  have h₂ : u ^ 2 ≤ (1 / 2 ^ 128) ^ 2 := pow_le_pow_left₀ b c 2
  have h₃ : (T + 1) ^ 3 * u ^ 2 ≤ 18 ^ 3 * (1 / 2 ^ 128) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 3) h₂ (by positivity) (by positivity)
  have h₄ : (1 / 2 ^ 124 / p : ℝ) ≤ 1 / 2 ^ 124 / 0.36 := div_le_div_of_nonneg_left (by positivity) (by norm_num) d
  constructor <;> norm_num at * <;> linarith

theorem figuresWithKeys_of (a : ToIdealKey) (b : Figures) : FiguresWithKeys := by
  intro r hr t ht nonce finer hn D near pass S W h g g' i hi w A q N bd hq hN
  obtain ⟨c, d⟩ := row_sizes r hr
  obtain ⟨e, f⟩ := a _ S W D h i hi w A q N bd
  have u0 : 0 ≤ unit W q N := by unfold unit; positivity
  obtain ⟨s₁, s₂⟩ := small (T := ((r.row t).T : ℝ)) (by exact_mod_cast c) (Nat.cast_nonneg _) u0 (unit_le (ρ := r.row t) c d g' hq hN) pass
  refine e.trans ?_
  unfold total
  have one (k) := b r hr t ht nonce finer hn D near i w _ _ _ (f k) (hashes_le (ρ := r.row t) c d hq hN) (by omega)
  have key {n : ℕ} {a I : ℝ} {f y : ℕ → ℝ} (ha : a ≤ 18 / 2 ^ 128) (hn : n ≤ 2 ^ 24) (hf : ∀ k, f k ≤ 3.97 / 2 ^ 124 + y k) :
      a + I + ∑ k ∈ range n, f k ≤ 1 / 2 ^ 98 + I + ∑ k ∈ range n, y k := by
    have s := sum_le_sum (s := range n) fun k _ => hf k
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s
    have : (n : ℝ) * (3.97 / 2 ^ 124) ≤ 2 ^ 24 * (3.97 / 2 ^ 124) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    have : (18 / 2 ^ 128 + 2 ^ 24 * (3.97 / 2 ^ 124) : ℝ) ≤ 1 / 2 ^ 98 := by norm_num
    linarith
  refine key s₁ g fun k => ?_
  have := one k
  rw [add_div] at this
  dsimp only; linarith
end RimeCapped.Keygen
