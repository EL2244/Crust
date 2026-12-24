import HelpedWhiteout.Statement.Bound
import Common.Hops.Main
/-! # The bound for a classical adversary, from the bound under gains -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop
set_option exponentiation.threshold 600

namespace Numbers
theorem root_sq_le {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) : (√x + 0) ^ 2 ≤ y := by
  rw [add_zero]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h) 2).trans_eq (Real.sq_sqrt h0)
theorem pairs_le {a Q : ℝ} (h0 : 0 ≤ a) (h : a ≤ Q) : a * (a - 1) / 2 ≤ Q ^ 2 / 2 := by nlinarith
/-- The terms of the sessions, when `Q` bounds all hash calls. -/
theorem sessions_le (G : Setting) {eS x Q : ℝ} (e0 : 0 ≤ eS) (x0 : 0 ≤ x) (n w q s : ℕ)
    (hQ : (q : ℝ) + Sessions.mine G n w + 2 * s + 1 ≤ Q) :
    Sessions.terms G eS n w ((Gains.counted q).under (max · 1) s) x ≤
      (Q ^ 2 / 2 ^ 512 + 2 * Q * n / 2 ^ 384) + (1 + eS) ^ (n + 1) * (1 / 2 ^ 500 + Q * n / 2 ^ 486 + x) := by
  have nk : (n : ℝ) ≤ Sessions.mine G n w := by
    have : n ≤ Sessions.mine G n w := by unfold Sessions.mine; nlinarith [Nat.zero_le G.N, Nat.zero_le w, Nat.zero_le (G.N * n)]
    exact_mod_cast this
  simp only [Sessions.terms, Gains.under, Gains.counted, max_self, show max 2 1 = 2 from rfl]
  rw [Nat.cast_pow]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  generalize (Sessions.mine G n w : ℝ) = k at *
  have q0 : (0 : ℝ) ≤ q := by positivity
  have s0 : (0 : ℝ) ≤ s := by positivity
  have n0 : (0 : ℝ) ≤ n := by positivity
  have Q0 : 0 ≤ Q := by linarith
  have p0 : 0 ≤ (1 + eS) ^ (n + 1) := by positivity
  have z1 : 0 ≤ x + Q * n / 2 ^ 486 := by positivity
  have z2 : 0 ≤ (1 + eS) ^ (n + 1) * (1 / 2 ^ 500 + (x + Q * n / 2 ^ 486)) + Q * n / 2 ^ 384 + Q ^ 2 / 2 / 2 ^ 512 +
      Q * n / 2 ^ 385 := by positivity
  have pr := pairs_le (a := 1 * q + (k + 1 * s)) (Q := Q) (by linarith) (by linarith)
  have a1 : (2 * q + (k + 2 * s)) * n * (1 / 2 ^ 487) ≤ Q * n / 2 ^ 486 :=
    calc _ ≤ (2 * Q) * n * (1 / 2 ^ 487) := by gcongr; linarith
      _ = _ := by ring
  have a2 : (1 * q + (k + 1 * s)) * (n / 2 ^ 384) ≤ Q * n / 2 ^ 384 := by
    rw [mul_div_assoc]; gcongr; linarith
  have a3 : (k + 1) * n / 2 ^ 512 ≤ Q * n / 2 ^ 385 := by
    gcongr
    · linarith
    · norm_num
    · norm_num
  have a4 : (n : ℝ) ^ 2 / 2 ^ 385 ≤ Q * n / 2 ^ 385 := by rw [sq]; gcongr; linarith
  have inner := root_sq_le (add_le_add_right a1 x) z1
  have late := mul_le_mul_of_nonneg_left (add_le_add_right inner (1 / 2 ^ 500)) p0
  have f : (1 * q + (k + 1 * s)) * (1 * q + (k + 1 * s) - 1) / 2 / 2 ^ 512 ≤ Q ^ 2 / 2 / 2 ^ 512 := by gcongr
  have outer := root_sq_le (add_le_add (add_le_add (add_le_add late a2) f) a3) z2
  have c : (1 * q + (k + 1 * s)) * (1 * q + (k + 1 * s) - 1) / 2 * (1 / 2 ^ 512) ≤ Q ^ 2 / 2 / 2 ^ 512 := by
    rw [mul_one_div]; exact f
  refine (add_le_add (add_le_add c a4) outer).trans_eq ?_
  ring
end Numbers
open Numbers in
/-- All terms of the game for a classical adversary. -/
theorem counted_le (G : Setting) {eS x : ℝ} (e0 : 0 ≤ eS) (x0 : 0 ≤ x) (w q qS : ℕ) : let n := requests G qS; let Q : ℝ := hashes G q qS w
    terms G qS w (.counted q) (Sessions.terms G eS n w ((Gains.counted q).under (max · 1) (qS + 1)) x) ≤
      ((Q + G.N * qS) / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512 + 2 * Q * n / 2 ^ 384) + (1 + eS) ^ (n + 1) * (1 / 2 ^ 500 + Q * n / 2 ^ 486 + x) := by
  intro n Q
  have hQ : Q = q + Sessions.mine G n w + 6 * (qS + 1) := by simp only [Q, hashes]; push_cast; rfl
  have wk : (7 * w : ℝ) ≤ Sessions.mine G n w := by
    have : 7 * w ≤ Sessions.mine G n w := Nat.le_add_left _ _
    exact_mod_cast this
  have q0 : (0 : ℝ) ≤ q := by positivity
  have s0 : (0 : ℝ) ≤ qS := by positivity
  have w0 : (0 : ℝ) ≤ w := by positivity
  have Q0 : 0 ≤ Q := by linarith
  have inner := sessions_le G e0 x0 n w q (qS + 1) (Q := Q) (by push_cast; linarith)
  simp only [terms, Gains.counted] at inner ⊢
  push_cast
  have pr := pairs_le (a := 1 * q + (6 * (qS + 1) + 7 * w)) (Q := Q) (by linarith) (by linarith)
  have a1 : (1 * q + (6 * (qS + 1) + 7 * w)) * (1 / 2 ^ 256) ≤ Q / 2 ^ 256 := by rw [mul_one_div]; gcongr; linarith
  have a2 : (qS : ℝ) ^ 2 / 2 ^ 512 ≤ Q ^ 2 / 2 ^ 512 := by gcongr; linarith
  have a3 : (1 * q + (6 * (qS + 1) + 7 * w)) * (1 * q + (6 * (qS + 1) + 7 * w) - 1) / 2 * (1 / 2 ^ 512) ≤ Q ^ 2 / 2 ^ 512 := by
    rw [mul_one_div]; gcongr; nlinarith
  have outer := root_sq_le (add_le_add (add_le_add_left inner (G.N * qS / 2 ^ 256)) a1) (by positivity)
  refine (add_le_add (add_le_add a3 a2) outer).trans ?_
  have : 0 ≤ Q ^ 2 / 2 ^ 512 := by positivity
  have e : 4 * Q ^ 2 / 2 ^ 512 = 4 * (Q ^ 2 / 2 ^ 512) := by ring
  rw [e, add_div]
  linarith
theorem unforgeable_of (h : UnderGains) (pos : ∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 → ∀ (w qS : ℕ) (𝒜 : Adversary G w),
    Sends Move.isAsk 𝒜 qS → 0 ≤ Sessions.lattice η a1 a2 (requests G qS) (front 𝒜)) : Unforgeable := by
  intro G eS η a1 a2 fit w q qS 𝒜 s c n Q
  refine (h G eS η a1 a2 fit w qS 𝒜 _ s ((meets _ _ _ _ _).1 𝒜 q c)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (counted_le G fit.1.bits.2.2 (pos G eS η a1 a2 fit w qS 𝒜 s) w q qS)
end HelpedWhiteout
