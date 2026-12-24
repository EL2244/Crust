import Fips204.Statement.LatticesQuantum
import Fips204.Proof.Sizes
import Quantum.Hybrid.Proof.Rule
/-! # The size of the bound for quantum forgers -/
noncomputable section
namespace Fips204.Sizes
open Common Common.Ladder Quantum
set_option exponentiation.threshold 1000

theorem root_grow {x e p : ℝ} (hx : 0 ≤ x) : √(grow x e p) = √(p + e) + x := Real.sqrt_sq (by positivity)
/-- A term that is added after a step in root form may go under its root. -/
theorem root_grow_add {x e e' p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p + e') (he : 0 ≤ e) : √(grow x e' p + e) ≤ √(p + e' + e) + x := by
  have m : √(p + e') ≤ √(p + e' + e) := Real.sqrt_le_sqrt (by linarith)
  have e1 := Real.sq_sqrt hp
  have e2 := Real.sq_sqrt (show 0 ≤ p + e' + e by linarith)
  exact root (by positivity) (by rw [grow]; nlinarith)
theorem three {x e x₁ e₁ x₂ e₂ p : ℝ} (hx : 0 ≤ x) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (he : 0 ≤ e) (g₁ : 0 ≤ e₁) (g₂ : 0 ≤ e₂) (hp : 0 ≤ p) :
    √(grow x e (grow x₁ e₁ (grow x₂ e₂ p))) ≤ √(p + e₂ + (e₁ + e)) + (x₂ + x₁ + x) := by
  have a := root_grow_add (x := x₁) (e' := e₁) (p := grow x₂ e₂ p) h₁ (add_nonneg (sq_nonneg _) g₁) he
  have b := root_grow_add (x := x₂) (e' := e₂) (p := p) h₂ (add_nonneg hp g₂) (add_nonneg g₁ he)
  rw [root_grow hx]
  rw [add_assoc] at a
  linarith
theorem le_split {y P x δ : ℝ} (hy : 0 ≤ y) (hP : 0 ≤ P) (hδ : 0 < δ) (h : √y ≤ √P + x) :
    y ≤ (1 + δ) * P + (1 + 1 / δ) * x ^ 2 := by
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg y) h 2
  rw [Real.sq_sqrt hy] at a
  have s := Real.sq_sqrt hP
  generalize √P = r at a s
  have := div_nonneg (sq_nonneg (δ * r - x)) hδ.le
  rw [show (δ * r - x) ^ 2 / δ = δ * r ^ 2 + 1 / δ * x ^ 2 - 2 * r * x by field_simp; ring] at this
  rw [← s]; nlinarith
theorem grow_mono {x e p p' : ℝ} (hx : 0 ≤ x) (h : p ≤ p') : grow x e p ≤ grow x e p' :=
  pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _) 2

variable {G : Bytes → ℕ → Fin 256} {b : Bound} {q d h N L M : ℕ}
theorem inner_scale (hb : b.Admitted) (hN : N ≤ 2 ^ 64) (lo : 2 ^ 128 ≤ M) (hq : d * q ≤ M) (hh : h ≤ M) :
    inner G b q d h N ≤ matrixFails G b + 5 / 2 * (M / 2 ^ 256) := by
  have hk := keyFails_above hb
  have hf := ballFails_above hb
  have b0 : 0 ≤ ballFails b := ENNReal.toReal_nonneg
  have Q : (d : ℝ) * q ≤ M := by exact_mod_cast hq
  have H : (h : ℝ) ≤ M := by exact_mod_cast hh
  have S : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have T : (b.tries : ℝ) ≤ 13107 := by exact_mod_cast hb.2.2.2
  have lo' : (2 : ℝ) ^ 128 ≤ M := by exact_mod_cast lo
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ M / 2 ^ 340 by positivity)
  have r0 := Real.sqrt_nonneg ((M : ℝ) / 2 ^ 340)
  generalize √((M : ℝ) / 2 ^ 340) = r at e r0
  have r3 : √(((N : ℝ) * (2 * b.tries + 1) + 5 + h) * ballFails b) ≤ 2 * r := root (by positivity)
    ((by gcongr : _ ≤ ((2 : ℝ) ^ 64 * (2 * 13107 + 1) + 5 + M) * (1 / 2 ^ 340)).trans (by rw [mul_pow, e]; linarith))
  have r4 : √((d : ℝ) * q * ballFails b) ≤ r :=
    root r0 ((by gcongr : _ ≤ (M : ℝ) * (1 / 2 ^ 340)).trans (by rw [e]; linarith))
  rw [inner]
  calc _ ≤ matrixFails G b + 11 / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + (2 ^ 64 + 1) * 2 ^ 64 / 2 ^ 512 +
      (2 ^ 64 + 2 + M) * (1 / 2 ^ 256 + (2 ^ 64 + 1) / 2 ^ 512) + (2 * r + 2 * r) ^ 2 := by gcongr
    _ ≤ _ := by rw [show (2 * r + 2 * r) ^ 2 = 16 * r ^ 2 by ring, e]; linarith
theorem outer_scale (hN : N ≤ 2 ^ 64) (hq : d * q ≤ M) : outer q d N ≤ (2 + 1 / 2 ^ 94) * √((M : ℝ) / 2 ^ 256) := by
  have Q : (d : ℝ) * q ≤ M := by exact_mod_cast hq
  have S : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have M0 : (0 : ℝ) ≤ M := by positivity
  have r1 : √((d : ℝ) * q / 2 ^ 256) ≤ √((M : ℝ) / 2 ^ 256) := by gcongr
  have r2 : √((d : ℝ) * q * (N + 1) / 2 ^ 512) ≤ 1 / 2 ^ 95 * √((M : ℝ) / 2 ^ 256) := root (by positivity)
    ((by gcongr : _ ≤ (M : ℝ) * (2 ^ 64 + 1) / 2 ^ 512).trans (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith))
  rw [outer]; linarith
/-- The term for a collision of μ. -/
theorem collide_le {n : ℕ} (hi : M ≤ 2 ^ 240) (hq : d * q ≤ M) (hq' : q ≤ M) (hh : h ≤ M) (hn : n ≤ M) :
    0 ≤ ((sharp q d h).under (2 * ·) 0).collide 1 n (1 / 2 ^ 512) ∧
    ((sharp q d h).under (2 * ·) 0).collide 1 n (1 / 2 ^ 512) ≤ 1 / 16 * (M / 2 ^ 256) := by
  have Q : (d : ℝ) * q ≤ M := by exact_mod_cast hq
  have Q' : (q : ℝ) ≤ M := by exact_mod_cast hq'
  have hi' : (M : ℝ) ≤ 2 ^ 240 := by exact_mod_cast hi
  have m3 : ((n + 2 * h : ℕ) : ℝ) ≤ 3 * M := by exact_mod_cast (by omega : n + 2 * h ≤ 3 * M)
  have i : max (2 * (2 : ℝ) - 1) 0 = 3 := by norm_num
  have e : (n : ℝ) + 2 * h = (n + 2 * h : ℕ) := by push_cast; rfl
  simp only [Gains.under, sharp, mul_zero, add_zero, mul_one, Nat.cast_ofNat, i, e]
  refine ⟨le_min (le_min ?_ ?_) ?_, (min_le_right _ _).trans ?_⟩
  · rw [collisionBound]; positivity
  · rw [collisionBound]; positivity
  · simp only [Hybrid.factor]; positivity
  have s := (Hybrid.shape (3 * q) (3 * d) (n + 2 * h) (by positivity) (by positivity)).2
  generalize ((n + 2 * h : ℕ) : ℝ) = m at s m3 e
  have m0 : 0 ≤ m := e ▸ by positivity
  have M0 : (0 : ℝ) ≤ M := by positivity
  have e' := Real.sq_sqrt M0
  have r0 := Real.sqrt_nonneg (M : ℝ)
  generalize √(M : ℝ) = r at e' r0
  have r1 : √(2 * (3 * (d : ℝ)) * (3 * q)) ≤ 5 * r := root (by positivity) (by rw [mul_pow, e']; nlinarith)
  have r2 : √m ≤ 2 * r := root (by positivity) (by rw [mul_pow, e']; linarith)
  calc _ ≤ 4 * (2 * (5 * r) + 2 * r) ^ 2 * (3 * M + 3 * M) * ((1 : ℝ) / 2 ^ 512) := by
        refine mul_le_mul_of_nonneg_right (s.trans ?_) (by positivity)
        gcongr
    _ = 3456 * M * M / 2 ^ 512 := by rw [show (2 * (5 * r) + 2 * r) ^ 2 = 144 * r ^ 2 by ring, e']; ring
    _ ≤ 3456 * 2 ^ 240 * M / 2 ^ 512 := by gcongr
    _ ≤ _ := by linarith
/-- The simulator's steps in root form. -/
theorem stock_root {x e p : ℝ} (hL : L ≤ 13107) (hN : N ≤ 2 ^ 64) (lo : 2 ^ 128 ≤ M) (hi : M ≤ 2 ^ 240) (hq : d * q ≤ M)
    (hq' : q ≤ M) (hh : h ≤ M) (hx : 0 ≤ x) (he : 0 ≤ e) (hp : 0 ≤ p) :
    √(grow x e (stockBound ((sharp q d h).under (2 * ·) 0) L N p)) ≤ √(p + e + 1 / 8 * (M / 2 ^ 256)) + (x + 1 / 2 ^ 200) := by
  have hn : (2 * L + 3) * N + 7 ≤ 2 ^ 100 := (by gcongr : _ ≤ (2 * 13107 + 3) * 2 ^ 64 + 7).trans (by norm_num)
  have hm : L * N ≤ 2 ^ 100 := (by gcongr : _ ≤ 13107 * 2 ^ 64).trans (by norm_num)
  obtain ⟨c0, c1⟩ := collide_le hi hq hq' hh (hn.trans (le_trans (by norm_num) lo))
  have e1 := tiny
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  simp only [stockBound]
  generalize (1 : ℝ) / 2 ^ 6142 = ε at e0 e1
  generalize ((sharp q d h).under (2 * ·) 0).collide 1 ((2 * L + 3) * N + 7) (1 / 2 ^ 512) = c at c0 c1
  generalize (2 * L + 3) * N + 7 = n at hn
  generalize L * N = m at hm
  have lo' : (2 : ℝ) ^ 128 ≤ M := by exact_mod_cast lo
  have Q : (d : ℝ) * q ≤ 2 ^ 240 := by exact_mod_cast hq.trans hi
  have Q' : (q : ℝ) ≤ 2 ^ 240 := by exact_mod_cast hq'.trans hi
  have H : (h : ℝ) ≤ 2 ^ 240 := by exact_mod_cast hh.trans hi
  have A : (n : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hn
  have B : (m : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hm
  simp only [Gains.under, sharp, Gains.quantum, mul_zero, add_zero, mul_one, Nat.cast_ofNat]
  have f : (2 * (q : ℝ) + (n + 2 * h)) * m * ε ≤ 1 / 2 ^ 500 :=
    (by gcongr : _ ≤ (2 * (2 : ℝ) ^ 240 + (2 ^ 100 + 2 * 2 ^ 240)) * 2 ^ 100 * (1 / 2 ^ 900)).trans (by norm_num)
  have g : ((n : ℝ) + 2 * h) * (m * ε) ≤ 1 / 2 ^ 500 :=
    (by gcongr : _ ≤ ((2 : ℝ) ^ 100 + 2 * 2 ^ 240) * (2 ^ 100 * (1 / 2 ^ 900))).trans (by norm_num)
  have r1 : √((2 * (q : ℝ) + (n + 2 * h)) * m * ε) ≤ 1 / 2 ^ 250 := root (by positivity) (f.trans (by norm_num))
  have r2 : √(2 * (d : ℝ) * q * (m * ε)) ≤ 1 / 2 ^ 250 := root (by positivity) (by
    rw [mul_assoc 2]; exact (by gcongr : _ ≤ 2 * (2 : ℝ) ^ 240 * (2 ^ 100 * (1 / 2 ^ 900))).trans (by norm_num))
  refine (three hx (by positivity) (by positivity) he (by positivity) (by positivity) (by positivity)).trans
    (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
  · linarith
  · linarith
theorem quantumBoundSize : QuantumBoundSize := by
  intro G b q d h N p y
  have o0 : 0 ≤ outer q d N := by rw [outer]; positivity
  refine ⟨fun M hb hN lo hi hq hq' hh hp => ?_, fun p' hp => ?_, fun hq => ?_⟩
  · intro P s
    have i0 : 0 ≤ irregular G b := ENNReal.toReal_nonneg
    have m0 : 0 ≤ matrixFails G b := ENNReal.toReal_nonneg
    have k0 : 0 ≤ keyFails b := ENNReal.toReal_nonneg
    have n0 : 0 ≤ inner G b q d h N := by rw [inner]; positivity
    have s0 : 0 ≤ s := by positivity
    have P0 : 0 ≤ P := by positivity
    have i : _ ≤ _ + _ * s := inner_scale (G := G) hb hN lo hq hh
    have o : _ ≤ _ * √s := outer_scale hN hq
    have t : √y ≤ √(_ + _ * s) + _ := stock_root hb.2.2.2 hN lo hi hq hq' hh o0 (add_nonneg n0 i0) hp
    have lo' : (2 : ℝ) ^ 128 ≤ M := by exact_mod_cast lo
    have u : 1 / 2 ^ 64 ≤ √s := Real.le_sqrt_of_sq_le ((by norm_num : _ ≤ (2 : ℝ) ^ 128 / 2 ^ 256).trans (by simp only [s]; gcongr))
    have r : √y ≤ √(P + 3 * s) + (2 + 1 / 2 ^ 90) * √s :=
      t.trans (add_le_add (Real.sqrt_le_sqrt (by simp only [P]; linarith)) (by linarith))
    have w (δ : ℝ) (hδ : 0 < δ) : y ≤ (1 + δ) * (P + 3 * s) + (1 + 1 / δ) * ((2 + 1 / 2 ^ 90) ^ 2 * s) := by
      have := le_split (sq_nonneg _) (by positivity) hδ r
      rwa [mul_pow, Real.sq_sqrt s0] at this
    have o' := outer_scale hN (le_refl (d * q))
    rw [Nat.cast_mul] at o'
    have r' : √y ≤ √(P + 3 * s) + (2 + 1 / 2 ^ 90) * √(d * q / 2 ^ 256) + 1 / 2 ^ 200 := by
      have := Real.sqrt_le_sqrt (show p + (inner G b q d h N + irregular G b) + 1 / 8 * s ≤ P + 3 * s by simp only [P]; linarith)
      linarith [Real.sqrt_nonneg ((d : ℝ) * q / 2 ^ 256)]
    refine ⟨r', (w 1 one_pos).trans ?_, (w (1 / 2 ^ 10) (by positivity)).trans ?_⟩ <;> norm_num <;> linarith
  · exact grow_mono o0 (grow_mono (Real.sqrt_nonneg _) (grow_mono (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (by linarith)))
  · have Q : (2 : ℝ) ^ 254 ≤ d * q := by exact_mod_cast hq
    have r : 1 / 2 ≤ √((d : ℝ) * q / 2 ^ 256) := Real.le_sqrt_of_sq_le ((by norm_num : _ ≤ (2 : ℝ) ^ 254 / 2 ^ 256).trans (by gcongr))
    have o : 1 ≤ outer q d N := by rw [outer]; linarith [Real.sqrt_nonneg ((d : ℝ) * q * (N + 1) / 2 ^ 512)]
    exact one_le_pow₀ (o.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
end Fips204.Sizes
