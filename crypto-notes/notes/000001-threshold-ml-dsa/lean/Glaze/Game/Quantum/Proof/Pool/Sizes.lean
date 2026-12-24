import Glaze.Game.Quantum.Statement.Pool
/-! # The pool against quantum calls: the terms in numbers, and where they pass 1 -/
set_option exponentiation.threshold 700
set_option maxRecDepth 4000
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
namespace Figures
theorem root_of {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b := Real.sqrt_le_iff.2 ⟨hb, h⟩
/-- A power of 2 with one decimal, from its tenth power. -/
theorem tenth {y r : ℝ} {k : ℕ} (e : r * (10 : ℕ) = k) (y0 : 0 ≤ y) (h : y ^ 10 * 2 ^ k ≤ 1) : y ≤ 1 / 2 ^ r := by
  rw [le_div_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) zero_le_one ?_
  rwa [mul_pow, ← Real.rpow_natCast (2 ^ r), ← Real.rpow_mul zero_le_two, e, Real.rpow_natCast, one_pow]
theorem read_off {p a x e l b c : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) (s0 : 0 ≤ l + e) (c0 : 0 ≤ c) (hx : x ≤ b) (hs : l + e ≤ c ^ 2)
    (h : Near p (a + l) x e) : p ≤ a + 2 * b * √a + (b + c) ^ 2 := by
  have r := root_of c0 hs
  have s : √(a + l + e) ≤ √a + √(l + e) := by
    rw [add_assoc]; refine root_of (by positivity) ?_
    rw [add_sq, Real.sq_sqrt a0, Real.sq_sqrt s0]
    have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (l + e))
    linarith
  have w : p ≤ (√(a + l + e) + x) ^ 2 := (le_max_left p 0).trans ((Real.sq_sqrt' (x := p)).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2))
  rw [add_sq, Real.sq_sqrt (by linarith)] at w
  have u : x * √(a + l + e) ≤ b * (√a + c) := mul_le_mul hx (by linarith) (Real.sqrt_nonneg _) (x0.trans hx)
  have v : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ x0 hx 2
  nlinarith
variable {q d h M N Qr : ℕ}
theorem root_nonneg : 0 ≤ poolRoot q d h M N Qr := by unfold poolRoot; generalize poolReads h M = c; positivity
theorem plain_nonneg : 0 ≤ poolPlain q h M N Qr := by unfold poolPlain; generalize poolReads h M = c; positivity
variable {k : ℝ} (q' : (q : ℝ) ≤ k) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 103) (hM : M ≤ 2 ^ 77) (hN : N ≤ 20) (hr : Qr ≤ 2 ^ 64)
include hh hM in
theorem reads_le : (poolReads h M : ℝ) ≤ 1.6 * 2 ^ 103 := by
  have : (poolReads h M : ℝ) ≤ (2 ^ 103 + 2 ^ 102 + 2 ^ 25 : ℕ) := Nat.cast_le.2 (by unfold poolReads; omega)
  exact this.trans (by norm_num)
include hN in
theorem pairs_le : (N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast (Nat.choose_le_choose 2 hN).trans (by decide)
include q' hh hM hN hr
theorem plain_le : poolPlain q h M N Qr ≤ (1.6 * 2 ^ 103 * (190 + 2) + 20 ^ 4 + (k + 1.6 * 2 ^ 103) * (2 * 2 ^ 64)) / 2 ^ 256 +
    (72 * (k + 1.6 * 2 ^ 103) ^ 3 + (1.6 * 2 ^ 103 + 2 * 2 ^ 64) * (2 * 2 ^ 64)) / 2 ^ 512 := by
  have c' := reads_le hh hM; have p' := pairs_le hN
  have n' : (N : ℝ) ≤ 20 := by exact_mod_cast hN
  have r' : (Qr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have k0 := q.cast_nonneg.trans q'
  unfold poolPlain; generalize poolReads h M = c at c' ⊢; dsimp only; gcongr
include hd
theorem root_le : poolRoot q d h M N Qr ≤ 2 * √(2 ^ 64 * k * 190 / 2 ^ 256) + 2 * √(2 ^ 64 * k / 2 ^ 256) +
    8 * (k + 1.6 * 2 ^ 103) * √(2 ^ 6 * (2 ^ 77 + 1) / 2 ^ 512) + √((k + 1.6 * 2 ^ 103) * (2 * 2 ^ 64) / 2 ^ 256) +
    2 * √(2 ^ 64 * k * (2 * 2 ^ 64) / 2 ^ 512) := by
  have c' := reads_le hh hM; have p' := pairs_le hN
  have d' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
  have m' : (M : ℝ) ≤ 2 ^ 77 := by exact_mod_cast hM
  have r' : (Qr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have k0 := q.cast_nonneg.trans q'
  unfold poolRoot; generalize poolReads h M = c at c' ⊢; dsimp only; gcongr
end Figures
open Figures

theorem poolSizes : PoolSizes := by
  intro n q hq d hd h hh M hM N hN Qr hr ha x e l
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have r₃ : √(2 ^ 6 * (2 ^ 77 + 1) / 2 ^ 512) ≤ 1 / 2 ^ 214 := root_of (by positivity) (by norm_num)
  have hx : x ≤ 31 / 2 ^ 32 := by
    have r₁ : √(2 ^ 64 * 2 ^ 128 * 190 / 2 ^ 256) ≤ 13.79 / 2 ^ 32 := root_of (by positivity) (by norm_num)
    have r₂ : √(2 ^ 64 * 2 ^ 128 / 2 ^ 256) ≤ 1 / 2 ^ 32 := root_of (by positivity) (by norm_num)
    have r₄ : √((2 ^ 128 + 1.6 * 2 ^ 103) * (2 * 2 ^ 64) / 2 ^ 256) ≤ 1.415 / 2 ^ 32 := root_of (by positivity) (by norm_num)
    have r₅ : √(2 ^ 64 * 2 ^ 128 * (2 * 2 ^ 64) / 2 ^ 512) ≤ 1 / 2 ^ 127 := root_of (by positivity) (by norm_num)
    refine (root_le q' hd hh hM hN hr).trans (le_trans (b := 2 * (13.79 / 2 ^ 32) + 2 * (1 / 2 ^ 32) +
      8 * (2 ^ 128 + 1.6 * 2 ^ 103) * (1 / 2 ^ 214) + 1.415 / 2 ^ 32 + 2 * (1 / 2 ^ 127)) (by gcongr) (by norm_num))
  have he : e ≤ 2.001 / 2 ^ 64 := (plain_le q' hh hM hN hr).trans (by norm_num)
  have l0 : 0 ≤ l := by simp only [l, poolLoss]; positivity
  have hl : l ≤ 0.1522 / 2 ^ 64 := by
    have p' := pairs_le hN
    have n' : (N : ℝ) ≤ 20 := by exact_mod_cast hN
    have m' : (M : ℝ) ≤ 2 ^ 77 := by exact_mod_cast hM
    have r' : (Qr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
    have a' : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
    simp only [l, poolLoss, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    refine le_trans (b := 12 * (2 ^ 25 * (2 ^ 77 + 1) + 2 ^ 10 * (2 ^ 77 + 32) + 2 ^ 72 * 20 ^ 2) ^ 2 / 2 ^ 513 +
      (3 * 20 + 2 * 190) * (2 ^ 25 * (2 ^ 77 + 1) + 2 ^ 10 * (2 ^ 77 + 32) + 2 ^ 72 * 20 ^ 2) / 2 ^ 256 +
      2 * 2 ^ 64 / (240 * 8380417 * 2 ^ 13 + 1) ^ 3 + 2 ^ 72 / (240 * 8380417 * 2 ^ 13 + 1) ^ 4) (by gcongr) (by norm_num)
  have s0 : 0 ≤ l + e := add_nonneg l0 plain_nonneg
  refine ⟨(pow_le_pow_left₀ root_nonneg hx 2).trans (by norm_num), he.trans (tenth (k := 629) (by norm_num) (by positivity) (by norm_num)),
    hl.trans (tenth (k := 667) (by norm_num) (by positivity) (by norm_num)), fun p a a0 near => ⟨?_, fun hq => ?_⟩⟩
  · exact (read_off a0 root_nonneg s0 (c := 1.47 / 2 ^ 32) (by positivity) hx ((add_le_add hl he).trans (by norm_num)) near).trans
      (add_le_add_right (tenth (k := 539) (by norm_num) (by positivity) (by norm_num)) _)
  · have q' : (q : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hq
    have r₁ : √(2 ^ 64 * 2 ^ 96 * 190 / 2 ^ 256) ≤ 13.79 / 2 ^ 48 := root_of (by positivity) (by norm_num)
    have r₂ : √(2 ^ 64 * 2 ^ 96 / 2 ^ 256) ≤ 1 / 2 ^ 48 := root_of (by positivity) (by norm_num)
    have r₄ : √((2 ^ 96 + 1.6 * 2 ^ 103) * (2 * 2 ^ 64) / 2 ^ 256) ≤ 20.3 / 2 ^ 48 := root_of (by positivity) (by norm_num)
    have r₅ : √(2 ^ 64 * 2 ^ 96 * (2 * 2 ^ 64) / 2 ^ 512) ≤ 1 / 2 ^ 127 := root_of (by positivity) (by norm_num)
    have hx : x ≤ 50 / 2 ^ 48 := (root_le q' hd hh hM hN hr).trans (le_trans (b := 2 * (13.79 / 2 ^ 48) + 2 * (1 / 2 ^ 48) +
      8 * (2 ^ 96 + 1.6 * 2 ^ 103) * (1 / 2 ^ 214) + 20.3 / 2 ^ 48 + 2 * (1 / 2 ^ 127)) (by gcongr) (by norm_num))
    have he : e ≤ 1 / 2 ^ 87 := (plain_le q' hh hM hN hr).trans (by norm_num)
    exact (read_off a0 root_nonneg s0 (c := 0.391 / 2 ^ 32) (by positivity) hx ((add_le_add hl he).trans (by norm_num)) near).trans
      (add_le_add_right (tenth (k := 667) (by norm_num) (by positivity) (by norm_num)) _)

theorem poolVoid : PoolVoid := by
  intro q d h M N Qr
  have c : (q + h : ℝ) ≤ q + (poolReads h M : ℕ) := add_le_add_right (Nat.cast_le.2 (Nat.le_add_right ..)) _
  refine ⟨fun H => ?_, fun H => ?_⟩
  · unfold poolRoot; generalize poolReads h M = s at c ⊢; dsimp only
    have z := Real.sqrt_nonneg
    have t : 0 ≤ 8 * ((q : ℝ) + s) * √(2 ^ 6 * (M + 1) / 2 ^ 512) := by positivity
    rcases H with H | H
    · have H' : (2 : ℝ) ^ 254 ≤ d * q * N.choose 2 := by exact_mod_cast H
      have : 1 / 2 ≤ √(d * q * N.choose 2 / 2 ^ 256) :=
        Real.le_sqrt_of_sq_le (le_trans (b := 2 ^ 254 / 2 ^ 256) (by norm_num) (by gcongr))
      linarith [z (d * q / 2 ^ 256), z ((q + s) * (2 * Qr) / 2 ^ 256), z (d * q * (2 * Qr) / 2 ^ 512)]
    · have H' : (2 : ℝ) ^ 255 ≤ (q + h) * Qr := by exact_mod_cast H
      have : 1 ≤ √((q + s) * (2 * Qr) / 2 ^ 256) := by
        refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 ?_)
        have := mul_le_mul_of_nonneg_right c Qr.cast_nonneg
        linarith
      linarith [z (d * q / 2 ^ 256), z (d * q * N.choose 2 / 2 ^ 256), z (d * q * (2 * Qr) / 2 ^ 512)]
  · have H' : (2 : ℝ) ^ 169 ≤ q + h := by exact_mod_cast H
    unfold poolPlain; generalize poolReads h M = s at c ⊢; dsimp only
    have k := pow_le_pow_left₀ (by positivity) (H'.trans c) 3
    refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).2 (le_add_of_le_of_nonneg ?_ (by positivity)))
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left k (by norm_num))

end Glaze.Game.Quantum.Pool
