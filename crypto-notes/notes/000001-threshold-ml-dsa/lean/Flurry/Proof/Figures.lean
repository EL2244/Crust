import Flurry.Statement.Figures
import Flurry.Proof.Rows
/-! # The bound in numbers -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function

theorem exp_small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ 12) : Real.exp x ≤ 1.0005 := by
  have := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
  exact this.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
/-- With no term beside the root, the root and the square cancel. -/
theorem guarded_le {G : Setting} {qS qD : ℕ} {b : Losses} {rest rest' : ℝ} (h : rest ≤ rest') (h0 : 0 ≤ rest') (x : b.pairX = 0) :
    guarded G qS qD b rest 0 ≤ b.collide + (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256) + (rest' + G.N * qS / 2 ^ 256 + b.pairE) := by
  unfold guarded
  rw [x, NNReal.coe_zero, add_zero, add_zero]
  refine add_le_add le_rfl ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
    (y := rest' + G.N * qS / 2 ^ 256 + b.pairE) (by linarith)) 2).trans_eq (Real.sq_sqrt (by positivity)))
set_option exponentiation.threshold 400 in
theorem smalls {N qS qD m : ℕ} (N7 : (N : ℝ) ≤ 128) (S64 : (qS : ℝ) ≤ 2 ^ 64) (D64 : (qD : ℝ) ≤ 2 ^ 64) (m0 : (m : ℝ) ≤ 2 ^ 128) :
    (qD : ℝ) ^ 2 / 2 ^ 385 ≤ 1 / 2 ^ 200 ∧ (qD : ℝ) ^ 2 / 2 ^ 384 ≤ 1 / 2 ^ 200 ∧ (m : ℝ) * (2 * qS : ℕ) / 2 ^ 384 ≤ 1 / 2 ^ 190 ∧
    (N : ℝ) ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 200 ∧ (N : ℝ) * (2 * qS : ℕ) / 2 ^ 256 ≤ 1 / 2 ^ 180 := by
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ ((2 : ℝ) ^ 64) ^ 2 / 2 ^ 385 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ ((2 : ℝ) ^ 64) ^ 2 / 2 ^ 384 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (2 : ℝ) ^ 128 * (2 * 2 ^ 64) / 2 ^ 384 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (128 : ℝ) ^ 2 / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (128 : ℝ) * (2 * 2 ^ 64) / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
set_option exponentiation.threshold 400 in
theorem smalls72 {N qS qD m : ℕ} (N7 : (N : ℝ) ≤ 128) (S72 : (qS : ℝ) ≤ 2 ^ 72) (D64 : (qD : ℝ) ≤ 2 ^ 64) (m0 : (m : ℝ) ≤ 2 ^ 128) :
    (qD : ℝ) ^ 2 / 2 ^ 385 ≤ 1 / 2 ^ 200 ∧ (qD : ℝ) ^ 2 / 2 ^ 384 ≤ 1 / 2 ^ 200 ∧ (m : ℝ) * qS / 2 ^ 384 ≤ 1 / 2 ^ 184 ∧
    (N : ℝ) ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 200 ∧ (N : ℝ) * qS / 2 ^ 256 ≤ 1 / 2 ^ 177 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ ((2 : ℝ) ^ 64) ^ 2 / 2 ^ 385 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ ((2 : ℝ) ^ 64) ^ 2 / 2 ^ 384 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (2 : ℝ) ^ 128 * 2 ^ 72 / 2 ^ 384 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (128 : ℝ) ^ 2 / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (128 : ℝ) * 2 ^ 72 / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
theorem one_key {r s x y u : ℝ} (r0 : 1 ≤ r) (r1 : r ≤ 1.0005) (s0 : 0 ≤ s) (s1 : s ≤ 1.62) (y0 : 0 ≤ y) (u0 : 0 ≤ u) :
    r * s * (x + r * (y + u)) ≤ 1.622 * (|x| + y) + 2 * u := by
  have a := le_abs_self x
  have a0 := abs_nonneg x
  generalize |x| = z at *
  calc _ ≤ r * s * (1.0005 * (z + y + u)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ 1.0005 * 1.62 * (1.0005 * (z + y + u)) := by gcongr
    _ ≤ _ := by nlinarith
set_option exponentiation.threshold 1000 in
theorem twins {U : ℕ} (h : (U : ℝ) ≤ 2 ^ 64) : (U : ℝ) * (2 * (U ^ 2 / 2 ^ 1000)) ≤ 1 / 2 ^ 200 :=
  calc _ ≤ (2 : ℝ) ^ 64 * (2 * ((2 ^ 64) ^ 2 / 2 ^ 1000)) := by gcongr
    _ ≤ _ := by norm_num
set_option exponentiation.threshold 400 in
theorem last_sum {L a b c d e : ℝ} (S0 : 0 ≤ L) (ha : a ≤ 1 / 2 ^ 257) (hb : b ≤ 1 / 2 ^ 200) (hc : c ≤ 1 / 2 ^ 200)
    (hd : d ≤ 1 / 2 ^ 177) (he : e ≤ 1 / 2 ^ 128) : a + (b + c) + (1 / 2 ^ 200 + 1 / 2 ^ 184 + 1 / 2 ^ 192 + 1 / 2 ^ 257 +
      1.0005 * (1 / 2 ^ 200 + 1.0005 * (1 / 2 ^ 156 + (1.622 * L + 1 / 2 ^ 200))) + d + e) ≤
      1.63 * L + (1 / 2 ^ 128 + 1 / 2 ^ 150) := by
  linarith
set_option exponentiation.threshold 1000 in
/-- The terms of the one-more bound in numbers, for a player on wide rows behind a wrapper with n₀ hash calls of its own. -/
theorem terms_le {G : Setting} {w q n₀ qS qD v : ℕ} (ℬ : Player G (Strong.Many G w)) (wide : G.Wide) (h3 : G.N ≤ 128)
    (hq : q + mine G qS + 7 * w + n₀ ≤ 2 ^ 128) (hS : qS ≤ 2 ^ 72) (hD : qD ≤ 2 ^ 64) (hU : G.U + v ≤ 2 ^ 64) :
    Strong.terms (1 / 2 ^ 77) 25 6 ℬ qS qD v ((Rules.counted q).under id n₀) ≤
      (if 1 < w then World.rom.msis65 (Strong.toMsis ℬ) else 0) + (1.63 * ∑ τ ∈ range G.U,
        (|World.rom.mlwe65 (toKey 25 6 Strong.Past (Strong.wrap ℬ) τ)| + World.rom.stmsis65 (Strong.toSis ℬ τ)) +
        (1 / 2 ^ 128 + 1 / 2 ^ 150)) := by
  refine add_le_add le_rfl ?_
  set L := ∑ τ ∈ range G.U, (|World.rom.mlwe65 (toKey 25 6 Strong.Past (Strong.wrap ℬ) τ)| + World.rom.stmsis65 (Strong.toSis ℬ τ))
  have s0 (τ) : 0 ≤ World.rom.stmsis65 (Strong.toSis ℬ τ) := ENNReal.toReal_nonneg
  have S0 : 0 ≤ L := sum_nonneg fun τ _ => add_nonneg (abs_nonneg _) (s0 τ)
  have v64 : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : v ≤ 2 ^ 64)
  have r1 : rounding v ≤ 1.0005 := exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have r0 : 1 ≤ rounding v := Real.one_le_exp (by positivity)
  have e1 : Real.exp (v / 2 ^ 97) ≤ 1.0005 := exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have p1 : (1 + 1 / 2 ^ 77 : ℝ) ^ (G.U + v) ≤ 1.0005 := by
    refine (pow_le_pow_left₀ (by positivity) (b := Real.exp (1 / 2 ^ 77)) (by linarith [Real.add_one_le_exp (1 / 2 ^ 77 : ℝ)]) _).trans ?_
    rw [← Real.exp_nat_mul]
    have : ((G.U + v : ℕ) : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hU
    exact exp_small (by positivity) (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
  have U64 : (G.U : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : G.U ≤ 2 ^ 64)
  have k1 : keyTerms 25 6 Strong.Past (Strong.wrap ℬ) v (fun τ => World.rom.stmsis65 (Strong.toSis ℬ τ)) ≤
      1.622 * L + 1 / 2 ^ 200 := by
    refine le_trans (sum_le_sum fun τ _ => one_key r0 r1 (Real.exp_pos _).le Rows.rowsFit.2.1 (s0 τ) (by positivity)) ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add le_rfl (twins U64)
  set m := mine G qS
  have hq' : (q : ℝ) + m + 7 * w + n₀ ≤ 2 ^ 128 := by exact_mod_cast hq
  have N7 : (G.N : ℝ) ≤ 128 := by exact_mod_cast h3
  have S72 : (qS : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hS
  have D64 : (qD : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hD
  have up {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) : (x.toNNReal : ℝ) ≤ y := by rw [Real.coe_toNNReal']; exact max_le h h0
  set s : ℝ := q + m + 7 * w + n₀
  have s0' : 0 ≤ s := by positivity
  have m0 : (m : ℝ) ≤ 2 ^ 128 := by
    have : (0 : ℝ) ≤ q + 7 * w + n₀ := by positivity
    linarith
  set b := Losses.of (((Rules.counted q).under id n₀).under id (7 * w)) m G.N qD v with hb
  have one : ((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ) = s := by push_cast; ring
  have sq : s * (s - 1) / 2 ≤ 2 ^ 255 := by nlinarith
  have b1 : (b.collide : ℝ) ≤ 1 / 2 ^ 257 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ) - 1) / 2 *
      (1 / 2 ^ 512) ≤ _
    rw [one]; linarith) (by positivity)
  have b2 : (b.pairE : ℝ) ≤ 1 / 2 ^ 128 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (1 / 2 ^ 256) ≤ _
    rw [one]; calc _ ≤ (2 : ℝ) ^ 128 * (1 / 2 ^ 256) := by gcongr
      _ = _ := by norm_num) (by positivity)
  have b3 : (b.seedE : ℝ) ≤ 1 / 2 ^ 192 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (qD / 2 ^ 384) ≤ _
    rw [one]; calc _ ≤ (2 : ℝ) ^ 128 * (2 ^ 64 / 2 ^ 384) := by gcongr
      _ = _ := by norm_num) (by positivity)
  have b4 : (b.factorE : ℝ) ≤ 1 / 2 ^ 257 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ) - 1) / 2 /
      ((2 ^ 512 : ℕ) : ℝ) ≤ _
    rw [one, div_le_iff₀ (by positivity)]; push_cast; linarith) (by positivity)
  have b5 : (b.point : ℝ) ≤ 1 / 2 ^ 200 := up (by
    show (((2 : ℕ) : ℝ) * q + ((m + 2 * (7 * w) + 2 * n₀ : ℕ) : ℝ)) * (16 * (G.N + 1) * v / 2 ^ 1000) ≤ _
    have : ((2 : ℕ) : ℝ) * q + ((m + 2 * (7 * w) + 2 * n₀ : ℕ) : ℝ) ≤ 2 ^ 129 := by
      push_cast; have : (0 : ℝ) ≤ m := by positivity
      linarith
    calc _ ≤ (2 : ℝ) ^ 129 * (16 * (128 + 1) * 2 ^ 64 / 2 ^ 1000) := by gcongr
      _ ≤ _ := by norm_num)
    (by positivity)
  have x1 : b.pairX = 0 := Real.toNNReal_zero
  have x2 : (b.seedX : ℝ) + b.factorX = 0 := by rw [show b.seedX = 0 from Real.toNNReal_zero, show b.factorX = 0 from rfl]; simp
  have d : deferred Strong.Past (Strong.wrap ℬ) v ≤ 1 / 2 ^ 156 := by
    rw [deferred, if_pos wide, div_le_iff₀ (by positivity)]; linarith
  have inner : (1 + 1 / 2 ^ 77 : ℝ) ^ (G.U + v) * (b.point + Real.exp (v / 2 ^ 97) * (deferred Strong.Past (Strong.wrap ℬ) v +
      keyTerms 25 6 Strong.Past (Strong.wrap ℬ) v fun τ => World.rom.stmsis65 (Strong.toSis ℬ τ))) ≤
      1.0005 * (1 / 2 ^ 200 + 1.0005 * (1 / 2 ^ 156 + (1.622 * L + 1 / 2 ^ 200))) :=
    (mul_le_mul_of_nonneg_left (add_le_add b5 ((mul_le_mul_of_nonneg_left (add_le_add d k1) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right e1 (by positivity)))) (by positivity)).trans (mul_le_mul_of_nonneg_right p1 (by positivity))
  obtain ⟨t1, t2, t3, t4, t5⟩ := smalls72 N7 S72 D64 m0
  unfold Flurry.terms
  rw [x2]
  exact (guarded_le (rest' := 1 / 2 ^ 200 + 1 / 2 ^ 184 + 1 / 2 ^ 192 + 1 / 2 ^ 257 +
    1.0005 * (1 / 2 ^ 200 + 1.0005 * (1 / 2 ^ 156 + (1.622 * L + 1 / 2 ^ 200))))
    (add_le_add (add_le_add (add_le_add (add_le_add t1 t3) b3) b4) inner) (by positivity) x1).trans (last_sum S0 b1 t2 t4 t5 b2)
set_option exponentiation.threshold 400 in
/-- For a classical adversary the step to uniform pair keys adds at most 2^-128. -/
theorem hashing_counted {q n₀ m : ℕ} {x y : ℝ} (h : x ≤ y) (y0 : 0 ≤ y) (hq : q + m + n₀ ≤ 2 ^ 128) :
    hashing ((Rules.counted q).under id n₀) m x ≤ y + 1 / 2 ^ 128 := by
  have e : (((1 : ℕ) : ℝ) * q + ((m + 1 * n₀ : ℕ) : ℝ)) * (1 / 2 ^ 256) ≤ 1 / 2 ^ 128 := by
    have : ((1 : ℕ) : ℝ) * q + ((m + 1 * n₀ : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : 1 * q + (m + 1 * n₀) ≤ 2 ^ 128)
    calc _ ≤ (2 : ℝ) ^ 128 * (1 / 2 ^ 256) := by gcongr
      _ = _ := by norm_num
  show (√(x + (((1 : ℕ) : ℝ) * q + ((m + 1 * n₀ : ℕ) : ℝ)) * (1 / 2 ^ 256)) + 0) ^ 2 ≤ _
  rw [add_zero]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (add_le_add h e)) 2).trans_eq (Real.sq_sqrt (by positivity))
theorem twin_nonneg {G : Setting} {w : ℕ} (ℬ : Player G (Strong.Many G w)) :
    0 ≤ if 1 < w then World.rom.msis65 (Strong.toMsis ℬ) else 0 := by
  split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
theorem figures_of (h : Adversaries) : Figures := by
  intro N T U C h1 h2 h3 G I _ K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU
  let ℬ := toIdeal S 𝒜
  have fit := Rows.fit true N T U C h1 h2 (by simp only [Common.q]; omega)
  have keeps : G.Keeps 25 6 := Rows.keeps true N T U C
  have wide : G.Wide := (Rows.rowsFit.1 true N T U C h1 h2 (by simp only [Common.q]; omega)).2.2
  refine ((h G _ 25 6 fit keeps I K S qI ap bd w qS qD v q).1 𝒜 mv c).trans ?_
  have L0 : 0 ≤ lattice (toKey 25 6) Strong.toSis S 𝒜 := sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have t0 := twin_nonneg ℬ
  have k := hashing_counted (terms_le ℬ wide h3 hq (by omega) hD hU) (add_nonneg t0 (add_nonneg (mul_nonneg (by norm_num) L0) (by positivity)))
    (q := q) (n₀ := 2 * (qI + 1) * N ^ 2 * (qS + 2)) (m := mine G (2 * qS)) (by omega)
  have e : (1 / 2 ^ 128 + 1 / 2 ^ 150 : ℝ) + 1 / 2 ^ 128 ≤ 1.01 / 2 ^ 127 := by norm_num
  simp only [bound, outer, lattice, one_mul, add_assoc (_ + ∑ x ∈ pairs G, _)]
  exact add_le_add le_rfl (k.trans (by linarith))
end Flurry.Setup
