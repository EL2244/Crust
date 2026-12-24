import MoulinTracked.Signer.Proof.Kits
/-! # The stock game and the figures -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical Real LowBits
set_option exponentiation.threshold 6000

theorem positive : Positive := fun C A =>
  ((Hop.chance_nonneg _ _).trans (to_lattices C A)).trans (add_le_add le_rfl (by norm_num))
theorem toStock_holds : ToStock := fun C A pre S N L h h' => by
  have up (B) : World.rom.nma65 true B ≤ World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom B)) +
      (1 / 2 ^ 200 + cone N + N / 2 ^ 512) :=
    (Common.LowBits.Main.keyOnly .rom true Stock.key L B).trans_le ((Common.LowBits.Main.forStockKeys L h h').1 pre S N _).1
  have a := up ((forger C).run A)
  have b := up (KeyOnly.signWith .rom pre (2 ^ 17) ((finder C).run A))
  have c := KeyOnly.recovered_key_forges.1 Stock.key pre (2 ^ 17) ((finder C).run A) short_key
  have d := KeyOnly.stock_signer_answers.2 pre
  unfold toForgery toStock
  unfold World.nma65 at a b ⊢
  generalize (2 : ℝ) ^ 512 = u at *; generalize 1 / (2 : ℝ) ^ 171 = u' at *; generalize (2 ^ 17 : ℕ) = K at *
  linarith
theorem bound_mono {l : Loss} (a1 : 1 ≤ l.a) (c0 : 0 ≤ l.c) (e0 : 0 ≤ l.e) (Q : ℕ) {α Y Z : ℝ} (h1 : 1 < α) (y0 : 0 ≤ Y) (h : Y ≤ Z) :
    bound l Q α Y ≤ bound l Q α Z := by
  have θ : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have o : 0 ≤ ((l.a : ℝ) - 1) / l.a := div_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 a1)) (Nat.cast_nonneg _)
  unfold bound
  gcongr
theorem atStock : AtStock := fun _ _ H C α A n d h M pre S N L hC a1 c0 e0 h1 h2 hn hs q l l' =>
  ((H C α hC h1 h2).2 A n d h M hn hs q).1.trans (bound_mono a1 c0 e0 _ h1
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _))
    (add_le_add (toStock_holds C _ pre S N L l l') le_rfl))
theorem bound_figure {a E Q : ℕ} {c k p Y Z w : ℝ} (hQ : Q ≤ 2 ^ 22) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) (w1 : w ≤ 1)
    (z0 : 0 ≤ Y + 1 / 2 ^ 4000) (hZ : Y + 1 / 2 ^ 4000 ≤ Z) (h : w ≤ bound ⟨a, c, 1 / 2 ^ E⟩ Q 4096 Y) :
    w ≤ k * Z ^ p + 1.05 / 2 ^ E := by
  have Z0 := z0.trans hZ
  have t0 : (0 : ℝ) < 1 / 2 ^ E := by positivity
  have t1 : (1 / 2 ^ 131 : ℝ) ≤ 1 / 2 ^ E := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hE)
  have t2 : (1.05 / 2 ^ E : ℝ) = 1.05 * (1 / 2 ^ E) := by ring
  rcases le_or_gt 1 Z with one | one
  · have := one_le_rpow one p0
    nlinarith
  have o : 0 ≤ ((a : ℝ) - 1) / a := div_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 a1)) (Nat.cast_nonneg _)
  have hQ' : (Q : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hQ
  have x : exp ((1 + Q) * 4096 / 10 ^ 12) ≤ 1.0175 :=
    (exp_le_exp.2 (show _ ≤ 1718 / 10 ^ 5 by nlinarith)).trans (Moulin.Proof.Chain.exp_le (by norm_num) (by norm_num) (by norm_num))
  have u : (1 / 1.023 : ℝ) ≤ (1 / 2 ^ E) ^ (1 / 4096 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) t1 (by norm_num))
    rw [rpow_def_of_pos (by positivity), one_div (2 ^ 131 : ℝ), log_inv, log_pow]
    have := log_two_lt_d9
    refine le_trans ?_ (add_one_le_exp _)
    push_cast; linarith
  have small : (1 / 2 ^ 198 : ℝ) ≤ 0.0009 * (1 / 2 ^ E) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left t1 (by norm_num))
  have tiny : (1 / 2 ^ 1000 : ℝ) ≤ 0.001 * (1 / 2 ^ E) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left t1 (by norm_num))
  have b : (1.0001 * (c * (Y + 1 / 2 ^ 4000) ^ (((a : ℝ) - 1) / a) + 1 / 2 ^ E) + 1 / 2 ^ 198) ^ (1 - 1 / 4096 : ℝ) ≤
      1.0001 * c * Z ^ p + 1.001 * (1 / 2 ^ E / (1 / 1.023)) := by
    have r0 := rpow_nonneg z0 (((a : ℝ) - 1) / a)
    refine (rpow_le_rpow (by positivity) (show _ ≤ 1.0001 * c * (Y + 1 / 2 ^ 4000) ^ (((a : ℝ) - 1) / a) + 1.001 * (1 / 2 ^ E) by
      linarith) (by norm_num)).trans ((rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans
      (add_le_add ?_ ?_))
    · rw [mul_rpow (by positivity) r0, ← rpow_mul z0]
      exact mul_le_mul (rpow_le_self_of_one_le (by linarith) (by norm_num)) ((rpow_le_rpow z0 hZ (by positivity)).trans
        (rpow_le_rpow_of_exponent_ge' Z0 one.le p0 hp)) (rpow_nonneg z0 _) (by positivity)
    · rw [mul_rpow (by norm_num) t0.le, rpow_sub t0, rpow_one]
      exact mul_le_mul (rpow_le_self_of_one_le (by norm_num) (by norm_num))
        (div_le_div_of_nonneg_left t0.le (by norm_num) u) (by positivity) (by norm_num)
  have y := mul_le_mul x (add_le_add b tiny) (by positivity) (by norm_num)
  have zp := rpow_nonneg Z0 p
  have := mul_le_mul_of_nonneg_right hk zp
  unfold bound at h
  dsimp only at h
  generalize (1 / 2 ^ E : ℝ) = t at *
  have : t / (1 / 1.023) = 1.023 * t := by ring
  nlinarith
theorem inNumbers [Kit] {N a E : ℕ} {c k p : ℝ} (H : Holds (Within N) fun _ => ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : InNumbers N k p E :=
  fun C A n d h M r hQ hn hs hd q => by
  obtain ⟨a, b, -⟩ := (H C 4096 r (by norm_num) (by norm_num)).2 A n d h M hn hs
    ((by omega : n + h + M ≤ n + h + 64 * (M + 2)).trans (q.trans (by norm_num)))
  have one : (game C .mu).chance A.shadow ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ toForgery C A.shadow := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨bound_figure hQ a1 c1 hE hk p0 hp one (add_nonneg (add_nonneg f0 (sq_nonneg _)) (by positivity)) ?_ a,
    bound_figure hQ a1 c1 hE hk p0 hp one (positive C _) le_rfl b⟩
  have e1 : √((((64 * (M + 2) : ℕ) : ℝ) + (1 : ℕ) * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 166 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (((64 * (M + 2) : ℕ) : ℝ) + (1 : ℕ) * h) ≤ 2 ^ 180 := by
      have : 64 * (M + 2) + 1 * h ≤ 2 ^ 180 := (by omega : _ ≤ n + h + 64 * (M + 2)).trans q
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have e2 : √(((1 : ℕ) : ℝ) * d * n * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 76 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : ((1 : ℕ) : ℝ) * d * n ≤ 2 ^ 360 := by
      have : 1 * d * n ≤ 2 ^ 180 * 2 ^ 180 := Nat.mul_le_mul ((by omega : _ ≤ n + h + 64 * (M + 2)).trans q)
        ((by omega : _ ≤ n + h + 64 * (M + 2)).trans q)
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have := pow_le_pow_left₀ (by positivity) (add_le_add e1 (mul_le_mul_of_nonneg_left e2 zero_le_two)) 2
  have u : ((1 / 2 ^ 166 + 2 * (1 / 2 ^ 76)) ^ 2 + 1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
  change _ + (_ + _) ^ 2 + _ ≤ _
  linarith
theorem figure : Figure :=
  ⟨⟨@inNumbers lines18 _ _ _ _ _ _ row0.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers lines18 _ _ _ _ _ _ row1.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    @inNumbers lines35 _ _ _ _ _ _ row2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers lines35 _ _ _ _ _ _ row3.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
end MoulinTracked.Signer
