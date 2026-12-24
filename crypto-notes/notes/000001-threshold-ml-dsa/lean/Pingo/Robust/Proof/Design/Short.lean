import Pingo.Robust.Statement.Responses
import Pingo.Robust.Proof.Design.Audit
import Common.Tools.GaussTail

/-! # An honest nonce meets the eleven bounds on its length -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open Classical Real Common JointTest JointTest.Proof Common.Gauss
open Finset hiding image
open scoped ENNReal

/-- The squares on `2 j` of the places pass `κ` times their mean with chance at most `(κ e^(1 - κ))^j`. -/
theorem part_tail {m j : ℕ} (S : Finset (Fin m)) (hS : #S = 2 * j) {s κ T : ℝ} (hs : 0 < s) (hκ : 1 ≤ κ) (hT : κ * s ^ 2 * (2 * j) ≤ T) :
    mean (each m fun _ => gauss s) (fun x => ind (T ≤ ∑ i ∈ S, (x i : ℝ) ^ 2)) ≤ .ofReal ((κ * exp (1 - κ)) ^ j) := by
  have k0 : 0 < κ := by linarith
  set l := (1 - 1 / κ) / (2 * s ^ 2) with hl
  have l0 : 0 ≤ l := div_nonneg (by rw [sub_nonneg, div_le_one k0]; exact hκ) (by positivity)
  have e : 1 - 2 * l * s ^ 2 = κ⁻¹ := by rw [hl]; field_simp; ring
  have one := mgf_square hs l0 (by have := inv_pos.2 k0; linarith)
  rw [e, sqrt_inv, inv_inv] at one
  have p (x : Fin m → ℤ) : ENNReal.ofReal (exp (l * ∑ i ∈ S, (x i : ℝ) ^ 2)) =
      ∏ i, if i ∈ S then .ofReal (exp (l * (x i : ℝ) ^ 2)) else 1 := by
    rw [prod_ite_mem, univ_inter, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, mul_sum]
  refine (chernoff _ (fun x : Fin m → ℤ => ∑ i ∈ S, (x i : ℝ) ^ 2) l0 (K := j * log κ) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · simp only [p]
    rw [mean_each_prod (fun _ => gauss s) fun i x => if i ∈ S then .ofReal (exp (l * (x : ℝ) ^ 2)) else 1]
    refine (prod_le_prod' (g := fun i => if i ∈ S then .ofReal √κ else 1) fun i _ => ?_).trans_eq ?_
    · split_ifs
      exacts [one, (mean_const _ _).le]
    · rw [prod_ite_mem, univ_inter, prod_const, hS, pow_mul, ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt k0.le,
        ← ENNReal.ofReal_pow k0.le, exp_nat_mul, exp_log k0]
  · rw [mul_pow, ← exp_nat_mul, sub_eq_add_neg, exp_add, exp_nat_mul, exp_log k0]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have : l * (κ * s ^ 2 * (2 * j)) = j * (κ - 1) := by rw [hl]; field_simp
    linarith [mul_le_mul_of_nonneg_left hT l0]

theorem halves_figure : (4.3 * exp (1 - 4.3) : ℝ) ^ 64 ≤ 1 / 2 ^ 170 := by
  have a : (27.11 : ℝ) ≤ exp 3.3 := le_trans (by norm_num [sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 16)
  rw [show (1 - 4.3 : ℝ) = -3.3 by norm_num, exp_neg]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) a) (by norm_num)) _).trans (by norm_num)

set_option exponentiation.threshold 800 in
theorem error_figure : (1.666 * exp (1 - 1.666) : ℝ) ^ 768 ≤ 1 / 2 ^ 172 := by
  have a : (1.9464 : ℝ) ≤ exp 0.666 := le_trans (by norm_num [sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 10)
  rw [show (1 - 1.666 : ℝ) = -0.666 by norm_num, exp_neg]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) a) (by norm_num)) _).trans (by norm_num)

/-- A place of the error is at most the second part of the nonce plus a value of size at most 4,093. -/
theorem error_near (A : Mat) (y : Pair) (t) : ∃ d : ℤ, |d| ≤ 4093 ∧ error A y t ^ 2 ≤ (y.2 t + d) ^ 2 := by
  set w := image A y t with hw
  have lt : w.val < 8380417 := ZMod.val_lt w
  have e : (A.app (modq y.1)) t = w.val - y.2 t := by
    rw [ZMod.natCast_zmod_val, hw, image, Pi.add_apply, modq, add_sub_cancel_right]
  let d : ℤ := if w.val = 8380416 then 4093 else 8184 * (w.val / 8184 : ℕ) + 4092 - w.val
  refine ⟨d, by simp only [d]; split_ifs <;> rw [abs_le] <;> omega, ?_⟩
  have c : (summed 1 (JointTest.cells (image A y)) - A.app (modq y.1)) t = ((y.2 t + d : ℤ) : Fq) := by
    rw [Pi.sub_apply, e, summed, JointTest.cells, ← hw, ZMod.val_natCast]
    simp only [d]
    split_ifs with h
    · rw [h]; push_cast; linear_combination (-1 : Fq) * q_zero
    · rw [Nat.mod_eq_of_lt (by omega)]; generalize w.val / 8184 = n; push_cast; ring
  have b := size_le_of_int c le_rfl
  rw [sq_le_sq, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_le, error, centred]
  exact b

/-- The triangle inequality, in integers. -/
theorem error_long (A : Mat) (y : Pair) {r : ℤ} (hr : 0 < r) (h : (r + 160413) ^ 2 < ∑ t, error A y t ^ 2) : r ^ 2 ≤ ∑ t, y.2 t ^ 2 := by
  have one (t) : r * 160413 * error A y t ^ 2 ≤ (r + 160413) * (160413 * y.2 t ^ 2 + r * 4093 ^ 2) := by
    obtain ⟨d, hd, e⟩ := error_near A y t
    have : d ^ 2 ≤ 4093 ^ 2 := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ (r + 160413) * r by positivity)
    have := mul_le_mul_of_nonneg_left e (show 0 ≤ r * 160413 by positivity)
    nlinarith [sq_nonneg (160413 * y.2 t - r * d)]
  have s := sum_le_sum fun t (_ : t ∈ univ) => one t
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  push_cast at s
  generalize ∑ t, error A y t ^ 2 = E at *
  generalize ∑ t, y.2 t ^ 2 = Y at *
  by_contra! c
  have a := mul_lt_mul_of_pos_left h (show 0 < r * 160413 by positivity)
  have b := mul_le_mul_of_nonneg_left c.le (show 0 ≤ (r + 160413) * 160413 by positivity)
  nlinarith [mul_pos hr (show 0 < r + 160413 by positivity)]

theorem few_outside : 1000 * q ^ 1536 ≤ 1001 * (q - 1) ^ 1536 := by decide +kernel

theorem inv_le_of {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 1000 * b ^ n ≤ 1001 * a ^ n) :
    ((a : ℝ≥0∞) ^ n)⁻¹ ≤ .ofReal 1.001 * .ofReal ((b : ℝ) ^ n)⁻¹ := by
  have h' := (Nat.cast_le (α := ℝ)).2 h
  have p : (0 : ℝ) < (a : ℝ) ^ n := by positivity
  have p' : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_inv_of_pos p,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ p p']
  push_cast at h'; linarith

theorem inside_unif : RatioLe (.ofReal 1.001) inside (unif (Vec 6 Fq)) := fun w => by
  rw [inside_apply, Smoothing.unif_vec]
  split_ifs
  exacts [inv_le_of (by norm_num [q]) (by norm_num [q]) few_outside, zero_le]

theorem given_le {α β : Type} {p : PMF α} {p' : PMF β} {f : α → β} {E : β → Prop} {k : ℝ≥0∞} (r : RatioLe k p' (p.map f))
    (all : ∀ x ∈ p'.support, E x) : RatioLe k (given p (E <| f ·)) p := by
  have e := (le_mean p' fun x hx => (ind_pos (all x hx)).ge).trans (r.mean_le fun x => ind (E x))
  rw [mean_map, mean_ind] at e
  refine (ratioLe_given _ _).mono (ENNReal.inv_le_iff_le_mul (fun t z => ?_) (fun t => absurd t (event_ne_top _ _)) |>.2 ?_)
  · simp [z] at e
  · rwa [mul_comm]

/-- Under even cosets, the condition on the image costs a factor of at most 1.002. -/
theorem inside_le {A : Mat} (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) {σ : ℝ × ℝ} (h1 : √32 * 1183 ≤ σ.1) (h2 : 1183 ≤ σ.2) :
    RatioLe (.ofReal 1.002) (given (around σ 0) (Inside <| image A ·)) (around σ 0) := by
  have s := (Smoothing.even_smooths _ _ _ A (by positivity) (by norm_num) (by norm_num) hA (fun _ => σ.1, fun _ => σ.2) 0
    (fun _ => h1) fun _ => h2).2
  dsimp only at s
  unfold around
  refine (given_le (inside_unif.trans s) fun w hw => ?_).mono ?_
  · by_contra n; exact hw (by rw [inside_apply, if_neg n])
  · rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem limit_facts : ∀ x ∈ limits, x.1 ∈ Coin.rows ∧ 160413 < x.2.e ∧ 5592406 ≤ x.1.dev2 ^ 2 / x.1.active ∧
    43 * (x.1.dev1 ^ 2 / x.1.active + 256) * 128 ≤ 10 * x.2.y ^ 2 ∧
    1666 * (x.1.dev2 ^ 2 / x.1.active - 5592406 + 256) * 1536 ≤ 1000 * (x.2.e - 160413) ^ 2 := by decide +kernel

variable {Γ : Family} {C : Finset (Party Γ)} {h : Handed Γ} {some : 0 < Γ.row.active} {κ : Dealt Γ} {k : KeyOnly.Key} {n m : ℕ}

/-- The nonce of an honest signer has at most 1.003 times the masses of a plain Gaussian pair. -/
theorem draw_le (hr : Γ.row ∈ Coin.rows) (g : Scores.Good Γ C h κ k) (A) (i) (hi : i ∈ (test Γ C h some n m).crew A) (tw) :
    RatioLe (.ofReal 1.003) (((test Γ C h some n m).draw κ k A i tw).map (·.2))
      (gauss₂ √((variances Γ.row).1 + 256) √((variances Γ.row).2 + 256)) := by
  obtain ⟨a, b⟩ := Scores.Proof.variances_ge hr
  refine ((audit_le hr g A i hi tw).trans (inside_le g.2 (σ := (√((variances Γ.row).1 + 256), √((variances Γ.row).2 + 256)))
    (le_sqrt_of_sq_le ?_) (le_sqrt_of_sq_le (by linarith)))).mono ?_
  · rw [mul_pow, sq_sqrt (by norm_num)]; linarith
  · rw [← ENNReal.ofReal_mul (by norm_num [cutFactor, smoothFactor])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [cutFactor, smoothFactor])

theorem card_half : ∀ b : Fin 11, b.val < 10 → #{t : Fin (5 * 256) | t.val / 128 = b.val} = 2 * 64 := by decide +kernel

theorem short : Short := by
  intro Γ C h some L n m κ k hL g A i hi w
  obtain ⟨hr, e0, v0, f1, f2⟩ := limit_facts _ hL
  dsimp only at hr e0 v0 f1 f2
  obtain ⟨a, b⟩ := Scores.Proof.variances_ge hr
  set s₁ := √((variances Γ.row).1 + 256) with h1
  set s₂ := √((variances Γ.row).2 + 256) with h2
  have p1 : 0 < s₁ := sqrt_pos.2 (by linarith)
  have p2 : 0 < s₂ := sqrt_pos.2 (by linarith)
  have q1 : 4.3 * s₁ ^ 2 * (2 * (64 : ℕ)) ≤ (L.y : ℝ) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 f1
    rw [h1, sq_sqrt (by linarith), variances]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow L.y, Nat.cast_ofNat] at this ⊢
    linarith
  have q2 : 1.666 * s₂ ^ 2 * (2 * (768 : ℕ)) ≤ ((L.e : ℝ) - 160413) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 f2
    rw [h2, sq_sqrt (by linarith), variances]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow (L.e - 160413), Nat.cast_ofNat, Nat.cast_sub v0, Nat.cast_sub e0.le] at this ⊢
    linarith
  have one (b : Fin 11) : mean (gauss₂ s₁ s₂) (fun y => ind ((L.at b : ℤ) ^ 2 < squares y.1 (error k.1.2 y) b)) ≤
      .ofReal (if b.val < 10 then 1 / 2 ^ 170 else 1 / 2 ^ 172) := by
    rw [mean_gauss₂]
    simp only [Limits.at, squares]
    split_ifs with hb
    · simp only [mean_const]
      refine (mean_ind_mono _ fun y _ l => ?_).trans ((part_tail _ (card_half b hb) p1 (by norm_num) q1).trans
        (ENNReal.ofReal_le_ofReal halves_figure))
      exact_mod_cast l.le
    · refine mean_le _ fun y _ => (mean_ind_mono _ fun z _ l => ?_).trans
        ((part_tail (j := 768) univ (by simp) p2 (by norm_num) q2).trans (ENNReal.ofReal_le_ofReal error_figure))
      exact_mod_cast error_long k.1.2 (y, z) (r := L.e - 160413) (by omega) (by rwa [sub_add_cancel])
  have e := (draw_le hr g A i hi w).mean_le fun y => ind (∃ b ∈ univ, (L.at b : ℤ) ^ 2 < squares y.1 (error k.1.2 y) b)
  rw [mean_map, mean_ind] at e
  simp only [mem_univ, true_and] at e
  refine e.trans ?_
  have u := (mean_ind_exists_le univ (gauss₂ s₁ s₂) _).trans (sum_le_sum fun b _ => one b)
  simp only [mem_univ, true_and] at u
  refine (mul_le_mul_right u _).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by split_ifs <;> positivity, ← ENNReal.ofReal_mul (by norm_num),
    show (11 / 2 ^ 170 : ℝ≥0∞) = .ofReal (11 / 2 ^ 170) by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Fin.sum_univ_succ]
  norm_num

end Pingo.Robust.Proof.Design
