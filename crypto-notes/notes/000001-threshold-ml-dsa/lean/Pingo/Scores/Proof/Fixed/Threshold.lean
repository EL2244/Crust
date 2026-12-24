import Pingo.Scores.Proof.Fixed.Plan
import Pingo.Scores.Proof.Ends

/-! # The threshold that keeps a radius, against the chi density -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset Real Glaze Pingo.Scores.Proof
open Pingo.Squares (horner lowEnd highEnd)

theorem floor_mem (a : ℤ) (k : ℕ) : ((a / 2 ^ k : ℤ) : ℝ) ≤ a / 2 ^ k ∧ (a : ℝ) / 2 ^ k - 1 ≤ (a / 2 ^ k : ℤ) := by
  have p : (0 : ℤ) < 2 ^ k := by positivity
  have a1 : ((a / 2 ^ k * 2 ^ k : ℤ) : ℝ) ≤ a := Int.cast_le.2 (Int.ediv_mul_le a p.ne')
  have a2 : (a : ℝ) ≤ ((a / 2 ^ k + 1) * 2 ^ k : ℤ) := Int.cast_le.2 (Int.lt_ediv_add_one_mul_self a p).le
  push_cast at a1 a2
  exact ⟨(le_div_iff₀ (by positivity)).2 a1, sub_le_iff_le_add.2 ((div_le_iff₀ (by positivity)).2 a2)⟩

theorem horner_mem_threshold {x : ℤ} {F : ℕ} (x0 : 0 ≤ x) (x1 : x ≤ 2 ^ F) : ∀ (n : ℕ) (c : Fin n → ℤ), (∀ k, 0 ≤ c k) →
    0 ≤ horner (List.ofFn c) x F ∧ (horner (List.ofFn c) x F : ℝ) ≤ ∑ k, c k * (x / 2 ^ F : ℝ) ^ k.val ∧
      ∑ k, c k * (x / 2 ^ F : ℝ) ^ k.val - n ≤ horner (List.ofFn c) x F
  | 0, c, _ => by simp [horner]
  | n + 1, c, h => by
    obtain ⟨a, b, d⟩ := horner_mem_threshold x0 x1 n (fun k => c k.succ) fun k => h _
    have e : horner (List.ofFn c) x F = c 0 + horner (List.ofFn fun k : Fin n => c k.succ) x F * x / 2 ^ F := by
      rw [List.ofFn_succ]; rfl
    have z0 : (0 : ℝ) ≤ x / 2 ^ F := div_nonneg (Int.cast_nonneg x0) (by positivity)
    have z1 : (x / 2 ^ F : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast x1)
    have s : ∑ k, c k * (x / 2 ^ F : ℝ) ^ k.val = c 0 + (∑ k : Fin n, c k.succ * (x / 2 ^ F : ℝ) ^ k.val) * (x / 2 ^ F) := by
      rw [Fin.sum_univ_succ, sum_mul]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]
    obtain ⟨f1, f2⟩ := floor_mem (horner (List.ofFn fun k : Fin n => c k.succ) x F * x) F
    rw [Int.cast_mul, mul_div_assoc] at f1 f2
    rw [e, s]
    refine ⟨add_nonneg (h 0) (Int.ediv_nonneg (mul_nonneg a x0) (by positivity)), ?_, ?_⟩ <;> push_cast
    · linarith [mul_le_mul_of_nonneg_right b z0]
    · nlinarith [mul_le_mul_of_nonneg_right d z0, mul_le_mul_of_nonneg_left z1 (n.cast_nonneg (α := ℝ))]

theorem exp_sub_le {y z δ : ℝ} (h : exp y ≤ 3) (d : 0 ≤ δ) (k : y - δ ≤ z) : exp y - 3 * δ ≤ exp z := by
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (-δ)) (exp_pos y).le
  rw [← exp_add] at this
  nlinarith [exp_le_exp.2 (show y + -δ ≤ z from k)]

/-- The series for the exponential. -/
theorem series_mem {x : ℤ} {y : ℝ} (y0 : 0.06 ≤ y) (y1 : y ≤ 0.5625) (lo : 2 ^ 120 * y - 1 ≤ x) (hi : x ≤ 2 ^ 120 * y) :
    let e := horner (List.ofFn fun k : Fin 29 => 2 ^ 120 / k.val.factorial) x 120
    0 ≤ e ∧ (e : ℝ) ≤ 2 ^ 120 * exp y ∧ 2 ^ 120 * exp y - 70 ≤ e := by
  intro e
  have x0 : (0 : ℝ) ≤ x := by nlinarith [show (100 : ℝ) ≤ 2 ^ 120 by norm_num]
  set z : ℝ := x / 2 ^ 120 with hz
  have z0 : 0 ≤ z := by positivity
  have zy : z ≤ y := by rw [hz, div_le_iff₀ (by positivity)]; linarith
  have yz : y - 2⁻¹ ^ 120 ≤ z := by
    rw [hz, le_div_iff₀ (by positivity), sub_mul, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]; linarith
  obtain ⟨a, b, c⟩ := horner_mem_threshold (F := 120) (Int.cast_nonneg_iff.1 x0) (by
    have : (x : ℝ) ≤ 2 ^ 120 := by nlinarith [show (0 : ℝ) < 2 ^ 120 by positivity]
    exact_mod_cast this) 29 (fun k => 2 ^ 120 / k.val.factorial) fun k => by positivity
  have coef : ∀ k : ℕ, (((2 : ℤ) ^ 120 / k.factorial : ℤ) : ℝ) ≤ 2 ^ 120 / k.factorial ∧
      (2 : ℝ) ^ 120 / k.factorial - 1 ≤ ((2 : ℤ) ^ 120 / k.factorial : ℤ) := fun k => by
    have p : (0 : ℤ) < k.factorial := by exact_mod_cast k.factorial_pos
    have q : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have a1 := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (2 ^ 120) p.ne')
    have a2 := (Int.cast_le (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (2 ^ 120) p).le
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at a1
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Int.cast_add, Int.cast_one] at a2
    exact ⟨(le_div_iff₀ q).2 a1, sub_le_iff_le_add.2 ((div_le_iff₀ q).2 a2)⟩
  have up := sum_le_exp_of_nonneg z0 29
  have dn := exp_bound' z0 (by linarith) (n := 29) (by norm_num)
  rw [← Fin.sum_univ_eq_sum_range fun k => z ^ k / k.factorial] at up dn
  have e1 : ∑ k : Fin 29, (2 : ℝ) ^ 120 / k.val.factorial * z ^ k.val = 2 ^ 120 * ∑ k : Fin 29, z ^ k.val / k.val.factorial := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  refine ⟨a, b.trans ((sum_le_sum fun (k : Fin 29) _ => mul_le_mul_of_nonneg_right (coef k).1 (pow_nonneg z0 k.val)).trans ?_), le_trans ?_ c⟩
  · rw [e1]; exact mul_le_mul_of_nonneg_left (up.trans (exp_le_exp.2 zy)) (by positivity)
  · have s : ∑ k : Fin 29, ((2 : ℝ) ^ 120 / k.val.factorial * z ^ k.val - 1) ≤ _ := sum_le_sum fun k _ =>
      le_trans (by rw [sub_mul, one_mul]; linarith [pow_le_one₀ (n := k.val) z0 (show z ≤ 1 by linarith)])
        (mul_le_mul_of_nonneg_right (coef k).2 (pow_nonneg z0 k.val))
    rw [sum_sub_distrib, e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    have r : z ^ 29 * ((29 : ℕ) + 1) / ((29 : ℕ).factorial * (29 : ℕ)) ≤ 2⁻¹ ^ 120 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ z0 (zy.trans y1) 29) (by positivity))
        (by positivity)).trans (by norm_num [Nat.factorial])
    have ey : exp y ≤ 3 := (exp_le_exp.2 (by linarith)).trans (exp_one_lt_d9.le.trans (by norm_num))
    have g := exp_sub_le ey (by positivity) yz
    have one : (2 : ℝ) ^ 120 * 2⁻¹ ^ 120 = 1 := by norm_num
    have := mul_le_mul_of_nonneg_left (show exp y - 4 * 2⁻¹ ^ 120 ≤ ∑ k : Fin 29, z ^ k.val / k.val.factorial by linarith)
      (show (0 : ℝ) ≤ 2 ^ 120 by positivity)
    refine le_trans ?_ (sub_le_sub_right s _)
    rw [mul_sub, mul_left_comm, one] at this
    rw [Nat.cast_ofNat]; linarith

theorem square_step {S t M u : ℝ} (S0 : 0 < S) (t0 : 0 ≤ t) (t1 : t ≤ 1) (M0 : 0 ≤ M) (u0 : 0 ≤ u) (hi : u ≤ S * t)
    (lo : S * t - M ≤ u) : u ^ 2 / S ≤ S * t ^ 2 ∧ S * t ^ 2 - 2 * M ≤ u ^ 2 / S := by
  refine ⟨(div_le_iff₀ S0).2 (by nlinarith), (le_div_iff₀ S0).2 ?_⟩
  have a : S * t * (S * t - u) ≤ S * M := mul_le_mul (mul_le_of_le_one_right S0.le t1) (by linarith) (by linarith) S0.le
  nlinarith [sq_nonneg (S * t - u)]

theorem squarings {b L : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (L0 : 0 ≤ L) {h : ℤ} (h0 : 0 ≤ h) (hi : h ≤ 2 ^ 120 * b)
    (lo : 2 ^ 120 * b - L ≤ h) : ∀ n : ℕ, 0 ≤ (fun h : ℤ => h ^ 2 / 2 ^ 120)^[n] h ∧
      (((fun h : ℤ => h ^ 2 / 2 ^ 120)^[n] h : ℤ) : ℝ) ≤ 2 ^ 120 * b ^ 2 ^ n ∧
      2 ^ 120 * b ^ 2 ^ n - (2 ^ n * (L + 1) - 1) ≤ ((fun h : ℤ => h ^ 2 / 2 ^ 120)^[n] h : ℤ)
  | 0 => by simp only [Function.iterate_zero, id, pow_zero, pow_one, one_mul]; exact ⟨h0, hi, by linarith⟩
  | n + 1 => by
    obtain ⟨a, c, d⟩ := squarings b0 b1 L0 h0 hi lo n
    rw [Function.iterate_succ_apply']
    generalize (fun h : ℤ => h ^ 2 / 2 ^ 120)^[n] h = u at *
    obtain ⟨f1, f2⟩ := floor_mem (u ^ 2) 120
    rw [Int.cast_pow] at f1 f2
    obtain ⟨s1, s2⟩ := square_step (by positivity) (pow_nonneg b0 _) (pow_le_one₀ b0 b1)
      (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by linarith))) (Int.cast_nonneg a) c d
    rw [pow_succ 2 n, pow_mul, pow_succ (2 : ℝ) n]
    exact ⟨Int.ediv_nonneg (sq_nonneg _) (by positivity), f1.trans s1, by linarith⟩

/-! ## The shells -/

/-- The lower end of a shell, with the floor. -/
def floorOf (l : ℕ) : ℝ := max 8 (edge 257 l)
/-- `m_l`. -/
def massOf (l : ℕ) : ℝ := (1 - cut) * (chance l - chance (l + 1))
/-- `w_l`. -/
def widthOf (l : ℕ) : ℝ := (highEnd (reach 257) l - lowEnd (reach 257) l) / 2 ^ 112
/-- The chance to keep the radius `x` in the exact form. -/
def alpha (l : ℕ) (x : ℝ) : ℝ := chiDensity 257 x * (widthOf l / (32 * massOf l * chiTotal 257))

theorem gamma_half : ∀ j : ℕ, Gamma (j + 1 / 2) = odds j * √π / 2 ^ j
  | 0 => by simp [odds, ← Gamma_one_half_eq]
  | j + 1 => by
    rw [Nat.cast_succ, add_right_comm, Gamma_add_one (by positivity), gamma_half j, odds]; push_cast; ring

theorem total_eq : 2 ^ (127.5 : ℝ) * Gamma 128.5 = chiTotal 257 := by
  have a : (2 : ℝ) ^ (127.5 : ℝ) * √2 = 2 ^ 128 := by
    rw [sqrt_eq_rpow, ← rpow_add two_pos, ← rpow_natCast]; norm_num
  rw [show (128.5 : ℝ) = (128 : ℕ) + 1 / 2 by norm_num, gamma_half, chiTotal_eq, sqrt_div pi_pos.le, ← a]
  field_simp

theorem density_le {x p : ℝ} (x0 : 0 ≤ x) (p0 : 16 ≤ p) (h : p = 16 ∨ p ≤ x) : chiDensity 257 x ≤ chiDensity 257 p := by
  have q : 0 < p := by linarith
  have a : (x / p) ^ 256 ≤ exp (x / p - 1) ^ 256 := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (x / p - 1)]) _
  rw [← exp_nat_mul] at a
  rw [chiDensity, chiDensity, show x ^ (257 - 1) = p ^ (257 - 1) * (x / p) ^ 256 by rw [← mul_pow, mul_div_cancel₀ _ q.ne'], mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_) (by positivity)
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  rcases h with rfl | h
  · push_cast; nlinarith [sq_nonneg (x - 16)]
  · have : 256 * ((x - p) / p) ≤ 16 * (x - p) := by
      rw [← mul_div_assoc, div_le_iff₀ q]; nlinarith
    rw [show x / p - 1 = (x - p) / p by field_simp]
    push_cast; nlinarith

/-- A rational number under the lower end. -/
def under (l : ℕ) : ℚ := if l = 0 then 8 else (ends (l - 1) - 1) / 2 ^ 12

theorem shells_checked : ∀ l < 16, let p := max 16 (under l)
    under l + 2⁻¹ ^ 12 + 0.22 ≤ (ends l - 1) / 2 ^ 12 ∧ p ^ 256 * (ends l / 2 ^ 12 - under l) ≤
      32 * ((1 - 2⁻¹ ^ 86) * ((start l - start (l + 1)) / 2 ^ 32)) * (odds 128 * 1.253314) * expLo (p ^ 2 / 2) := by
  decide +kernel

theorem reach_mem {l : ℕ} (h : l < 16) : ((ends l : ℝ) - 1) / 2 ^ 12 < reach 257 l ∧ reach 257 l ≤ ends l / 2 ^ 12 := by
  have := Int.ceil_eq_iff.1 (ends' l h)
  push_cast at this
  exact ⟨(div_lt_iff₀ (by positivity)).2 (by linarith [this.1]), (le_div_iff₀ (by positivity)).2 (by linarith [this.2])⟩

theorem floor_facts {l : ℕ} (h : l < 16) : lowEnd (reach 257) l = ⌈2 ^ 112 * floorOf l⌉ ∧ (under l : ℝ) ≤ floorOf l ∧
    floorOf l ≤ under l + 2⁻¹ ^ 12 := by
  rcases l with _ | l
  · have e : floorOf 0 = 8 := by rw [floorOf, edge_zero (by norm_num), max_eq_left (by norm_num)]
    rw [e, lowEnd, if_pos rfl, under, if_pos rfl]
    exact ⟨by rw [show (2 : ℝ) ^ 112 * 8 = ((8 * 2 ^ 112 : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast], by norm_num, by norm_num⟩
  · have e : floorOf (l + 1) = reach 257 l := max_eq_right (eight_lt.le.trans (edge_mono (by norm_num) (Nat.le_add_left 1 l)))
    obtain ⟨a, b⟩ := reach_mem (show l < 16 by omega)
    rw [e, lowEnd, if_neg l.succ_ne_zero, under, if_neg l.succ_ne_zero, Nat.add_sub_cancel]
    push_cast
    exact ⟨rfl, a.le, by linarith⟩

theorem massOf_pos {l : ℕ} (h : l < 16) : 0 < massOf l := mul_pos (sub_pos.2 cut_mem.2) (sub_pos.2 (chance_lt h))

theorem shell_facts {l : ℕ} (h : l < 16) : floorOf l + 0.22 ≤ reach 257 l ∧
    ∀ x, floorOf l ≤ x → chiDensity 257 x * (reach 257 l - floorOf l) ≤ 32 * massOf l * chiTotal 257 := by
  obtain ⟨a, b⟩ := shells_checked l h
  obtain ⟨-, u1, u2⟩ := floor_facts h
  obtain ⟨r1, r2⟩ := reach_mem h
  have a' := (Rat.cast_le (K := ℝ)).2 a; have b' := (Rat.cast_le (K := ℝ)).2 b
  have e := expLo_le (x := max 16 (under l) ^ 2 / 2) (by positivity)
  have m : massOf l = (1 - 2⁻¹ ^ 86) * (((start l : ℝ) - start (l + 1)) / 2 ^ 32) := by
    rw [massOf, cut, chance, chance, ranks, Nat.cast_pow, Nat.cast_ofNat, sub_div]
  have m0 := massOf_pos h
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  push_cast at a' b' e
  rw [← m] at b'
  refine ⟨by linarith, fun x hx => ?_⟩
  have x8 : 8 ≤ x := (le_max_left _ _).trans hx
  set p : ℝ := max 16 (under l : ℝ)
  have d := density_le (x := x) (p := p) (by linarith) (le_max_left _ _) ((le_total (under l : ℝ) 16).imp max_eq_left
    fun c => (max_eq_right c).trans_le (u1.trans hx))
  have k : p ^ 256 * (ends l / 2 ^ 12 - under l) ≤ 32 * massOf l * chiTotal 257 * exp (p ^ 2 / 2) := b'.trans (by
    rw [chiTotal_eq]
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left root_mem.1 o.le) (by positivity)) (exp_pos _).le))
  have := mul_le_mul_of_nonneg_right k (exp_pos (-p ^ 2 / 2)).le
  rw [mul_assoc (32 * massOf l * chiTotal 257), ← exp_add, show p ^ 2 / 2 + -p ^ 2 / 2 = 0 by ring, exp_zero, mul_one, mul_right_comm] at this
  exact (mul_le_mul d (by linarith) (by linarith) (mul_nonneg (pow_nonneg (by positivity) _) (exp_pos _).le)).trans this

theorem ends_mem {l : ℕ} (h : l < 16) : floorOf l ≤ lowEnd (reach 257) l / 2 ^ 112 ∧
    (lowEnd (reach 257) l / 2 ^ 112 : ℝ) ≤ floorOf l + 2⁻¹ ^ 112 ∧ reach 257 l - 2⁻¹ ^ 112 ≤ highEnd (reach 257) l / 2 ^ 112 ∧
    (highEnd (reach 257) l / 2 ^ 112 : ℝ) ≤ reach 257 l := by
  have p : (0 : ℝ) < 2 ^ 112 := by positivity
  have one : (2⁻¹ : ℝ) ^ 112 * 2 ^ 112 = 1 := by norm_num
  rw [(floor_facts h).1, highEnd, le_div_iff₀ p, div_le_iff₀ p, le_div_iff₀ p, div_le_iff₀ p, add_mul, sub_mul, one]
  exact ⟨by linarith [Int.le_ceil (2 ^ 112 * floorOf l)], by linarith [Int.ceil_lt_add_one (2 ^ 112 * floorOf l)],
    by linarith [Int.sub_one_lt_floor (2 ^ 112 * reach 257 l)], by linarith [Int.floor_le (2 ^ 112 * reach 257 l)]⟩

theorem width_mem {l : ℕ} (h : l < 16) : 0.2 ≤ widthOf l ∧ widthOf l ≤ reach 257 l - floorOf l := by
  obtain ⟨a, b, c, d⟩ := ends_mem h
  have := (shell_facts h).1
  rw [widthOf, sub_div]
  exact ⟨by linarith [show (2⁻¹ : ℝ) ^ 112 ≤ 0.01 by norm_num], by linarith⟩

theorem alpha_mem {l : ℕ} (h : l < 16) {x : ℝ} (hx : floorOf l ≤ x) : 0 ≤ alpha l x ∧ alpha l x ≤ 1 := by
  have c := mul_pos (mul_pos (show (0 : ℝ) < 32 by norm_num) (massOf_pos h)) (chiTotal_pos (n := 257) (by norm_num))
  have w := width_mem h
  have d : 0 ≤ chiDensity 257 x := mul_nonneg (pow_nonneg (by linarith [(le_max_left _ _).trans hx]) _) (exp_pos _).le
  refine ⟨mul_nonneg d (div_nonneg (by linarith [w.1]) c.le), ?_⟩
  rw [alpha, ← mul_div_assoc, div_le_one c]
  exact (mul_le_mul_of_nonneg_left w.2 d).trans ((shell_facts h).2 x hx)

theorem product_mem {U A E a f e : ℝ} (p : 0 < U) (A0 : 0 ≤ A) (A1 : A ≤ 1) (E1 : 1 ≤ E) (E2 : E ≤ 2) (e0 : 0 ≤ e) (e1 : e ≤ U * E)
    (e2 : U * E - 70 ≤ e) (f0 : 0 ≤ f) (f1 : f ≤ e ^ 2 / U) (f2 : e ^ 2 / U - 1 ≤ f) (a3 : a ≤ U * A) (a4 : U * A - 3 ≤ a) :
    a * f / U ≤ U * (A * E ^ 2) ∧ U * (A * E ^ 2) - 300 ≤ a * f / U - 1 := by
  have f3 : f ≤ U * E ^ 2 := f1.trans ((div_le_iff₀ p).2 (by
    rw [show U * E ^ 2 * U = (U * E) ^ 2 by ring]; exact pow_le_pow_left₀ e0 e1 2))
  have f4 : U * E ^ 2 - 281 ≤ f := by
    refine le_trans ?_ f2
    rw [le_sub_iff_add_le, le_div_iff₀ p]
    have : U * E * (U * E - e) ≤ U * 2 * 70 := mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    nlinarith [sq_nonneg (U * E - e)]
  refine ⟨(div_le_iff₀ p).2 ((mul_le_mul a3 f3 f0 (by positivity)).trans_eq (by ring)), ?_⟩
  rw [le_sub_iff_add_le, le_div_iff₀ p]
  have u : U * A * (U * E ^ 2 - f) ≤ U * 1 * 281 := mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
  have v : (U * A - a) * f ≤ 3 * (U * 2 ^ 2) := mul_le_mul (by linarith) (f3.trans (by gcongr)) f0 (by norm_num)
  nlinarith

theorem first_mem {S r e : ℤ} {A B E ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 25) (er : (r : ℝ) = 2 ^ 112 * ρ) (s0 : 0 ≤ S) (s1 : S ≤ B)
    (s2 : B - 1 ≤ S) (id : B * (ρ / 16) = 2 ^ 120 * A) (A0 : 0 ≤ A) (A1 : A ≤ 1) (E1 : 1 ≤ E) (E2 : E ≤ 2) (e0 : 0 ≤ e)
    (e1 : e ≤ 2 ^ 120 * E) (e2 : 2 ^ 120 * E - 70 ≤ e) : 0 ≤ S * r / 2 ^ 116 * (e ^ 2 / 2 ^ 120) / 2 ^ 120 ∧
      ((S * r / 2 ^ 116 * (e ^ 2 / 2 ^ 120) / 2 ^ 120 : ℤ) : ℝ) ≤ 2 ^ 120 * (A * E ^ 2) ∧
      2 ^ 120 * (A * E ^ 2) - 300 ≤ (S * r / 2 ^ 116 * (e ^ 2 / 2 ^ 120) / 2 ^ 120 : ℤ) := by
  have r0 : 0 ≤ r := Int.cast_nonneg_iff.1 (show (0 : ℝ) ≤ r by rw [er]; exact mul_nonneg (pow_nonneg zero_le_two _) ρ0)
  obtain ⟨a1, a2⟩ := floor_mem (S * r) 116
  obtain ⟨f1, f2⟩ := floor_mem (e ^ 2) 120
  have a0 : 0 ≤ S * r / 2 ^ 116 := Int.ediv_nonneg (mul_nonneg s0 r0) (by positivity)
  have f0 : 0 ≤ e ^ 2 / 2 ^ 120 := Int.ediv_nonneg (sq_nonneg _) (by positivity)
  obtain ⟨g1, g2⟩ := floor_mem (S * r / 2 ^ 116 * (e ^ 2 / 2 ^ 120)) 120
  rw [Int.cast_mul, er, show (S : ℝ) * (2 ^ 112 * ρ) / 2 ^ 116 = S * (ρ / 16) by ring] at a1 a2
  rw [Int.cast_pow] at f1 f2
  rw [Int.cast_mul] at g1 g2
  have q : 0 ≤ ρ / 16 := div_nonneg ρ0 (by norm_num)
  have a4 := mul_le_mul_of_nonneg_right s2 q
  rw [sub_mul, id] at a4
  have a5 : 2 ^ 120 * A - 3 ≤ ((S * r / 2 ^ 116 : ℤ) : ℝ) := by linarith only [a2, a4, ρ1]
  obtain ⟨k1, k2⟩ := product_mem (by positivity) A0 A1 E1 E2 (Int.cast_nonneg e0) e1 e2 (Int.cast_nonneg f0) f1 f2
    (a1.trans ((mul_le_mul_of_nonneg_right s1 q).trans_eq id)) a5
  exact ⟨Int.ediv_nonneg (mul_nonneg a0 f0) (by positivity), g1.trans k1, k2.trans g2⟩

theorem threshold_mem {l : ℕ} (h : l < 16) {r : ℤ} (lo : floorOf l ≤ r / 2 ^ 112) (hi : (r / 2 ^ 112 : ℝ) ≤ 24.018) :
    0 ≤ threshold l r ∧ (threshold l r : ℝ) ≤ 2 ^ 120 * alpha l (r / 2 ^ 112) ∧ 2 ^ 120 * alpha l (r / 2 ^ 112) - 2 ^ 17 ≤ threshold l r := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r / 2 ^ 112 := ⟨_, rfl⟩
  rw [← hρ] at lo hi ⊢
  have ρ8 : 8 ≤ ρ := (le_max_left _ _).trans lo
  have er : (r : ℝ) = 2 ^ 112 * ρ := by rw [hρ]; field_simp
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 5 / 8 - ρ ^ 2 / 1024 := ⟨_, rfl⟩
  have y0 : 0.06 ≤ y := by rw [hy]; nlinarith only [ρ8, hi]
  have y1 : y ≤ 0.5625 := by rw [hy]; nlinarith only [ρ8]
  obtain ⟨x1, x2⟩ := floor_mem (-r ^ 2) 114
  have ex : ((-r ^ 2 : ℤ) : ℝ) / 2 ^ 114 = 2 ^ 120 * y - 5 * 2 ^ 117 := by push_cast; rw [er, hy]; ring
  rw [ex] at x1 x2
  obtain ⟨e0, e1, e2⟩ := series_mem (x := 5 * 2 ^ 117 + -r ^ 2 / 2 ^ 114) y0 y1
    (by rw [Int.cast_add, Int.cast_mul, Int.cast_pow]; simp only [Int.cast_ofNat]; linarith)
    (by rw [Int.cast_add, Int.cast_mul, Int.cast_pow]; simp only [Int.cast_ofNat]; linarith)
  have c := mul_pos (mul_pos (show (0 : ℝ) < 32 by norm_num) (massOf_pos h)) (chiTotal_pos (n := 257) (by norm_num))
  have k0 : 0 ≤ widthOf l / (32 * massOf l * chiTotal 257) := div_nonneg (by linarith only [(width_mem h).1]) c.le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (widthOf l / (32 * massOf l * chiTotal 257)) ^ (1 / 256 : ℝ) := ⟨_, rfl⟩
  have γ0 : 0 ≤ γ := hγ ▸ rpow_nonneg k0 _
  have es : scaleOf l = ⌊2 ^ 124 * exp (-5 / 4) * γ⌋ := by rw [scaleOf, total_eq, hγ]; rfl
  have β : (exp (-5 / 4) * γ * ρ * exp y ^ 2) ^ 2 ^ 8 = alpha l ρ := by
    have g : γ ^ 256 = widthOf l / (32 * massOf l * chiTotal 257) := by
      rw [hγ, one_div]; exact rpow_inv_natCast_pow k0 (by norm_num)
    rw [show exp (-5 / 4) * γ * ρ * exp y ^ 2 = γ * ρ * exp (-5 / 4 + 2 * y) by rw [exp_add, ← exp_nat_mul]; push_cast; ring,
      show 2 ^ 8 = 256 from rfl, mul_pow, mul_pow, g, ← exp_nat_mul, alpha, chiDensity, hy]
    rw [show ((256 : ℕ) : ℝ) * (-5 / 4 + 2 * (5 / 8 - ρ ^ 2 / 1024)) = -ρ ^ 2 / 2 by push_cast; ring]; ring
  have ρ0 : 0 ≤ ρ := by linarith only [ρ8]
  have A0 : 0 ≤ exp (-5 / 4) * γ * ρ := mul_nonneg (mul_nonneg (exp_pos _).le γ0) ρ0
  have E1 : 1 ≤ exp y := one_le_exp (by linarith only [y0])
  have E2 : exp y ≤ 2 := (exp_le_exp.2 (show y ≤ log 2 by linarith only [y1, log_two_gt_d9])).trans_eq (exp_log two_pos)
  have b0 := mul_nonneg A0 (sq_nonneg (exp y))
  have b1 := (pow_le_one_iff_of_nonneg b0 (by norm_num)).1 (β.trans_le (alpha_mem h lo).2)
  obtain ⟨g0, g1, g2⟩ := first_mem (S := scaleOf l) (B := 2 ^ 124 * exp (-5 / 4) * γ) ρ0 (by linarith only [hi]) er
    (by rw [es]; exact Int.floor_nonneg.2 (mul_nonneg (by positivity) γ0)) (by rw [es]; exact Int.floor_le _)
    (by rw [es]; exact (Int.sub_one_lt_floor _).le) (by ring) A0
    ((le_mul_of_one_le_right A0 (one_le_pow₀ E1)).trans b1) E1 E2 e0 e1 e2
  obtain ⟨t0, t1, t2⟩ := squarings (L := 300) b0 b1 (by norm_num) g0 g1 g2 8
  rw [β] at t1 t2
  exact ⟨t0, t1, le_trans (sub_le_sub_left (by norm_num) _) t2⟩

end Pingo.Scores.Fixed
