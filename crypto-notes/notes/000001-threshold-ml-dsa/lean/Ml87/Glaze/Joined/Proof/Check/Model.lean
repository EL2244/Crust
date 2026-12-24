import Ml87.Glaze.Joined.Proof.Check.Bounds
-- A copy of `Glaze.Joined.Proof.Check.Model` at the constants of ML-DSA-87.
/-! # A pass gives the widened key check -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row Glaze.Proof
open Finset hiding image
open Matrix JointTest.Proof
open Pingo.Scores.Twist (tdiv_err)
open Centred hiding In inside sigma_sq room K4 K3 target clipped kappa_eq check_eq kappa_le kappa_ge gamma_zero part_nonneg gamma_nonneg long_room mass_le spare cover_eq spare_le cover_le square_le pads
variable {L : Line} {x : Pair} {κ g : Fin 128 → ℤ}

/-- (K3) gives the fourth clause of the check of the proof. -/
theorem pads {L : Line} {k : Fin 256 → ℤ} {S : ℝ} (ha : SelfAdjoint (real k S)) (hS : 0 < S) (h : K3 L k) :
    60 * Glaze.avg (fun j => (value (real k S) j).re ^ 2) + 54.9 * sd (fun j => (value (real k S) j).re ^ 2) ≤ (L.follow.b / S) ^ 2 := by
  have mean : Glaze.avg (fun j => (value (real k S) j).re ^ 2) = (∑ t, k t ^ 2 : ℤ) / S ^ 2 := by
    simp only [← norm_sq_value ha]
    rw [avg_value_sq, sq_real]
  have four := sq_times (real k S) (real k S)
  rw [real_product, sq_real] at four
  simp only [norm_sq_value ha, ← sq] at four
  rw [sd_eq, mean, ← four]
  obtain ⟨a, b⟩ := h
  generalize ∑ t, k t ^ 2 = M at *
  generalize ∑ t, polyMul k k t ^ 2 = V at *
  have a : (0 : ℝ) ≤ L.follow.b ^ 2 - 60 * M := by exact_mod_cast a
  have b : (5490 : ℝ) ^ 2 * (V - M ^ 2) ≤ (100 * (L.follow.b ^ 2 - 60 * M)) ^ 2 := by exact_mod_cast b
  have c : √(V / (S ^ 2) ^ 2 - (M / S ^ 2) ^ 2) ≤ 100 * (L.follow.b ^ 2 - 60 * M) / 5490 / S ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, div_pow, div_pow, ← sub_div]
    exact div_le_div_of_nonneg_right (by rw [le_div_iff₀ (by norm_num)]; linarith) (by positivity)⟩
  refine (add_le_add_right (mul_le_mul_of_nonneg_left c (by norm_num)) _).trans (le_of_eq ?_)
  field_simp; ring

theorem floor_ge (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b - 1 ≤ (a / b : ℤ) := by
  have : (a : ℝ) < ((a / b : ℤ) + 1) * b := by exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_le_iff_le_add, div_le_iff₀ hb]; exact this.le
/-- One over the variance of a class. -/
def inverse (L : Line) (p : Fin 3) : ℝ := (L.reduced p).2 / (L.reduced p).1
/-- Gamma in real numbers. -/
def exact (L : Line) (x : Pair) : Elt := fun k => ∑ j, inverse L (sort j) * real (polyMul (polyOf x j) (conjugate (polyOf x j))) (L.D * L.D) k
theorem load_eq (h : In L) (j) : (L.checked x κ).load j = ∑ p, inverse L (sort p) * ‖value (real (polyOf x p) L.D) j‖ ^ 2 :=
  sum_congr rfl fun p _ => by rw [show (L.checked x κ).dev p = _ from Centred.dev_eq x κ p, sigma_sq h, div_eq_mul_inv, inv_div, mul_comm]; rfl
theorem value_exact (h : In L) (j) : value (exact L x) j = (L.checked x κ).load j := by
  unfold exact
  rw [load_eq h, value_sum]
  push_cast
  exact sum_congr rfl fun p _ => by rw [value_norm]; push_cast; rfl
theorem load_mean (h : In L) : Glaze.avg (L.checked x κ).load = exact L x 0 := by
  unfold exact
  rw [Glaze.avg]
  simp only [load_eq h]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, mul_div_assoc]
  congr 1
  refine (avg_value_sq _).trans ?_
  rw [sq_real, Centred.real, product_zero, sq (L.D : ℝ)]
theorem exact_adjoint (h : In L) : SelfAdjoint (exact L x) := adjoint_of_real (value_exact (κ := 0) h)
theorem load_sd (h : In L) : sd (L.checked x κ).load = √(2 * ∑ t : Fin 128 with t ≠ 0, co (exact L x) t ^ 2) := by
  have := avg_value_sq (exact L x)
  simp only [value_exact (κ := κ) h, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  rw [sd_eq, this, load_mean h, squares (exact_adjoint h), add_sub_cancel_left]
theorem gamma_near (h : In L) (t : Fin 128) : |(L.gamma x t : ℝ) - 2 ^ 64 * co (exact L x) t| ≤ 3 := by
  have d := h.scaled
  rw [show co (exact L x) t = exact L x (t.castLE (by norm_num)) from co_val _ (t.castLE _), exact, ← sum_fiberwise univ sort, mul_sum, gamma,
    Int.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans (by simp))
  obtain ⟨a, b, -⟩ := h.variances p
  refine le_of_eq_of_le (congrArg (|_ - ·|) ?_) (tdiv_err _ ((L.reduced p).1 * L.D ^ 2) (by positivity))
  push_cast
  rw [mul_sum, sum_mul, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.1 hj).2, inverse, Centred.real]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- (K4) gives the fifth clause. -/
theorem leaves (h : In L) (k4 : K4 L (L.gamma x)) : 60 * Glaze.avg (L.checked x κ).load +
    54.9 * sd (L.checked x κ).load ≤ 2 * L.follow.half / 2 ^ 64 - 1 / 2 ^ 54 - 0.016 ^ 2 := by
  rw [load_mean h, load_sd h, ← co_val (exact L x) 0, show ((0 : Fin 256) : ℕ) = (0 : Fin 128) from rfl]
  have near := gamma_near (x := x) h
  generalize co (exact L x) = γ at near ⊢
  generalize L.gamma x = g at near k4
  have k := k4.2
  have v := sqrt_lt (2 * ∑ t with t ≠ 0, g t ^ 2)
  have r0 := Int.sqrt_nonneg (2 * ∑ t with t ≠ 0, g t ^ 2)
  rw [room, show (2 ^ 72 / 10 ^ 6 : ℤ) = 4722366482869645 by decide] at k
  generalize (2 * ∑ t with t ≠ 0, g t ^ 2).sqrt = r at k v r0
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have a1 : √2 * √(∑ t with t ≠ 0, (g t : ℝ) ^ 2) ≤ r + 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast v.le⟩
  have a2 : √2 * √(∑ t : Fin 128 with t ≠ 0, (2 ^ 64 * γ t - g t) ^ 2) ≤ 48 := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := sum_le_card_nsmul {t : Fin 128 | t ≠ 0} (fun t => (2 ^ 64 * γ t - g t) ^ 2) (3 ^ 2) fun t ht => by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (near t) 2
    rw [card_rest, nsmul_eq_mul] at this
    push_cast at this; linarith
  have a3 := root_add {t : Fin 128 | t ≠ 0} (fun t => (g t : ℝ)) fun t => 2 ^ 64 * γ t - g t
  simp only [add_sub_cancel, mul_pow, ← mul_sum] at a3
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at a3
  have a5 := mul_le_mul_of_nonneg_left a3 (Real.sqrt_nonneg 2)
  rw [Real.sqrt_mul (by norm_num)]
  have a4 := (abs_le.1 (near 0)).1
  generalize g 0 = z at a4 k
  have k : 5490 * (r : ℝ) ≤ 100 * (2 * L.follow.half - 4722366482869645 - 2 ^ 12 - 60 * z) := by exact_mod_cast k
  have a6 : 2 ^ 64 * (√2 * √(∑ t : Fin 128 with t ≠ 0, γ t ^ 2)) ≤ r + 49 := by linarith
  linarith

theorem reserve_real (h : In L) : 1 / (1 - (L.checked x κ).reserve) ≤ L.cover / 2 ^ 64 + 1 / 2 ^ 60 := by
  obtain ⟨a, b⟩ := h.real 0
  obtain ⟨e, f⟩ := h.real 2
  obtain ⟨d, c⟩ := h.reserve
  have c : 8 * (32 * (941 : ℝ) ^ 2 * (L.reduced 0).2) ≤ (L.reduced 0).1 := by exact_mod_cast c
  have d : 8 * (1200 ^ 2 * ((L.reduced 2).2 : ℝ)) ≤ (L.reduced 2).1 := by exact_mod_cast d
  have w : (L.checked x κ).reserve = max (1200 ^ 2 * ((L.reduced 2).2 : ℝ) / (L.reduced 2).1) (32 * 941 ^ 2 * ((L.reduced 0).2 : ℝ) / (L.reduced 0).1) := by
    rw [← div_div_eq_mul_div (32 * _), ← div_div_eq_mul_div (1200 ^ 2), ← sigma_sq h, ← sigma_sq h]; rfl
  generalize (L.checked x κ).reserve = ω at w
  have w1 : ω ≤ 1 / 8 := w ▸ max_le (by rw [div_le_iff₀ f]; linarith) (by rw [div_le_iff₀ b]; linarith)
  have r : 2 ^ 64 * ω - 1 ≤ spare L := by
    have p := floor_ge (32 * 941 ^ 2 * (L.reduced 0).2 * 2 ^ 64) _ (h.variances 0).2.1
    have q := floor_ge (1200 ^ 2 * (L.reduced 2).2 * 2 ^ 64) _ (h.variances 2).2.1
    rw [spare, Int.cast_max, w, mul_max_of_nonneg _ _ (by positivity), ← max_sub_sub_right]
    refine max_le_max (le_trans (le_of_eq ?_) q) (le_trans (le_of_eq ?_) p) <;> push_cast <;> ring
  obtain ⟨r0, r1⟩ := spare_le h
  obtain ⟨c0, c1⟩ := cover_le h
  have k : (2 ^ 64 * 2 ^ 64 : ℝ) ≤ (L.cover + 1) * (2 ^ 64 - spare L) := by
    have := Int.lt_ediv_add_one_mul_self (2 ^ 64 * 2 ^ 64) (show 0 < 2 ^ 64 - spare L by omega)
    rw [← cover_eq h] at this
    exact_mod_cast this.le
  have c0 : (2 ^ 64 : ℝ) ≤ L.cover := by exact_mod_cast c0
  have c1 : (L.cover : ℝ) ≤ 5 * 2 ^ 62 := by exact_mod_cast c1
  have k2 := k.trans (mul_le_mul_of_nonneg_left (show (2 ^ 64 - spare L : ℝ) ≤ 2 ^ 64 * (1 - ω) + 1 by linarith) (by linarith))
  rw [div_le_iff₀ (by linarith)]
  norm_num at k2 c1 ⊢
  nlinarith

/-- The target lies near the scale times the root of the larger of the load and 2^-20. -/
theorem target_ge (h : In L) (w : mass g ≤ 2 ^ 58) (z) {Y₀ ι : ℝ} (L0 : 0 ≤ Y₀)
    (near : 2 ^ 48 * (2 ^ 64 * Y₀) - 2 ^ 63 ≤ atRoot g z) (hι : ι ≤ L.cover / 2 ^ 64 + 1 / 2 ^ 60) :
    wide L / 2 ^ 10 - 1 / 2 ≤ target L g z / 2 ^ 32 ∧ wide L * √(Y₀ * ι) - 1 / 2 ≤ target L g z / 2 ^ 32 := by
  obtain ⟨c0, c1⟩ := cover_le h
  have c0 : (2 ^ 64 : ℝ) ≤ L.cover := by exact_mod_cast c0
  have c1 : (L.cover : ℝ) ≤ 5 * 2 ^ 62 := by exact_mod_cast c1
  have top : (atRoot g z : ℝ) ≤ (2 ^ 48 + 19) * 2 ^ 58 := by
    exact_mod_cast (abs_le.1 ((atRoot_le g z).trans (mul_le_mul_of_nonneg_left w (by norm_num)))).2
  have y := floor_ge (atRoot g z) (2 ^ 48) (by norm_num)
  have q1 := square_le h w z
  have q2 : -2 ^ 63 ≤ 2 ^ 64 * ((atRoot g z / 2 ^ 48 * L.cover + 2 ^ 63) / 2 ^ 64) - atRoot g z / 2 ^ 48 * L.cover := by omega
  rw [target]
  generalize atRoot g z / 2 ^ 48 = Y at *
  generalize (Y * L.cover + 2 ^ 63) / 2 ^ 64 = T at *
  have q2 : -2 ^ 63 ≤ 2 ^ 64 * (T : ℝ) - Y * L.cover := by exact_mod_cast q2
  have y' : 2 ^ 64 * Y₀ - 2 ^ 16 ≤ Y := by push_cast at y; norm_num at y near ⊢; linarith
  have L1 : Y₀ ≤ 1 := by norm_num at near top; linarith
  have m1 := mul_le_mul_of_nonneg_right y' (show (0 : ℝ) ≤ L.cover by linarith)
  have m2 := mul_le_mul_of_nonneg_left hι L0
  have a : Y₀ * ι ≤ T / 2 ^ 64 + 1 / 2 ^ 46 := by norm_num at m1 m2 q2 c1 ⊢; nlinarith
  have Q1 : T ≤ max T (2 ^ 44) ∧ 2 ^ 44 ≤ max T (2 ^ 44) ∧ max T (2 ^ 44) ≤ 2 ^ 60 := by omega
  generalize max T (2 ^ 44) = Q at *
  have r1 := sqrt_lt (Q * 2 ^ 64)
  have r2 : 2 ^ 54 ≤ (Q * 2 ^ 64).sqrt + 1 := (abs_le_of_sq_le_sq' (by omega) (by have := Int.sqrt_nonneg (Q * 2 ^ 64); omega)).2
  have r3 : (Q * 2 ^ 64).sqrt ≤ 2 ^ 62 := sqrt_le (by norm_num) (by omega)
  generalize (Q * 2 ^ 64).sqrt = r at *
  have t := floor_ge (L.follow.scale / 2 ^ 20 * r) (2 ^ 76) (by norm_num)
  have s := floor_ge L.follow.scale (2 ^ 20) (by norm_num)
  have n1 : (L.follow.scale : ℝ) < 2 ^ 85 := by exact_mod_cast h.numbers.2.2.2.2
  generalize L.follow.scale / 2 ^ 20 = s' at *
  generalize s' * r / 2 ^ 76 = t' at *
  have r1 : (Q : ℝ) * 2 ^ 64 ≤ (r + 1) ^ 2 := by exact_mod_cast r1.le
  have r2 : (2 ^ 54 : ℝ) ≤ r + 1 := by exact_mod_cast r2
  have r3 : (r : ℝ) ≤ 2 ^ 62 := by exact_mod_cast r3
  have Q0 : (T : ℝ) ≤ Q := by exact_mod_cast Q1.1
  obtain ⟨S1, S0⟩ := h.scale
  generalize wide L = S at *
  have Sp : S ≤ 2 ^ 22 := by norm_num at S0 n1 ⊢; linarith
  have root : √(Y₀ * ι) ≤ (r + 1) / 2 ^ 64 + 1 / 2 ^ 36 := Real.sqrt_le_iff.2
    ⟨by norm_num at r2 ⊢; linarith, by norm_num at a r1 r2 ⊢; nlinarith⟩
  have m3 := mul_le_mul_of_nonneg_right (show 2 ^ 44 * S - 2 ^ 35 ≤ (s' : ℝ) by push_cast at s; norm_num at s S0 ⊢; linarith)
    (show (0 : ℝ) ≤ r by linarith)
  have m4 := mul_le_mul_of_nonneg_left root (show 0 ≤ S by linarith)
  have m5 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ S by linarith)
  push_cast at t
  norm_num at t m3 m4 m5 r3 Sp ⊢
  refine ⟨by nlinarith, by nlinarith⟩

theorem checkSound : CheckSound := by
  intro L hL x κ e
  have h := inside hL
  rw [check_eq, Option.mem_def] at e
  split_ifs at e with c
  obtain ⟨k4, k0, k3⟩ := c
  obtain rfl := Option.some.inj e
  have w := mass_le h (gamma_nonneg h) k4
  have S0 : 0 < wide L := one_pos.trans_le h.scale.1
  have T0 : 0 < 1 + L.t := by linarith [t_nonneg L]
  have adj := adjoint_of (kappa L.toRow L.follow.scale (L.gamma x)) (wide L)
  set M := L.checked x (kappa L.toRow L.follow.scale (L.gamma x))
  have main (j) : (2 : ℝ)⁻¹ ^ 10 ≤ (value M.kappa j).re ∧ √(M.load j * (1 / (1 - M.reserve))) ≤ (value M.kappa j).re := by
    obtain ⟨z, both⟩ := at_root j
    have a := both (exact_adjoint (x := x) h)
    rw [value_exact (κ := kappa L.toRow L.follow.scale (L.gamma x)) h, Complex.ofReal_re] at a
    have b := (abs_le.1 (atRoot_near (L.gamma x) (fun t => 2 ^ 64 * co (exact L x) t) 3 (gamma_near h) z)).1
    simp only [mul_assoc (2 ^ 64 : ℝ), ← mul_sum, Fin.val_zero] at b
    rw [mul_left_comm 2 (2 ^ 64 : ℝ), ← mul_add, ← a] at b
    have w' : (mass (L.gamma x) : ℝ) ≤ 2 ^ 58 := by exact_mod_cast w
    obtain ⟨t1, t2⟩ := target_ge h w z (Y₀ := M.load j) (ι := 1 / (1 - M.reserve)) (sum_nonneg fun _ _ => by positivity) (by linarith) (reserve_real h)
    have c := (abs_le.1 (atRoot_near (kappa L.toRow L.follow.scale (L.gamma x)) (fun t => wide L * co M.kappa t) 0 (fun t => by
      rw [show co M.kappa t = kappa L.toRow L.follow.scale (L.gamma x) t / wide L from (co_val _ (t.castLE (by norm_num))).trans (by simp [M, Line.checked, selfAdjoint, wide]),
        mul_div_cancel₀ _ S0.ne', sub_self, abs_zero]) z)).2
    simp only [mul_assoc (wide L), ← mul_sum, Fin.val_zero] at c
    rw [mul_left_comm 2 (wide L), ← mul_add, ← both (a := M.kappa) adj] at c
    have d : (2 ^ 16 * target L (L.gamma x) z + 2 ^ 48 : ℝ) ≤ atRoot (kappa L.toRow L.follow.scale (L.gamma x)) z := by exact_mod_cast kappa_ge z
    have f : (mass (kappa L.toRow L.follow.scale (L.gamma x)) : ℝ) ≤ 2 ^ 17 := by
      have := sum_le_card_nsmul {t : Fin 128 | t ≠ 0} (fun t => |kappa L.toRow L.follow.scale (L.gamma x) t|) 364 fun t ht => kappa_le (mem_filter.1 ht).2
      rw [card_rest, nsmul_eq_mul] at this
      exact_mod_cast show mass _ ≤ 2 ^ 17 by rw [mass]; omega
    generalize √(M.load j * (1 / (1 - M.reserve))) = y at t2 ⊢
    refine ⟨le_of_mul_le_mul_left ?_ S0, le_of_mul_le_mul_left ?_ S0⟩ <;> linarith
  refine ⟨fun t => ?_, adj, fun j => (main j).1, fun j => ?_, (pads adj S0 k3).trans_eq ?_, (leaves h k4).trans (h.len.trans_eq ?_)⟩
  · by_cases z : t = 0
    · rw [if_pos z, z]; exact k0
    · rw [if_neg z]; exact kappa_le z
  · rw [div_eq_mul_one_div]
    exact (Real.sqrt_le_iff.1 (main j).2).2
  · rw [← b_eq hL, wide, ← div_div]; rfl
  · rw [show M.len = L.B / √(1 + L.t) from rfl, div_pow _ √_, div_pow _ √_, Real.sq_sqrt T0.le, sub_div]

end Glaze.Game.Joined.Check
