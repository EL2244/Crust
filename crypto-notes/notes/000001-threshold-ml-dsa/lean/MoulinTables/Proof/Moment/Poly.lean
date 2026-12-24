import MoulinTables.Proof.Moment.Model

/-! # Slopes of polynomials on `[-1, 1]`, and the cost of one narrow cell -/
noncomputable section
namespace MoulinTables.Moment.Cells
open Finset Real
set_option exponentiation.threshold 1000

theorem ev_le : ∀ (l : List ℤ) {η : ℝ}, |η| ≤ 1 → |ev l η| ≤ absSum l
  | [], _, _ => by simp [ev, absSum]
  | a :: l, η, h => by
    have := ev_le l h
    rw [ev, absSum, force_eq, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; nlinarith [abs_nonneg (ev l η), abs_nonneg η]
/-- The divided difference. -/
def dd : List ℤ → ℝ → ℝ → ℝ | [], _, _ => 0 | _ :: l, x, y => ev l y + x * dd l x y
theorem ev_sub : ∀ (l : List ℤ) (x y : ℝ), ev l x - ev l y = (x - y) * dd l x y
  | [], _, _ => by simp [ev, dd]
  | a :: l, x, y => by rw [ev, ev, dd]; linear_combination x * ev_sub l x y
theorem dd_le : ∀ (l : List ℤ) {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |dd l x y| ≤ lip₁ l
  | [], _, _, _, _ => by simp [dd, lip₁]
  | a :: l, x, y, hx, hy => by
    have := dd_le l hx hy
    rw [dd, lip₁, force_eq, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add (ev_le l hy) ?_)
    rw [abs_mul]; nlinarith [abs_nonneg (dd l x y), abs_nonneg x]
theorem ev_lip (l : List ℤ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |ev l x - ev l y| ≤ lip₁ l * |x - y| := by
  rw [ev_sub, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (dd_le l hx hy) (abs_nonneg _)
theorem dd_lip : ∀ (l : List ℤ) {x y x' y' : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x'| ≤ 1 → |y'| ≤ 1 →
    |dd l x y - dd l x' y'| ≤ lip₂ l * (|x - x'| + |y - y'|)
  | [], _, _, _, _, _, _, _, _ => by simp [dd, lip₂]
  | a :: l, x, y, x', y', hx, hy, hx', hy' => by
    have h1 := dd_lip l hx hy hx' hy'
    have h2 := ev_lip l hy hy'
    have h3 := dd_le l hx hy
    rw [dd, dd, lip₂, force_eq, Nat.cast_add, show ev l y + x * dd l x y - (ev l y' + x' * dd l x' y') =
      (ev l y - ev l y') + (x - x') * dd l x y + x' * (dd l x y - dd l x' y') by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (x - x')), mul_le_of_le_one_left (abs_nonneg (dd l x y - dd l x' y')) hx']
theorem horner_widen (e : ℤ) : ∀ l : List ℤ, (horner e (widen l) : ℝ) * 1024 = 1024 ^ l.length * ev l (e / 1024)
  | [] => by simp [horner, widen, ev]
  | a :: l => by
    rw [widen, horner, forceI_eq, ev, List.length_cons]; push_cast
    linear_combination (e : ℝ) * horner_widen e l
theorem horner_twelve {l : List ℤ} (h : l.length = 12) (e : ℤ) : (horner e (widen l) : ℝ) = 1024 ^ 11 * ev l (e / 1024) := by
  have := horner_widen e l
  rw [h] at this; linarith

theorem floor_mem (a : ℤ) {d : ℕ} (hd : 0 < d) : ((a / d : ℤ) : ℝ) ≤ a / d ∧ (a : ℝ) / d ≤ (a / d : ℤ) + 1 := by
  have d0 : (0 : ℤ) < d := by exact_mod_cast hd
  have d1 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ d1, div_le_iff₀ d1]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a d0.ne', by exact_mod_cast (Int.lt_ediv_add_one_mul_self a d0).le⟩

/-- The ratio lies under the value at which `phi` is read. -/
theorem ratio_le {s : Span} {lo hi : ℕ} {Nh : ℤ} {δ N R : ℝ} (hd : 0 < s.d) (h0 : (s.n₀ : ℝ) / s.d ≤ δ) (h1 : δ ≤ s.n₁ / s.d) (l0 : 0 < lo)
    (hl : lo ≤ R) (hh : R ≤ hi) (hN : N ≤ Nh) : δ * N / R ≤
      ((if 0 ≤ Nh then s.n₁ * Nh * 2 ^ 128 / (s.d * lo : ℕ) + 1 else -(s.n₀ * -Nh * 2 ^ 128 / (s.d * hi : ℕ)) : ℤ) : ℝ) / 2 ^ 128 := by
  have d0 : (0 : ℝ) < s.d := by exact_mod_cast hd
  have l1 : (0 : ℝ) < lo := by exact_mod_cast l0
  have R0 : 0 < R := l1.trans_le hl
  have δ0 : 0 ≤ δ := le_trans (by positivity) h0
  have h0' : 0 < hi := by exact_mod_cast R0.trans_le hh
  refine le_trans (b := δ * Nh / R) (by gcongr) ?_
  rw [le_div_iff₀ (by positivity)]
  split_ifs with c
  · have c' : (0 : ℝ) ≤ Nh := by exact_mod_cast c
    refine le_trans ?_ ((floor_mem (s.n₁ * Nh * 2 ^ 128) (Nat.mul_pos hd l0)).2.trans_eq (by push_cast; rfl))
    calc _ ≤ (s.n₁ : ℝ) / s.d * Nh / lo * 2 ^ 128 := by gcongr
      _ = _ := by simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Int.cast_ofNat]; field_simp
  · have c' : (0 : ℝ) ≤ -Nh := by have : (Nh : ℝ) < 0 := by exact_mod_cast not_le.1 c
                                  linarith
    rw [Int.cast_neg, le_neg]
    refine (floor_mem (s.n₀ * -Nh * 2 ^ 128) (Nat.mul_pos hd h0')).1.trans ?_
    calc _ = s.n₀ / s.d * -Nh / hi * (2 : ℝ) ^ 128 := by
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Int.cast_ofNat, Int.cast_neg]; field_simp
      _ ≤ δ * -Nh / R * 2 ^ 128 := by gcongr
      _ = _ := by ring

theorem ripple_nonneg {S : Setup} {μ} (h : S.Near μ) (m : ℝ) : 0 ≤ S.ripple μ m := sum_nonneg fun x _ => by
  have m0 : 0 ≤ massOf S.masses S.bits x := by unfold massOf; positivity
  have := (abs_le.1 (h x)).1
  have : massOf S.masses S.bits x / 2 ^ 250 ≤ massOf S.masses S.bits x := div_le_self m0 (by norm_num)
  exact mul_nonneg (by linarith) (exp_pos _).le

/-- The slope of the smoothed table over a shift. -/
theorem slope_mem {S : Setup} {μ} (hμ : S.Near μ) {j x : ℤ} {a : List ℤ} {E u : ℕ} (ha : S.Models j a E) {s : Span} {δ e : ℝ} (n0 : 0 < s.n₀) (hd : 0 < s.d)
    (hm : 0 < s.mid) (h0 : (s.n₀ : ℝ) / s.d ≤ δ) (hr : |δ * 2 ^ 14 - s.mid| ≤ (s.rad : ℝ)) (hx : |e - x| ≤ u) (b1 : |e| ≤ 1024) (b2 : |e - δ * 2 ^ 14| ≤ 1024)
    (b3 : |(x : ℝ)| ≤ 1024) (b4 : |(x : ℝ) - s.mid| ≤ 1024) :
    |(U * S.ripple μ ((j + e) / 2 ^ 14 - δ) - U * S.ripple μ ((j + e) / 2 ^ 14)) / δ -
      ((horner (x - s.mid) (widen a) - horner x (widen a)) * 2 ^ 14 / (1024 ^ 11 * s.mid : ℕ) : ℤ)| ≤
      (16 * lip₂ a * (2 * u + s.rad) / 1024 + 2 * E * s.d / s.n₀ + 3 : ℕ) := by
  have d0 : (0 : ℝ) < s.d := by exact_mod_cast hd
  have n1 : (0 : ℝ) < s.n₀ := by exact_mod_cast n0
  have m1 : (0 : ℝ) < s.mid := by exact_mod_cast hm
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) h0
  have unit {y : ℝ} (h : |y| ≤ 1024) : |y / 1024| ≤ 1 := by rw [abs_div, div_le_one (by norm_num)]; simpa using h
  have p := ha.2 μ hμ _ (unit b1)
  have q := ha.2 μ hμ _ (unit b2)
  rw [show (j : ℝ) / 2 ^ 14 + e / 1024 / 16 = (j + e) / 2 ^ 14 by ring] at p
  rw [show (j : ℝ) / 2 ^ 14 + (e - δ * 2 ^ 14) / 1024 / 16 = (j + e) / 2 ^ 14 - δ by ring] at q
  have t := ev_sub a ((e - δ * 2 ^ 14) / 1024) (e / 1024)
  have t0 := ev_sub a ((x - s.mid) / 1024) (x / 1024)
  have L := dd_lip a (unit b2) (unit b1) (unit b4) (unit b3)
  have f := floor_mem ((horner (x - s.mid) (widen a) - horner x (widen a)) * 2 ^ 14) (d := 1024 ^ 11 * s.mid) (by positivity)
  have e0 : (((horner (x - s.mid) (widen a) - horner x (widen a)) * 2 ^ 14 : ℤ) : ℝ) / (1024 ^ 11 * s.mid : ℕ) =
      -16 * dd a ((x - s.mid) / 1024) (x / 1024) := by
    push_cast; rw [horner_twelve ha.1, horner_twelve ha.1, ← mul_sub]; push_cast; rw [t0]; field_simp; ring
  rw [e0] at f
  generalize (horner (x - s.mid) (widen a) - horner x (widen a)) * 2 ^ 14 / (1024 ^ 11 * s.mid : ℕ) = N at f ⊢
  have g1 := le_div_succ (16 * lip₂ a * (2 * u + s.rad)) 1024 (by norm_num)
  have g2 := le_div_succ (2 * E * s.d) s.n₀ n0
  have w : |(e - δ * 2 ^ 14) / 1024 - (x - s.mid) / 1024| + |e / 1024 - x / 1024| ≤ (2 * u + s.rad : ℝ) / 1024 := by
    have a1 := abs_le.1 hr; have a2 := abs_le.1 hx
    have : |(e - δ * 2 ^ 14) / 1024 - (x - s.mid) / 1024| ≤ (u + s.rad : ℝ) / 1024 := abs_le.2 ⟨by linarith, by linarith⟩
    have : |e / 1024 - x / 1024| ≤ (u : ℝ) / 1024 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have L := abs_le.1 (L.trans (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)))
  have hE : 2 * (E : ℝ) / δ ≤ 2 * E * s.d / s.n₀ := by
    calc _ ≤ 2 * (E : ℝ) / (s.n₀ / s.d) := by gcongr
      _ = _ := by field_simp
  generalize U * S.ripple μ ((j + e) / 2 ^ 14 - δ) = Y at q ⊢
  generalize U * S.ripple μ ((j + e) / 2 ^ 14) = X at p ⊢
  have k : |(Y - X) / δ + 16 * dd a ((e - δ * 2 ^ 14) / 1024) (e / 1024)| ≤ 2 * E / δ := by
    rw [show (Y - X) / δ + 16 * dd a ((e - δ * 2 ^ 14) / 1024) (e / 1024) =
      ((Y - ev a ((e - δ * 2 ^ 14) / 1024)) - (X - ev a (e / 1024))) / δ by
        rw [eq_div_iff δ0.ne', add_mul, div_mul_cancel₀ _ δ0.ne']; linear_combination t, abs_div, abs_of_pos δ0]
    gcongr
    exact (abs_sub _ _).trans (by linarith)
  have k := abs_le.1 k
  generalize 16 * lip₂ a * (2 * u + s.rad) / 1024 = A at g1 ⊢
  generalize 2 * E * s.d / s.n₀ = B at g2 ⊢
  push_cast at g1 g2 ⊢
  exact abs_le.2 ⟨by linarith [f.1, f.2], by linarith [f.1, f.2]⟩

/-- The cost at a point of a narrow cell. -/
theorem price_ge (hp : PhiSound) {S : Setup} {μ} (hμ : S.Near μ) {j x : ℤ} {a : List ℤ} {E u w env lo hi : ℕ} (ha : S.Models j a E) {s : Span} {δ e : ℝ}
    (n0 : 0 < s.n₀) (hd : 0 < s.d) (hm : 0 < s.mid) (h0 : (s.n₀ : ℝ) / s.d ≤ δ) (h1 : δ ≤ s.n₁ / s.d) (hr : |δ * 2 ^ 14 - s.mid| ≤ (s.rad : ℝ))
    (hx : |e - x| ≤ u) (b1 : |e| ≤ 1024) (b2 : |e - δ * 2 ^ 14| ≤ 1024) (b3 : |(x : ℝ)| ≤ 1024) (b4 : |(x : ℝ) - s.mid| ≤ 1024) (l0 : 0 < lo)
    (hl : lo ≤ U * S.ripple μ ((j + e) / 2 ^ 14)) (hh : U * S.ripple μ ((j + e) / 2 ^ 14) ≤ hi)
    (he : U * exp (-(S.c * ((j + e) / 2 ^ 14) ^ 2)) ≤ env) :
    S.cost μ δ ((j + e) / 2 ^ 14) * (w / 2 ^ 14) ≤ δ ^ 2 * price (widen a) E (lip₂ a) u w env lo hi x (horner x (widen a)) s / 2 ^ 200 := by
  have sl := slope_mem hμ ha n0 hd hm h0 hr hx b1 b2 b3 b4
  have u0 := U_pos
  have y0 := mul_nonneg u0.le (ripple_nonneg hμ ((j + e) / 2 ^ 14 - δ))
  have δ0 : 0 < δ := lt_of_lt_of_le (by have : (0 : ℝ) < s.n₀ := by exact_mod_cast n0
                                        have : (0 : ℝ) < s.d := by exact_mod_cast hd
                                        positivity) h0
  have l1 : (0 : ℝ) < lo := by exact_mod_cast l0
  simp only [price, forceI_eq, force_eq, Setup.cost]
  rw [← mul_div_mul_left (S.ripple μ ((j + e) / 2 ^ 14 - δ)) _ u0.ne', show S.ripple μ ((j + e) / 2 ^ 14) = U * S.ripple μ ((j + e) / 2 ^ 14) / U by
    field_simp, mul_div_cancel₀ _ u0.ne']
  generalize U * S.ripple μ ((j + e) / 2 ^ 14 - δ) = Y at sl y0 ⊢
  generalize U * S.ripple μ ((j + e) / 2 ^ 14) = R at sl hl hh ⊢
  generalize exp (-(S.c * ((j + e) / 2 ^ 14) ^ 2)) = C, exp_pos (-(S.c * ((j + e) / 2 ^ 14) ^ 2)) = C0 at he ⊢
  generalize (horner (x - s.mid) (widen a) - horner x (widen a)) * 2 ^ 14 / (1024 ^ 11 * s.mid : ℕ) = N at sl ⊢
  generalize 16 * lip₂ a * (2 * u + s.rad) / 1024 + 2 * E * s.d / s.n₀ + 3 = err at sl ⊢
  have R0 : 0 < R := l1.trans_le hl
  obtain ⟨N', rfl⟩ : ∃ N', Y = R + δ * N' := ⟨(Y - R) / δ, by field_simp; ring⟩
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ δ0.ne'] at sl
  have r := ratio_le (Nh := N + err) hd h0 h1 l0 hl hh (N := N') (by push_cast; linarith [(abs_le.1 sl).2])
  have e1 : (R + δ * N') / R = 1 + δ * N' / R := by field_simp
  have φ := hp.2 _ ((R + δ * N') / R) (by positivity) (by rw [e1]; exact add_le_add le_rfl r)
  have φ0 : 0 ≤ phi ((R + δ * N') / R) := sum_nonneg fun i hi => mul_nonneg (by
    have : (i : ℝ) ≤ 255 := by exact_mod_cast (mem_range.1 hi).le
    linarith) (by positivity)
  rw [hp.1]
  generalize phiHi _ = F at φ ⊢
  generalize phi _ = f at φ φ0 ⊢
  have M : N' ^ 2 ≤ ((N.natAbs + err : ℕ) : ℝ) * (N.natAbs + err : ℕ) := by
    rw [← sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    linarith [abs_sub_abs_le_abs_sub N' N]
  generalize N.natAbs + err = M' at M ⊢
  have g := le_div_succ (w * env * (M' * M') * F) (lo * 2 ^ 454) (by positivity)
  rw [mul_div_assoc (δ ^ 2)]
  have hC : C ≤ env / U := by rw [le_div_iff₀ u0]; linarith
  calc _ = δ ^ 2 * (w * C * N' ^ 2 * f / (R * U * 2 ^ 14)) := by rw [e1]; field_simp; ring
    _ ≤ δ ^ 2 * (w * (env / U) * (M' * M') * F / (lo * U * 2 ^ 14)) := by gcongr
    _ = δ ^ 2 * (((w * env * (M' * M') * F : ℕ) : ℝ) / (lo * 2 ^ 454 : ℕ) / 2 ^ 200) := by
        have : U * U * 2 ^ 14 = 2 ^ 454 * 2 ^ 200 := by unfold U; rw [← pow_add, ← pow_add, ← pow_add]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [div_div, mul_assoc (lo : ℝ) (2 ^ 454), ← this]; field_simp
    _ ≤ _ := by gcongr

end MoulinTables.Moment.Cells
