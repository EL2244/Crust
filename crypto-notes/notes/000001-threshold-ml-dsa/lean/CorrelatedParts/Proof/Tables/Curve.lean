import CorrelatedParts.Proof.Tables.Fit
/-! # The smoothed deviation, the Hermite coefficients and the main term -/
noncomputable section
namespace CorrelatedParts.Tables
open Classical Finset MeasureTheory Real MomentMatching RoomLocal.Tables.Proof
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open AllLive.Witness (smoothM_mem)
set_option exponentiation.threshold 600
variable {b : Base} {R : ℕ}

theorem smoothParts_spec (h : Fit b R) {g r n j : ℕ} (r0 : 0 < r) (hr : r < g) (hg : g ≤ 32) (hn : 0 < n) {s u : ℝ} (s0 : 0 < s) (hs : s ^ 2 = 1 - r / g)
    (hj : j < (smoothParts b g r n).length) (hu : u ∈ Set.Icc (((j + n : ℕ) : ℝ) / (b.m * n) - 10) (((j + n + 1 : ℕ) : ℝ) / (b.m * n) - 10)) :
    |smoothF b.row s (b.row.B ^ 2 * r / (2 * g)) u| ≤ (smoothParts b g r n).getD j 0 / S := by
  have m1 : 10 ≤ b.m ∧ b.m ≤ 20 := by rcases h.m with e | e <;> omega
  have m0 : (0 : ℝ) < b.m := by exact_mod_cast (by omega : 0 < b.m)
  have g0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have gr : (0 : ℝ) < (g - r : ℕ) := by exact_mod_cast (by omega : 0 < g - r)
  have s2 : s ^ 2 = (g - r : ℕ) / g := by rw [hs, Nat.cast_sub hr.le]; field_simp
  have s1 : s ≤ 1 := by
    have : (0 : ℝ) ≤ r / g := by positivity
    nlinarith
  have mm : 100 ≤ b.m ^ 2 ∧ b.m ^ 2 ≤ 400 := ⟨by nlinarith [m1.1], by nlinarith [m1.2]⟩
  have K : sqrtLo (49 * b.m ^ 2 * (g - r) / g) + 1 ≤ 1000 := by
    have a := sqrtLo_le (49 * b.m ^ 2 * (g - r) / g)
    have c : 49 * b.m ^ 2 * (g - r) / g ≤ 19600 := Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le g r, mm.2])
    generalize sqrtLo _ = x at a
    have := a.trans c
    have : x ≤ 140 := Nat.pow_le_pow_iff_left (n := 2) (by norm_num) |>.1 (this.trans (by norm_num))
    omega
  obtain ⟨C, Z, τ, e, -, τ0, M⟩ := smoothed_spec h.toShape (a := g) (d := 2 * b.m ^ 2 * (g - r)) s0
    (by rw [div_pow, mul_pow, s2]; push_cast; field_simp) (by omega) (by nlinarith [show 1 ≤ g - r by omega, mm.1])
    (by nlinarith [Nat.sub_le g r, mm.2]) K
  simp only [smoothParts, force_eq, e] at hj ⊢
  set c := b.row.B ^ 2 * r / (2 * g)
  obtain ⟨f1, f2, f3, F⟩ := four_ratio (r := b.row) s0 c
  have F := F.const_mul S
  have p0 := h.p_pos
  have pl := h.plo_pos
  have S0 : (0 : ℝ) < S := by rw [S_cast]; positivity
  have S10 : (0 : ℝ) < S1 := by rw [S1_cast]; positivity
  have τ0' : (0 : ℝ) < τ := by exact_mod_cast τ0
  have ph : (0 : ℝ) < b.phi := (mul_pos S10 p0).trans_le h.phi
  have pinv : 1 / b.row.p ≤ S1 / b.plo := by rw [div_le_div_iff₀ p0 pl]; linarith [h.plo]
  have pinv' : S1 / b.phi ≤ 1 / b.row.p := by rw [div_le_div_iff₀ ph p0]; linarith [h.phi]
  generalize he : S * S1 * 5 * (2 ^ 63 * (g - r) ^ 2 + 70000 * b.var * g ^ 2) /
    (b.plo * 10 ^ 5 * 2 ^ 63 * (g - r) ^ 2 * b.m ^ 4 * 24) + 1 = e0 at hj ⊢
  have e0le : S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * variation b.row / s ^ 4) * ((1 / b.m) ^ 4 * (5 / 24)) ≤ e0 := by
    have := lt_div_add (S * S1 * 5 * (2 ^ 63 * (g - r) ^ 2 + 70000 * b.var * g ^ 2))
      (n := b.plo * 10 ^ 5 * 2 ^ 63 * (g - r) ^ 2 * b.m ^ 4 * 24) (by
        have : 0 < b.plo := by exact_mod_cast pl
        have : 0 < g - r := by omega
        have : 0 < b.m := by omega
        positivity)
    rw [← he, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ this
    have v : variation b.row ≤ b.var / 2 ^ 63 := (le_div_iff₀ (by positivity)).2 h.var
    calc _ ≤ S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * (b.var / 2 ^ 63) / s ^ 4) * ((1 / b.m) ^ 4 * (5 / 24)) := by gcongr
      _ = _ := by
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        field_simp; ring
  have At (i : ℕ) (x : Edge) (hx : (ratios (2 ^ 63 * (τ - Z)) (2 ^ 63 * τ * b.phi) (2 ^ 63 * τ * b.plo) e0 (digits (20 * b.m + 1) C)
      (growLo b g r b.m) (growHi b g r b.m))[i]? = some x) :
      x.At (fun u => S * (tilt b.row c u * smoothM b.row s u)) (fun u => S * ratio4 b.row s c u) (1 / b.m) (i / b.m - 10) := by
    obtain ⟨hi, rfl⟩ := ratios_get _ _ _ hx
    rw [digits_length] at hi
    obtain ⟨g1, g2⟩ := grow_mem (b := b) (g := g) (r := r) (Φ := b.m) h.bnd.2 hr.le (by omega) (by omega) (Nat.lt_succ_iff.1 hi)
    obtain ⟨M1, M2⟩ := M i (Nat.lt_succ_iff.1 hi)
    rw [digits_getD _ hi]
    have M0 := (smoothM_mem (r := b.row) s (i / b.m - 10)).1
    generalize (growLo b g r b.m).getD i 0 = lo at g1
    generalize (growHi b g r b.m).getD i 0 = hi' at g2
    generalize digit C i = d at M1 M2
    have E0 := exp_pos (b.row.B * (i / b.m - 10) + c)
    have pl' : 0 < b.plo := by exact_mod_cast pl
    refine ⟨Nat.cast_div_le.trans ?_, le_trans ?_ (lt_div_add' _ (by positivity)), fun u hu => le_trans ?_ (lt_div_add' _ (by positivity))⟩
    · calc _ = (lo : ℝ) * (d / (2 ^ 63 * τ)) * (S1 / b.phi) := by
            simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
        _ ≤ S * exp (b.row.B * (i / b.m - 10) + c) * smoothM b.row s (i / b.m - 10) * (1 / b.row.p) := by gcongr
        _ = _ := by simp only [tilt]; ring
    · calc _ = S * exp (b.row.B * (i / b.m - 10) + c) * smoothM b.row s (i / b.m - 10) * (1 / b.row.p) := by simp only [tilt]; ring
        _ ≤ (hi' : ℝ) * ((d + 2 ^ 63 * (τ - Z : ℕ)) / (2 ^ 63 * τ)) * (S1 / b.plo) := by gcongr
        _ = _ := by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; field_simp
    · have q := ratio4_le (r := b.row) (c := c) (u := u) s0 s1 p0 h.B_mem.2
      have V0 : 0 ≤ variation b.row := sum_nonneg fun _ _ => abs_nonneg _
      have t : tilt b.row c u ≤ hi' / S * (S1 / b.plo) := by
        rw [tilt, div_eq_mul_one_div]
        refine mul_le_mul ((le_div_iff₀' S0).2 (le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) S0.le) g2)) pinv (by positivity) (by positivity)
        linarith [mul_le_mul_of_nonneg_left hu h.B_mem.1.le]
      rw [abs_mul, abs_of_pos S0]
      calc _ ≤ S * (hi' / S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * variation b.row / s ^ 4)) * ((1 / b.m) ^ 4 * (5 / 24)) := by
            gcongr; exact q.trans (by gcongr)
        _ = hi' * (S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * variation b.row / s ^ 4) * ((1 / b.m) ^ 4 * (5 / 24))) / S := by field_simp
        _ ≤ hi' * e0 / S := by gcongr
        _ = _ := by rw [S_cast]; push_cast; norm_num
  generalize ratios _ _ _ _ _ _ _ = L at hj At ⊢
  match L, hj, At with
  | [], hj, _ => exact absurd hj (Nat.not_lt_zero _)
  | [_], hj, _ => exact absurd hj (Nat.not_lt_zero _)
  | [_, _], hj, _ => exact absurd hj (Nat.not_lt_zero _)
  | x :: y :: z :: l, hj, At =>
    have key := cellsOf_bound F (h := 1 / b.m) (by positivity) l (a := 1 / b.m - 10) (x := x) (y := y) (z := z)
      (by convert At 0 x rfl using 1; push_cast; ring) (by convert At 1 y rfl using 1; push_cast; ring)
      (by convert At 2 z rfl using 1; push_cast; ring) (fun i e he => by convert At (i + 3) e he using 1; push_cast; ring) hj
      (τ := (u + 10) * b.m - 1) (by
        have := (div_le_iff₀ (by positivity)).1 (sub_le_iff_le_add.1 hu.1); push_cast at this; linarith)
      (by have := (le_div_iff₀ (by positivity)).1 (le_sub_iff_add_le.1 hu.2); push_cast at this; linarith)
    rw [show 1 / (b.m : ℝ) - 10 + ((u + 10) * b.m - 1) * (1 / b.m) = u by field_simp; ring] at key
    rw [le_div_iff₀' S0, ← abs_of_pos S0, ← abs_mul, mul_comm]
    refine le_trans (le_of_eq ?_) key
    simp only [smoothF, tilt]; congr 1; ring
theorem Fit.plain (h : Fit b R) : AllLive.Witness.Plain b.row :=
  ⟨h.toShape.m_pos, by show b.m ≤ 100; rcases h.m with e | e <;> omega, by linarith [h.B_mem.2], h.last, by linarith [h.p_mem.1]⟩
theorem squares_spec (h : Fit b R) (w : ℕ) {J i : ℕ} (hi : i < J) :
    coefH (δf b.row.B (rule b.row)) (i + 1) ^ 2 ≤ (squares b w J).getD i 0 / 2 ^ 200 := by
  have m0 := h.toShape.m_pos
  have mr : (0 : ℝ) < b.m := by exact_mod_cast m0
  have s0 : 0 < 2 ^ w := by positivity
  have d0 : 0 < 2 * b.m ^ 2 := by positivity
  have d2 : 2 ≤ 2 * b.m ^ 2 := by nlinarith
  have s1 : (0 : ℝ) < S1 := by exact_mod_cast S1_pos
  have p0 : 0 < b.row.p := by linarith [h.p_mem.1]
  obtain ⟨r1, r2⟩ := AllLive.Witness.sqrt_two_pi
  have one : ((2 ^ w : ℕ) : ℝ) = 2 ^ w * exp 0 := by simp
  simp only [squares, force_eq, forceL_eq]
  set lo := chain w 0 _ (10 * b.m + 1) (2 ^ w) _
  set hi' := chain w 1 _ (10 * b.m + 1) (2 ^ w) _
  set A := 250662827463100050241 * b.plo * 2 ^ 63 * 2 ^ w / (10 ^ 20 * S1)
  set A' := 250662827463100050243 * b.phi * 2 ^ 63 * 2 ^ w / (10 ^ 20 * S1) + 1
  have expo (k : ℕ) : 0 + (k : ℝ) * -(((1 : ℕ) : ℝ) / (2 * b.m ^ 2 : ℕ)) + k * (k - 1) / 2 * -((2 : ℝ) / (2 * b.m ^ 2 : ℕ)) = -((k : ℝ) / b.m) ^ 2 / 2 := by
    push_cast; field_simp; ring
  have encl {k : ℕ} (hk : k < 10 * b.m + 1) : |(lo.getD k 0 : ℝ) - 2 ^ w * exp (-((k : ℝ) / b.m) ^ 2 / 2)| ≤ gapL lo hi' 0 := by
    have a1 := neg_le (n := 72) (a := 1) s0 d0 (by omega) (by norm_num); have a2 := neg_le (n := 72) (a := 2) s0 d0 d2 (by norm_num)
    have c1 := le_neg (n := 72) (a := 1) s0 d0 (by norm_num); have c2 := le_neg (n := 72) (a := 2) s0 d0 (by norm_num)
    rw [Nat.cast_pow 2 w, Nat.cast_ofNat] at a1 a2 c1 c2
    have u := chain_le a2 one.le a1 hk; have v := le_chain c2 one.ge c1 hk
    have z := (Nat.cast_le (α := ℝ)).2 ((gapL_ge lo hi' 0).2 k (by rw [chain_length]; exact hk) (by rw [chain_length]; exact hk))
    rw [expo] at u v; rw [Nat.cast_add] at z
    have := Nat.cast_nonneg (α := ℝ) (gapL lo hi' 0)
    rw [abs_le]; constructor <;> linarith
  have llen : lo.length = 10 * b.m + 1 := chain_length ..
  have tlen : b.tab.tail.length = 20 * b.m + 1 := by rw [List.length_tail, h.len]; rfl
  have tab : b.tab.headD 0 :: b.tab.tail = b.tab := by
    have := h.len
    cases e : b.tab with
    | nil => simp [e] at this
    | cons a l => rfl
  have stp : ((10000 / b.m : ℕ) : ℝ) = 10000 / b.m := by rcases h.m with e | e <;> rw [e] <;> norm_num
  obtain ⟨zs, z1, z2, z3⟩ := lanes_spec b.bnd (10000 / b.m) (gapL lo hi' 0) (fun j => 2 ^ w * exp (-edge b.row j ^ 2 / 2)) b.tab.tail 0 (b.tab.headD 0)
    (lo.reverse ++ lo.tail) (by simp [tlen, llen]; omega) (tab.symm ▸ h.le) (fun j hj => by
      rw [tlen] at hj
      have ed : edge b.row (0 + j) = ((j : ℝ) - 10 * b.m) / b.m := by
        show ((0 + j : ℕ) : ℝ) / b.m - 10 = _; rw [zero_add]; field_simp
      rw [ed]
      rcases le_or_gt j (10 * b.m) with c | c
      · rw [List.getD_append _ _ _ _ (by simp [llen]; omega), List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega),
          ← List.getD_eq_getElem?_getD, llen, show 10 * b.m + 1 - 1 - j = 10 * b.m - j by omega]
        have := encl (k := 10 * b.m - j) (by omega)
        rwa [Nat.cast_sub c, ← neg_sq, ← neg_div, neg_sub, Nat.cast_mul, Nat.cast_ofNat] at this
      · rw [List.getD_append_right _ _ _ _ (by simp [llen]; omega), List.length_reverse, llen, List.getD_eq_getElem?_getD, List.getElem?_tail,
          ← List.getD_eq_getElem?_getD, show j - (10 * b.m + 1) + 1 = j - 10 * b.m by omega]
        have := encl (k := j - 10 * b.m) (by omega)
        rwa [Nat.cast_sub c.le, Nat.cast_mul, Nat.cast_ofNat] at this)
    fun j hj => by
      have := h.bnd.2
      rw [tlen] at hj
      rcases h.m with e | e <;> rw [e] at hj ⊢ <;> omega
  set T : ℝ := √(2 * π) * 2 ^ 63 * 2 ^ w
  have T0 : 0 < T := by positivity
  let X (k : ℕ) : ℝ := T * AllLive.Witness.moment b.row k / 16 ^ k
  have step (k : ℕ) : X (k + 1) = (b.bnd * X k + 10000 * (zs.map fun z => z.2 * (He k z.1 / 16 ^ k)).sum) / 160000 := by
    rw [z3 fun x => He k x / 16 ^ k, tlen, tab]
    simp only [X, AllLive.Witness.moment_succ', b.B_eq]
    have : T * ∑ j ∈ range (20 * b.row.m + 1), jump b.row j * (AllLive.Witness.pdf0 (edge b.row j) * He k (edge b.row j + b.bnd / 10 ^ 4)) =
        16 ^ k * ∑ j ∈ range (20 * b.m + 1), ((b.tab.tail.getD j 0 : ℝ) - b.tab.getD j 0) * (2 ^ w * exp (-edge b.row (0 + j) ^ 2 / 2)) *
          (He k (((10000 / b.m * (0 + j) + b.bnd : ℕ) - 100000) / 10000) / 16 ^ k) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have x : (((10000 / b.m * (0 + j) + b.bnd : ℕ) : ℝ) - 100000) / 10000 = edge b.row j + b.bnd / 10 ^ 4 := by
        rw [zero_add, Nat.cast_add, Nat.cast_mul, stp]; show _ = (j : ℝ) / b.m - 10 + _; field_simp; ring
      have q : √(2 * π) ≠ 0 := by positivity
      rw [x, zero_add, jump, h.toShape.entry_eq, h.toShape.entry_eq, List.getD_eq_getElem?_getD (l := b.tab.tail), List.getElem?_tail,
        ← List.getD_eq_getElem?_getD]
      simp only [T, AllLive.Witness.pdf0, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      field_simp
    rw [mul_add, this]
    generalize (∑ j ∈ range (20 * b.m + 1), _ : ℝ) = sm
    field_simp; ring
  have X0 : X 0 = √(2 * π) * b.row.p * 2 ^ 63 * 2 ^ w := by simp only [X, T, AllLive.Witness.moment_zero]; ring
  have lo0 : (A : ℝ) ≤ X 0 := by
    refine Nat.cast_div_le.trans ?_
    rw [X0, div_le_iff₀ (Nat.cast_pos.2 (Nat.mul_pos (by norm_num) S1_pos))]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have := mul_le_mul (show (250662827463100050241 : ℝ) ≤ √(2 * π) * 10 ^ 20 by linarith) h.plo (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ √(2 * π) * 10 ^ 20 * (S1 * b.row.p) * 2 ^ 63 * 2 ^ w := by gcongr
      _ = _ := by ring
  have hi0 : X 0 ≤ A' := by
    refine le_trans ?_ (lt_div_succ _ (Nat.mul_pos (by norm_num) S1_pos))
    rw [X0, le_div_iff₀ (Nat.cast_pos.2 (Nat.mul_pos (by norm_num) S1_pos))]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have := mul_le_mul (show √(2 * π) * 10 ^ 20 ≤ (250662827463100050243 : ℝ) by linarith) h.phi (by positivity) (by norm_num)
    calc _ = √(2 * π) * 10 ^ 20 * (S1 * b.row.p) * 2 ^ 63 * 2 ^ w := by ring
      _ ≤ _ := by gcongr
  have AA : A ≤ A' := by exact_mod_cast lo0.trans hi0
  have A0 : 0 < A := by
    refine Nat.div_pos ?_ (Nat.mul_pos (by norm_num) S1_pos)
    have := h.lo
    calc 10 ^ 20 * S1 ≤ 250662827463100050241 * b.plo * 1 * 1 := by omega
      _ ≤ _ := by gcongr <;> exact Nat.one_le_two_pow
  have key := runL_bound A0 (z2.trans tlen.le) step J (k := 0) (c := A) (ρ := A' - A) z1
    (by rw [Nat.cast_sub AA, Int.cast_natCast, abs_le]; constructor <;> linarith) hi
  rw [Nat.factorial_zero, mul_one, zero_add, add_comm 1 i] at key
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ key
  have A1 : (0 : ℝ) < A := by exact_mod_cast A0
  have f0 : (0 : ℝ) < ((i + 1).factorial : ℕ) := by positivity
  rw [AllLive.Witness.coefH_δf h.plain, if_neg (Nat.succ_ne_zero i), div_pow, mul_pow, Real.sq_sqrt f0.le, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e : X (i + 1) * 16 ^ (i + 1) = T * AllLive.Witness.moment b.row (i + 1) := div_mul_cancel₀ _ (by positivity)
  have a2 : (A : ℝ) * A ≤ (T * b.row.p) ^ 2 := by
    rw [← sq]; exact pow_le_pow_left₀ A1.le (lo0.trans_eq (by rw [X0]; simp only [T]; ring)) 2
  rw [e]
  calc _ = (T * AllLive.Witness.moment b.row (i + 1)) ^ 2 / ((T * b.row.p) ^ 2 * (i + 1).factorial) := by field_simp
    _ ≤ _ := by gcongr

theorem sharpN_le (h : Fit b R) {sq : List ℕ} {chi g r : ℕ} (hsq : ∀ i < sq.length, coefH (δf b.row.B (rule b.row)) (i + 1) ^ 2 ≤ sq.getD i 0 / 2 ^ 200)
    (hchi : ∫ x, δf b.row.B (rule b.row) x ^ 2 ∂γ1 ≤ chi / 2 ^ 200) (hr : r ≤ g) (hg : 0 < g) :
    sharpN b.row.γ g b.row.B (rule b.row) r ≤ .ofReal (sqrtHi (hornerUp ((b.V - 2798978) * r) (b.V * g) chi sq) / W) := by
  obtain ⟨γ0, γ1'⟩ := h.γ_mem
  have v0 : 0 < b.V := by have := h.V.1; omega
  have v : (0 : ℝ) < b.V := by exact_mod_cast v0
  have g0 : (0 : ℝ) < g := by exact_mod_cast hg
  have q0 : 0 ≤ b.row.γ * r / g := by positivity
  have q1 : b.row.γ * r / g < 1 := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    rw [div_lt_one g0]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have e : (((b.V - 2798978) * r : ℕ) : ℝ) / (b.V * g : ℕ) = b.row.γ * r / g := by
    rw [Nat.cast_mul, Nat.cast_sub h.V.1.le, γ_eq]; push_cast; field_simp
  have H := le_hornerUp ((b.V - 2798978) * r) chi (Nat.mul_pos v0 hg) sq
  have Q := (Nat.cast_le (α := ℝ)).2 (le_sqrtHi (hornerUp ((b.V - 2798978) * r) (b.V * g) chi sq))
  rw [e] at H; rw [Nat.cast_pow] at Q
  refine AllLive.Witness.n2_Tr_le_head (Real.sqrt_nonneg _) ((Real.sqrt_lt' one_pos).2 (by linarith))
    AllLive.Witness.measurable_δf (AllLive.Witness.memLp_δf h.plain) (sq.length + 1) (by positivity) (Real.sq_sqrt q0).le hchi ?_
  rw [sum_range_succ', AllLive.Witness.coefH_δf h.plain 0, if_pos rfl, div_pow _ (W : ℝ), W_cast, ← pow_mul (2 : ℝ), le_div_iff₀ (by positivity)]
  refine le_trans ?_ (H.trans Q)
  rw [add_mul, add_mul, sum_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ (by positivity), zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
  refine add_le_add_left (sum_le_sum fun i hi => ?_) _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).1 (hsq i (mem_range.1 hi))) (by positivity)
theorem mains_succ {α : Type} (sq : List ℕ) (chi g r : ℕ) (k : ℕ → ℕ → α) : mains b sq chi g (r + 1) k =
    let N := sqrtHi (hornerUp ((b.V - 2798978) * (r + 1)) (b.V * g) chi sq)
    mains b sq chi g r fun L D => k (L + (g.choose (r + 1) * N ^ (r + 1) / W ^ r + 1))
      (D + (g.choose (r + 1) * ((N + 2 ^ 47) ^ (r + 1) - N ^ (r + 1)) / W ^ r + 1)) := by
  show force (r + 1) (fun r' => force (sqrtHi (hornerUp ((b.V - 2798978) * r') (b.V * g) chi sq)) fun N => force (binom g r') fun C =>
    force (W ^ r) fun d => mains b sq chi g r fun L D => force (L + (C * N ^ r' / d + 1)) fun L' =>
      force (D + (C * ((N + 2 ^ 47) ^ r' - N ^ r') / d + 1)) fun D' => k L' D') = _
  simp only [force_eq, binom_eq]
theorem mains_spec (h : Fit b R) {sq : List ℕ} {chi g : ℕ} (hsq : ∀ i < sq.length, coefH (δf b.row.B (rule b.row)) (i + 1) ^ 2 ≤ sq.getD i 0 / 2 ^ 200)
    (hchi : ∫ x, δf b.row.B (rule b.row) x ^ 2 ∂γ1 ≤ chi / 2 ^ 200) : ∃ L D : ℕ, (∀ (α : Type) (k : ℕ → ℕ → α), mains b sq chi g g k = k L D) ∧
      sharpL b.row.γ g b.row.B (rule b.row) ≤ .ofReal (L / W) ∧ sharpLD b.row.γ g b.row.B (rule b.row) (env h.toShape) ≤ .ofReal (2 * D / W) := by
  have W0 : 0 < W := by rw [W_eq]; positivity
  have Wr : (0 : ℝ) < W := by exact_mod_cast W0
  have part (r : ℕ) (hr : r ≤ g) : ∃ L D : ℕ, (∀ (α : Type) (k : ℕ → ℕ → α), mains b sq chi g r k = k L D) ∧
      ∑ i ∈ Icc 1 r, (g.choose i : ℝ≥0∞) * sharpN b.row.γ g b.row.B (rule b.row) i ^ i ≤ .ofReal (L / W) ∧
      ∑ i ∈ Icc 1 r, (g.choose i : ℝ≥0∞) * ((sharpN b.row.γ g b.row.B (rule b.row) i + sharpD b.row.γ g b.row.B (rule b.row) (env h.toShape) i) ^ i -
        sharpN b.row.γ g b.row.B (rule b.row) i ^ i) ≤ .ofReal (D / W) := by
    induction r with
    | zero => exact ⟨0, 0, fun _ _ => rfl, by simp, by simp⟩
    | succ r ih =>
      obtain ⟨L, D, e, l, d⟩ := ih (by omega)
      have n := sharpN_le h hsq hchi hr (by omega)
      have dd := sharpD_le h hr
      refine ⟨_, _, fun α k => by rw [mains_succ]; exact e .., ?_, ?_⟩ <;>
        rw [sum_Icc_succ_top (by omega), Nat.cast_add, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
      · refine add_le_add l ((mul_le_mul_right (pow_le_pow_left' n _) _).trans ?_)
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lt_div_succ _ (by positivity)) Wr.le))
        push_cast; rw [div_pow, pow_succ (W : ℝ)]; field_simp
      · refine add_le_add d ((mul_le_mul_right (pow_gap_le (by positivity) (by positivity) n dd _) _).trans ?_)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lt_div_succ _ (by positivity)) Wr.le))
        have : (1 / 2 ^ 53 : ℝ) = (2 ^ 47 : ℕ) / W := by rw [W_cast]; norm_num
        rw [this, ← add_div, ← Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_add_right ..) _), Nat.cast_pow, Nat.cast_pow,
          Nat.cast_pow W, div_pow, div_pow, pow_succ (W : ℝ)]
        field_simp
  obtain ⟨L, D, e, l, d⟩ := part g le_rfl
  refine ⟨L, D, e, l, (mul_le_mul_right d 2).trans_eq ?_⟩
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc]
end CorrelatedParts.Tables
