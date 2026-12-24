import RoomLocal.Tables.Proof.Term
import RoomLocal.Tables.Proof.Curve
import RoomLocal.Tables.Proof.Hermite
/-! # The step functions bound the smoothed deviations, and give `T₁` and the main term -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open AllLive.Witness (W_cell W_mem measurable_W)
open MomentMatching.Proof (asm_Rf_mono)
attribute [local irreducible] S S1 W
variable {b : Base} {R : ℕ}

theorem flat_getD {n : ℕ} (hn : 0 < n) : ∀ (t : List ℕ) (j : ℕ), (t.flatMap (List.replicate n)).getD j 0 = t.getD (j / n) 0
  | [], _ => by simp
  | a :: t, j => by
    rw [List.flatMap_cons]
    rcases lt_or_ge j n with c | c
    · rw [List.getD_append _ _ _ _ (by simpa), List.getD_replicate _ c, Nat.div_eq_of_lt c]; rfl
    · rw [List.getD_append_right _ _ _ _ (by simpa), List.length_replicate, flat_getD hn t, Nat.div_eq_sub_div hn c]; rfl
theorem sub_eq' (a c : ℕ) : Nat.sub a c = a - c := (rfl)
theorem mul_eq' (a c : ℕ) : Nat.mul a c = a * c := (rfl)
theorem quot_eq (a c : ℕ) : Nat.div a c = a / c := (rfl)
theorem succ_eq' (a : ℕ) : Nat.succ a = a + 1 := (rfl)
theorem rawFrom_getD (dlo dhi : ℕ) : ∀ (l gs hs : List ℕ) (j : ℕ), j < (rawFrom dlo dhi l gs hs).length → j < hs.length ∧
    (rawFrom dlo dhi l gs hs).getD j 0 = max (l.getD j 0 * hs.getD j 0 * S1 / dhi + 1 - S) (S - l.getD j 0 * gs.getD j 0 * S1 / dlo)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, g :: gs, c :: hs, j, h => by
    have e : rawFrom dlo dhi (a :: l) (g :: gs) (c :: hs) = max (a * c * S1 / dhi + 1 - S) (S - a * g * S1 / dlo) :: rawFrom dlo dhi l gs hs := by
      simp only [rawFrom, force_eq, maxN_eq, sub_eq', mul_eq', quot_eq, succ_eq']
    rw [e] at h ⊢
    cases j with
    | zero => exact ⟨Nat.succ_pos _, by simp only [List.getD_cons_zero]⟩
    | succ j => have := rawFrom_getD dlo dhi l gs hs j (by simpa using h); exact ⟨Nat.succ_lt_succ this.1, by simpa only [List.getD_cons_succ] using this.2⟩
theorem sub_cast (a c : ℕ) : (a : ℝ) - c ≤ (a - c : ℕ) := by
  rw [sub_le_iff_le_add, ← Nat.cast_add]; exact Nat.cast_le.2 le_tsub_add
theorem S1_real : (0 : ℝ) < S1 := by rw [S1_eq]; positivity
theorem Shape.m_range (h : Shape b) : 10 ≤ b.m ∧ b.m ≤ 20 := by rcases h.m with e | e <;> omega
theorem rawParts_spec (h : Fit b R) {n j : ℕ} (hn : 0 < n) (hj : j < (rawParts b n).length) {θ : ℝ}
    (h1 : (j : ℝ) / (b.m * n) - 10 ≤ θ) (h2 : θ < (j + 1 : ℝ) / (b.m * n) - 10) :
    |b.row.W θ * exp (b.row.B * θ + b.row.B ^ 2 / 2) / b.row.p - 1| ≤ (rawParts b n).getD j 0 / S := by
  have m := h.toShape.m_range
  have Φ0 : 0 < b.m * n := Nat.mul_pos (by omega) hn
  simp only [rawParts, force_eq] at hj ⊢
  obtain ⟨l, e⟩ := rawFrom_getD _ _ _ _ _ j hj
  rw [List.length_tail, (grow_length ..).2, Nat.add_sub_cancel] at l
  have t (l : List ℕ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by cases l <;> rfl
  rw [e, flat_getD hn, t, t]
  have lo := (grow_mem (g := 1) (r := 1) (i := j) h.bnd.2 le_rfl one_pos Φ0 l.le).1
  have hi := (grow_mem (g := 1) (r := 1) (i := j + 1) h.bnd.2 le_rfl one_pos Φ0 l).2
  have ⟨m', n'⟩ : (0 : ℝ) < b.m ∧ (0 : ℝ) < n := ⟨by exact_mod_cast (by omega : 0 < b.m), by exact_mod_cast hn⟩
  have w : b.row.W θ = (b.tab.getD (j / n + 1) 0 : ℕ) / 2 ^ 63 := by
    have a : ((j / n : ℕ) : ℝ) * n ≤ j := by exact_mod_cast Nat.div_mul_le_self j n
    have c : (j : ℝ) + 1 ≤ ((j / n : ℕ) + 1) * n := by exact_mod_cast (Nat.lt_div_mul_add hn).trans_eq (by ring)
    have d : j / n < 20 * b.m := Nat.div_lt_of_lt_mul (by rw [mul_comm n, mul_assoc]; exact l)
    generalize j / n = i at a c d ⊢
    rw [W_cell (r := b.row) (by show 0 < b.m; omega) (n := (i + 1 : ℕ)) ?_ ?_, AllLive.Witness.ext, Int.toNat_natCast, min_eq_left (by show _ ≤ 20 * b.m + 1; omega),
      h.toShape.entry_eq]
    · refine le_trans (sub_le_sub_right ?_ _) h1
      show (_ : ℝ) / b.m ≤ _
      rw [div_le_div_iff₀ m' (by positivity)]; push_cast; nlinarith
    · refine h2.trans_le (sub_le_sub_right ?_ _)
      show _ ≤ (_ : ℝ) / b.m
      rw [div_le_div_iff₀ (by positivity) m']; push_cast; nlinarith
  rw [w]
  generalize b.tab.getD (j / n + 1) 0 = a
  generalize (growLo b 1 1 (b.m * n)).getD j 0 = g at lo
  generalize (growHi b 1 1 (b.m * n)).getD (j + 1) 0 = g' at hi
  have B := h.B_mem; have p := h.p_mem; have S0 := S_real; have S1' := S1_real
  have p0 : 0 < b.row.p := by linarith
  have plo : (0 : ℝ) < b.plo := by have := (Nat.cast_le (α := ℝ)).2 h.lo; push_cast at this; linarith
  have phi : (0 : ℝ) < b.phi := lt_of_lt_of_le (mul_pos S1' (by linarith)) h.phi
  set E := exp (b.row.B * θ + b.row.B ^ 2 / 2)
  have E0 : 0 < E := exp_pos _
  have lo' : (g : ℝ) ≤ S * E := lo.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by push_cast; nlinarith)) S0.le)
  have hi' : S * E ≤ g' := (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by push_cast; nlinarith)) S0.le).trans hi
  have u : S * (a / 2 ^ 63 * E / b.row.p) ≤ (a * g' * S1 / (2 ^ 63 * b.plo) + 1 : ℕ) := by
    refine le_trans ?_ (lt_div_succ _ (Nat.mul_pos (by norm_num) (by exact_mod_cast plo)))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc _ = a * (S * E) * S1 / (2 ^ 63 * (S1 * b.row.p)) := by field_simp
      _ ≤ _ := by gcongr; exact h.plo
  have d : ((a * g * S1 / (2 ^ 63 * b.phi) : ℕ) : ℝ) ≤ S * (a / 2 ^ 63 * E / b.row.p) := by
    refine Nat.cast_div_le.trans ?_
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ a * (S * E) * S1 / (2 ^ 63 * (S1 * b.row.p)) := by gcongr; exact h.phi
      _ = _ := by field_simp
  rw [le_div_iff₀ S0, Nat.cast_max, ← abs_of_pos S0, ← abs_mul, abs_le]
  constructor
  · linarith [sub_cast S (a * g * S1 / (2 ^ 63 * b.phi)), le_max_right ((a * g' * S1 / (2 ^ 63 * b.plo) + 1 - S : ℕ) : ℝ) (S - a * g * S1 / (2 ^ 63 * b.phi) : ℕ)]
  · exact le_max_of_le_left (by linarith [sub_cast (a * g' * S1 / (2 ^ 63 * b.plo) + 1) S])

/-- From a bound on one part to the step function. -/
theorem le_steps {U : List ℕ} {c Φ j : ℕ} {x y : ℝ} (hn : ⌈Φ * x⌉₊ < (outward U c).length) (h1 : c ≤ j + ⌈Φ * x⌉₊) (h2 : j ≤ c + ⌈Φ * x⌉₊) (y1 : y ≤ 1)
    (hy : y ≤ U.getD j 0 / S + 1 / 2 ^ 40) : y ≤ steps (outward U c) Φ x := by
  have := (Nat.cast_le (α := ℝ)).2 (outward_covers hn h1 h2)
  refine le_trans ?_ (div_le_div_of_nonneg_right this S_real.le)
  rw [le_div_iff₀ S_real, Nat.cast_min, le_min_iff]
  refine ⟨by nlinarith [S_real], (mul_le_mul_of_nonneg_right hy S_real.le).trans_eq ?_⟩
  rw [add_mul, div_mul_cancel₀ _ S_real.ne', S_cast]; push_cast; norm_num
theorem steps_top {G : List ℕ} {Φ : ℕ} {x : ℝ} (h : G.length ≤ ⌈Φ * x⌉₊) : steps G Φ x = 1 := by
  rw [steps, List.getD_eq_default _ _ h, div_self S_real.ne']
theorem raw_steps (h : Fit b R) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 100) (off : b.bnd * (b.m * n) % 10 ^ 4 ≠ 0) {x y : ℝ}
    (h1 : Rf b.row.B b.row.p (env h.toShape).ψm x ≤ y) (h2 : y ≤ Rf b.row.B b.row.p (env h.toShape).ψp x) :
    |y - 1| ≤ steps (outward (rawParts b n) (10 * (b.m * n) - b.bnd * (b.m * n) / 10 ^ 4 - 1)) (b.m * n) |x| := by
  have m := h.toShape.m_range
  set Φ := b.m * n with hΦ
  set s := b.bnd * Φ / 10 ^ 4
  rcases le_or_gt (outward (rawParts b n) (10 * Φ - s - 1)).length ⌈(Φ : ℕ) * |x|⌉₊ with c | c
  · rw [steps_top c]; exact dev_le_one h h1 h2
  obtain ⟨θ, t1, t2⟩ := raw_near h h1 h2
  have Φ0 : 10 ≤ Φ := by nlinarith
  have Φ1 : (Φ : ℝ) ≤ 2000 := by exact_mod_cast (by nlinarith : Φ ≤ 2000)
  have Φ' : (0 : ℝ) < Φ := by exact_mod_cast (by omega : 0 < Φ)
  have s1 : 20 * s ≤ Φ := by have := h.bnd.2; have : b.bnd * Φ ≤ 500 * Φ := Nat.mul_le_mul_right _ this; omega
  have s2 : (s : ℝ) + 1 / 10 ^ 4 ≤ b.row.B * Φ ∧ b.row.B * Φ ≤ s + 1 - 1 / 10 ^ 4 := by
    have a : (10 ^ 4 * s + 1 : ℝ) ≤ b.bnd * Φ := by exact_mod_cast (by omega : 10 ^ 4 * s + 1 ≤ b.bnd * Φ)
    have c : (b.bnd * Φ + 1 : ℝ) ≤ 10 ^ 4 * s + 10 ^ 4 := by exact_mod_cast (by omega : b.bnd * Φ + 1 ≤ 10 ^ 4 * s + 10 ^ 4)
    show _ ≤ (b.bnd : ℝ) / 10 ^ 4 * Φ ∧ (b.bnd : ℝ) / 10 ^ 4 * Φ ≤ _
    constructor <;> linarith
  have l := outward_length (rawParts b n) (10 * Φ - s - 1)
  set N := ⌈(Φ : ℕ) * |x|⌉₊
  have N1 : Φ * |x| ≤ N := Nat.le_ceil _
  obtain ⟨t3, t4⟩ := abs_le.1 t1
  have x1 := mul_le_mul_of_nonneg_left (le_abs_self x) Φ'.le; have x2 := mul_le_mul_of_nonneg_left (neg_abs_le x) Φ'.le
  have cc : ((10 * Φ - s - 1 : ℕ) : ℝ) = 10 * Φ - s - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have Nc : (N : ℝ) ≤ 10 * Φ - s - 1 := cc ▸ Nat.cast_le.2 (by omega)
  have lo : (10 * Φ - s - 1 : ℝ) - N ≤ Φ * (θ + 10) := by nlinarith
  have hi : Φ * (θ + 10) < (10 * Φ - s - 1 : ℝ) + N + 1 := by nlinarith
  have z : 0 ≤ Φ * (θ + 10) := by linarith
  have f1 := Nat.floor_le z; have f2 := Nat.lt_floor_add_one (Φ * (θ + 10))
  have j1 : 10 * Φ - s - 1 < ⌊Φ * (θ + 10)⌋₊ + N + 1 := by rw [← Nat.cast_lt (α := ℝ), cc]; push_cast; linarith
  have j2 : ⌊Φ * (θ + 10)⌋₊ < 10 * Φ - s - 1 + N + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast [cc]; linarith
  refine le_steps c (j := ⌊Φ * (θ + 10)⌋₊) (by omega) (by omega) (dev_le_one h h1 h2) (t2.trans (add_le_add_left (rawParts_spec h hn (by omega) ?_ ?_) _))
  · rw [← Nat.cast_mul, sub_le_iff_le_add, div_le_iff₀' Φ']; exact f1
  · rw [← Nat.cast_mul, lt_sub_iff_add_lt, lt_div_iff₀' Φ']; exact f2
theorem smooth_steps (h : Fit b R) {g r n : ℕ} (r0 : 0 < r) (hr : r < g) (hg : g ≤ 32) (hn : 0 < n) {f : ℝ → ℝ} (hf : Measurable f)
    (h1 : ∀ θ, (env h.toShape).ψm θ ≤ f θ) (h2 : ∀ θ, f θ ≤ (env h.toShape).ψp θ) (x : ℝ) :
    |∫ ξ, (Rf b.row.B b.row.p f (x + √(1 - (r : ℝ) / g) * ξ) - 1) ∂γ1| ≤
      steps (outward (smoothParts b g r n) (10 * (b.m * n) - b.bnd * r * (b.m * n) / (10 ^ 4 * g) - 1 - n)) (b.m * n) |x| := by
  have m := h.toShape.m_range
  have p0 : 0 < b.row.p := by linarith [h.p_mem.1]
  have one : |∫ ξ, (Rf b.row.B b.row.p f (x + √(1 - (r : ℝ) / g) * ξ) - 1) ∂γ1| ≤ 1 :=
    AllLive.Witness.abs_integral_le fun ξ => dev_le_one h (asm_Rf_mono p0 h1 _) (asm_Rf_mono p0 h2 _)
  set Φ := b.m * n with hΦ
  set s := b.bnd * r * Φ / (10 ^ 4 * g) with hs
  rcases le_or_gt (outward (smoothParts b g r n) (10 * Φ - s - 1 - n)).length ⌈(Φ : ℕ) * |x|⌉₊ with c | c
  · rw [steps_top c]; exact one
  have ⟨g', r'⟩ : (0 : ℝ) < g ∧ (r : ℝ) + 1 ≤ g := ⟨by exact_mod_cast (by omega : 0 < g), by exact_mod_cast hr⟩
  have g1 : (g : ℝ) ≤ 32 := by exact_mod_cast hg
  have v : 1 / 32 ≤ 1 - (r : ℝ) / g := by rw [le_sub_comm, div_le_iff₀ g']; linarith
  have s2 : √(1 - (r : ℝ) / g) ^ 2 = 1 - r / g := sq_sqrt (by linarith)
  have s0 : 0 < √(1 - (r : ℝ) / g) := sqrt_pos.2 (by linarith)
  have near := smooth_near h hf h1 h2 s0 (by rwa [s2]) x
  rw [s2, sub_sub_cancel, show b.row.B ^ 2 * (r / g) / 2 = b.row.B ^ 2 * r / (2 * g) by field_simp] at near
  have Φ0 : 10 * n ≤ Φ := Nat.mul_le_mul_right _ m.1
  have Φ' : (0 : ℝ) < Φ := by exact_mod_cast (by omega : 0 < Φ)
  have d0 : 0 < 10 ^ 4 * g := by omega
  have s1 : 20 * s ≤ Φ := by
    have a : s * (10 ^ 4 * g) ≤ 500 * g * Φ := (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h.bnd.2 hr.le))
    exact Nat.le_of_mul_le_mul_right (c := 500 * g) (by nlinarith) (by omega)
  have s3 : (s : ℝ) ≤ b.row.B * (r / g) * Φ ∧ b.row.B * (r / g) * Φ ≤ s + 1 := by
    have e : b.row.B * (r / g) * Φ = ((b.bnd * r * Φ : ℕ) : ℝ) / (10 ^ 4 * g : ℕ) := by
      show (b.bnd : ℝ) / 10 ^ 4 * _ * _ = _; push_cast; field_simp; norm_num
    rw [e]; exact ⟨Nat.cast_div_le, (lt_div_succ (b.bnd * r * Φ) d0).trans_eq (Nat.cast_succ _)⟩
  have l := outward_length (smoothParts b g r n) (10 * Φ - s - 1 - n)
  set N := ⌈(Φ : ℕ) * |x|⌉₊
  have N1 : Φ * |x| ≤ N := Nat.le_ceil _
  have x1 := mul_le_mul_of_nonneg_left (le_abs_self x) Φ'.le; have x2 := mul_le_mul_of_nonneg_left (neg_abs_le x) Φ'.le
  have cc : ((10 * Φ - s - 1 - n : ℕ) : ℝ) = 10 * Φ - s - 1 - n := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have Nc : (N : ℝ) ≤ 10 * Φ - s - 1 - n := cc ▸ Nat.cast_le.2 (by omega)
  set z := Φ * (x - b.row.B * (r / g) + 10) - n
  have lo : (10 * Φ - s - 1 - n : ℝ) - N ≤ z := by simp only [z]; nlinarith
  have hi : z ≤ (10 * Φ - s - 1 - n : ℝ) + N + 1 := by simp only [z]; nlinarith
  have f1 := Nat.floor_le (show 0 ≤ z by linarith); have f2 := Nat.lt_floor_add_one z
  have j1 : 10 * Φ - s - 1 - n < ⌊z⌋₊ + N + 1 := by rw [← Nat.cast_lt (α := ℝ), cc]; push_cast; linarith
  refine le_steps c (j := min ⌊z⌋₊ (10 * Φ - s - 1 - n + N)) (by omega) (by omega) one
    (near.trans (add_le_add_left (smoothParts_spec h r0 hr hg hn s0 s2 (by omega) ⟨?_, ?_⟩) _))
  · rw [← Nat.cast_mul, sub_le_iff_le_add, div_le_iff₀' Φ']
    have := (Nat.cast_le (α := ℝ)).2 (min_le_left ⌊z⌋₊ (10 * Φ - s - 1 - n + N))
    rw [Nat.cast_add]; simp only [z] at *; linarith
  · rw [← Nat.cast_mul, le_sub_iff_add_le, le_div_iff₀' Φ']
    rcases min_cases ⌊z⌋₊ (10 * Φ - s - 1 - n + N) with e | e <;> rw [e.1] <;> push_cast [cc] <;> simp only [z] at * <;> linarith

/-- The parts of a cell, and the step function, for `r` of `g` summands. -/
def subOf (g n1 n2 n3 r : ℕ) : ℕ := cond (Nat.beq r 1) n1 (cond (Nat.beq r g) n3 n2)
def envOf (b : Base) (g r n : ℕ) : List ℕ := if r = g then outward (rawParts b n) (10 * (b.m * n) - b.bnd * r * (b.m * n) / (10 ^ 4 * g) - 1)
  else outward (smoothParts b g r n) (10 * (b.m * n) - b.bnd * r * (b.m * n) / (10 ^ 4 * g) - 1 - n)
theorem level_length (g r n : ℕ) (ks : List ℕ) : (level b g r n ks).length = ks.length := by
  simp only [level, force_eq]; cases Nat.beq r g <;> exact term_length ..
theorem level_spec (h : Shape b) {g r n : ℕ} (r0 : 0 < r) (hr : r ≤ g) (hg : g ≤ 32) (hn : 0 < n) (ks : List ℕ) {t : ℕ} (ht : t < ks.length) :
    (g.choose r : ℝ≥0∞) * ∫⁻ ξ, ENNReal.ofReal (steps (envOf b g r n) (b.m * n) (ks.getD t 0 / 80 + √(r / g) * |ξ|)) ^ r ∂γ1 ≤
      .ofReal ((level b g r n ks).getD t 0 / S ^ 2) := by
  have Φ : 10 ≤ b.m * n := by nlinarith [h.m_range.1]
  simp only [level, force_eq, envOf, binom_eq]
  split_ifs with e
  · subst e
    rw [Nat.beq_refl, cond_true, Nat.choose_self]; exact term_spec _ ks r0 hg r0 r0 Φ S_pos ht
  · rw [show Nat.beq r g = false from Bool.eq_false_iff.2 fun c => e (Nat.eq_of_beq_eq_true c), cond_false]
    exact term_spec _ ks (by omega) hg r0 r0 Φ ((Nat.choose_le_two_pow ..).trans (S_eq ▸ Nat.pow_le_pow_right two_pos (by omega))) ht
theorem addL_eq : ∀ (l l' : List ℕ), addL l l' = List.zipWith (· + ·) l l'
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, c :: l' => by rw [List.zipWith_cons_cons, ← addL_eq]; simp only [addL, force_eq]; rfl
theorem levels_eq (g n1 n2 n3 : ℕ) (ks : List ℕ) : ∀ r, (levels b g n1 n2 n3 ks r).length = ks.length ∧ ∀ t < ks.length,
    (levels b g n1 n2 n3 ks r).getD t 0 = ∑ i ∈ Icc 1 r, (level b g i (subOf g n1 n2 n3 i) ks).getD t 0
  | 0 => ⟨List.length_map _, fun t ht => by simp [levels, List.getD_eq_getElem?_getD, ht]⟩
  | r + 1 => by
    obtain ⟨a, c⟩ := levels_eq g n1 n2 n3 ks r
    have e : levels b g n1 n2 n3 ks (r + 1) = List.zipWith (· + ·) (level b g (r + 1) (subOf g n1 n2 n3 (r + 1)) ks) (levels b g n1 n2 n3 ks r) := by
      rw [← addL_eq]; simp only [levels, force_eq, forceL_eq]; rfl
    have l := level_length (b := b) g (r + 1) (subOf g n1 n2 n3 (r + 1)) ks
    refine ⟨by rw [e, List.length_zipWith, a, l, min_self], fun t ht => ?_⟩
    rw [sum_Icc_succ_top (by omega), ← c t ht, e, List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), add_comm]

theorem main_spec (h : Fit b R) {w J n g L : ℕ} {Ls : List (ℕ × ℕ)} (ok : mainOk b w J n Ls = true) (hm : (g, L) ∈ Ls) : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
    sharpL b.γ g b.row.B (rule b.row) ≤ .ofReal x ∧ sharpLD b.γ g b.row.B (rule b.row) (env h.toShape) ≤ .ofReal y ∧
    x + y + g / 2 ^ 54 + 1 / 2 ^ 53 + 1 / 2 ^ 100 ≤ L / 2 ^ 100 ∧ (L : ℝ) ≤ 2 ^ 100 := by
  simp only [mainOk, force_eq, forceL_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨n0, n1, off⟩, all⟩ := ok
  have p0 : 0 < b.row.p := by linarith [h.p_mem.1]
  have t := term_spec (g := 1) (r := 1) (p := 2) (C := 1) (Φ := b.m * n) (c := 10 * (b.m * n) - b.bnd * (b.m * n) / 10 ^ 4 - 1) (rawParts b n) [0]
    one_pos (by norm_num) one_pos two_pos (by nlinarith [h.toShape.m_range.1]) S_pos (t := 0) one_pos
  have hd (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl
  rw [← hd (term ..)] at t
  generalize (term ..).headD 0 = chi at t all
  have chi' : ∫ x, δf b.row.B (rule b.row) x ^ 2 ∂γ1 ≤ (chi * 2 ^ 72 : ℕ) / 2 ^ 200 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (memLp_dev h).integrable_sq.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (lintegral_mono fun x => ?_) ((by simpa using t : _ ≤ _).trans_eq ?_))
    · have e := (env h.toShape).le
      have := raw_steps h n0 n1 off (x := x) (y := Rf b.row.B b.row.p b.row.W x) (asm_Rf_mono p0 (fun θ => (e θ θ (by simp)).1) x)
        (asm_Rf_mono p0 (fun θ => (e θ θ (by simp)).2) x)
      rw [← ENNReal.ofReal_pow (steps_mem ..).1, ← sq_abs]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) this 2)
    · rw [S_cast]; congr 1; push_cast; field_simp; norm_num
  obtain ⟨x, y, e, a, c⟩ := mains_spec h (g := g) (fun i hi => squares_spec h w (squares_length (b := b) w J ▸ hi)) chi'
  have := all _ hm
  rw [e] at this
  simp only [Bool.and_eq_true, Nat.ble_eq, W_eq] at this
  refine ⟨_, _, by positivity, by positivity, a, c, ?_, by exact_mod_cast this.2⟩
  have := (Nat.cast_le (α := ℝ)).2 this.1
  rw [W_eq]; push_cast at this ⊢; linarith
end RoomLocal.Tables.Proof
