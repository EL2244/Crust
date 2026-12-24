import CorrelatedParts.Proof.Tables.Curve
/-! # The bound `Ξ` from the checks -/
noncomputable section
namespace CorrelatedParts.Tables
open Classical Finset MeasureTheory Real MomentMatching RoomLocal.Tables.Proof
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open AllLive.Witness (W_cell W_mem measurable_W Dp_le Dm_le mills)
open MomentMatching.Proof (asm_Rf_mono)
attribute [local irreducible] S S1 W
variable {b : Base} {R : ℕ}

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

theorem main_spec (h : Fit b R) {w J n g L : ℕ} {Ls : List (ℕ × ℕ)} (ok : mainOk b w J n Ls = true) (hm : (g, L) ∈ Ls) : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
    sharpL b.row.γ g b.row.B (rule b.row) ≤ .ofReal x ∧ sharpLD b.row.γ g b.row.B (rule b.row) (env h.toShape) ≤ .ofReal y ∧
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
theorem data_ok (h : Fit b R) {g n1 n2 n3 k : ℕ} {ks : List ℕ} (g2 : 2 ≤ g) (hg : g ≤ 32) (h1 : 0 < n1) (h2 : 0 < n2) (h3 : 0 < n3) (h4 : n3 ≤ 100)
    (off : b.bnd * (b.m * n3) % 10 ^ 4 ≠ 0) (k0 : 40 ≤ k) (c : (k :: ks).IsChain (· < ·)) :
    XiOK g b.row.B (rule b.row) (env h.toShape) (data b R g n1 n2 n3 k ks) := by
  have g' : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have r0 : 0 < √(g : ℝ) := by positivity
  have p0 : 0 < b.row.p := by linarith [h.p_mem.1]
  have m := strictMono_nat_of_lt_succ (cut_lt k ks c)
  have o (θ : ℝ) : (env h.toShape).ψm θ ≤ (env h.toShape).ψp θ := min_le_max
  refine ⟨fun r x _ y _ a => ENNReal.ofReal_le_ofReal ?_, monotoneOn_const, fun r hr x => ?_, fun x => ENNReal.ofReal_le_ofReal (ratio_le h x), ?_,
    fun i j a => mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Nat.cast_lt.2 (m a)) (by norm_num)) r0,
    ((tendsto_natCast_atTop_atTop.comp m.tendsto_atTop).atTop_div_const (by norm_num)).const_mul_atTop r0⟩
  · unfold envOf; split_ifs <;> exact steps_mono _ _ _ a
  · obtain ⟨r1, r2⟩ := mem_Icc.1 hr
    have key {f : ℝ → ℝ} (hf : Measurable f) (a : ∀ θ, (env h.toShape).ψm θ ≤ f θ) (a' : ∀ θ, f θ ≤ (env h.toShape).ψp θ) :
        |∫ ξ, (Rf b.row.B b.row.p f (x + √(1 - (r : ℝ) / g) * ξ) - 1) ∂γ1| ≤ steps (envOf b g r (subOf g n1 n2 n3 r)) (b.m * subOf g n1 n2 n3 r) |x| := by
      unfold envOf
      split_ifs with e
      · subst e
        have : subOf r n1 n2 n3 r = n3 := by
          rw [subOf, show Nat.beq r 1 = false from Bool.eq_false_iff.2 fun c => by have := Nat.eq_of_beq_eq_true c; omega, Nat.beq_refl]; rfl
        rw [this, div_self g'.ne', sub_self, sqrt_zero, mul_right_comm, Nat.mul_div_mul_right _ _ r1]
        simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul]
        exact raw_steps h h3 h4 off (MomentMatching.Proof.asm_Rf_mono p0 a x) (MomentMatching.Proof.asm_Rf_mono p0 a' x)
      · exact smooth_steps h r1 (by omega) hg (by unfold subOf; cases Nat.beq r 1 <;> cases Nat.beq r g <;> assumption) hf a a' x
    exact ⟨ENNReal.ofReal_le_ofReal (key (env h.toShape).mp o fun _ => le_rfl), ENNReal.ofReal_le_ofReal (key (env h.toShape).mm (fun _ => le_rfl) o)⟩
  · have : (0 : ℝ) < cut k ks 0 := by rw [cut_zero]; exact_mod_cast (by omega : 0 < k)
    show 0 < √(g : ℝ) * _; positivity
theorem whole (h : Fit b R) {α g n1 n2 n3 k L x w J n : ℕ} {ks : List ℕ} {Ls : List (ℕ × ℕ)} (hm : mainOk b w J n Ls = true) (mem : (g, L) ∈ Ls)
    (ok : tailOk b R α g n1 n2 n3 k ks L x = true) : 2 ≤ α ∧ α ≤ 256 ∧ ∃ X, XiOK g b.row.B (rule b.row) (env h.toShape) X ∧
      sharpL b.row.γ g b.row.B (rule b.row) + sharpLD b.row.γ g b.row.B (rule b.row) (env h.toShape) / 2 ≤ 1 ∧
      Xi b.row.γ g εs α b.row.B (rule b.row) (env h.toShape) X ≤ .ofReal (x / 2 ^ 128) := by
  obtain ⟨u, v, u0, v0, hu, hv, uv, L1⟩ := main_spec h hm mem
  simp only [tailOk, tailRun, force_eq, forceL_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨⟨g2, hg, a2, ha, h1, h2, h3, h4, off, k0, c, -, d1⟩, fin⟩ := ok
  have S0 := S_real
  have g0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g1 : (g : ℝ) ≤ 32 := by exact_mod_cast hg
  have L2 : (L : ℝ) / 2 ^ 100 ≤ 1 := (div_le_one (by positivity)).2 L1
  refine ⟨a2, ha, _, data_ok h g2 hg h1 h2 h3 h4 off k0 c, ?_, ?_⟩
  · refine (add_le_add hu (ENNReal.half_le_self.trans hv)).trans ?_
    rw [← ENNReal.ofReal_add u0 v0]
    exact ENNReal.ofReal_le_one.2 (by linarith [show (0 : ℝ) ≤ g / 2 ^ 54 + 1 / 2 ^ 53 + 1 / 2 ^ 100 by positivity])
  set X := data b R g n1 n2 n3 k ks
  set ds := (levels b g n1 n2 n3 (k :: ks) g).map fun t => t / S + 1 + (S + (t / S + 1)) / 2 ^ 50 + 1 with hds
  have len : ds.length = ks.length + 1 := by rw [hds, List.length_map, (levels_eq ..).1]; rfl
  have hl := l1_le h hg
  have l0 : (0 : ℝ) ≤ g / 2 ^ 55 := by positivity
  have l1' : (g : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 50 := by rw [div_le_iff₀ (by positivity)]; linarith
  have dev (t : ℕ) (ht : t < ks.length + 1) : Dp g εs b.row.B (rule b.row) (env h.toShape) X (√g * ((k :: ks).getD t 0 / 80)) ≤ .ofReal (ds.getD t 0 / S) ∧
      Dm g εs b.row.B (rule b.row) (env h.toShape) X (√g * ((k :: ks).getD t 0 / 80)) ≤ .ofReal (ds.getD t 0 / S) := by
    have a := T1_le (R := R) (k := k) (ks := ks) (l := k :: ks) h.toShape g2 hg h1 h2 h3 ht
    have t' : t < (levels b g n1 n2 n3 (k :: ks) g).length := by rw [(levels_eq ..).1]; exact ht
    rw [List.getD_eq_getElem ds _ (by omega), List.getElem_map, ← List.getD_eq_getElem _ 0 t']
    generalize (levels b g n1 n2 n3 (k :: ks) g).getD t 0 = T at a
    have e1 := lt_div_succ T S_pos
    have e2 := lt_div_succ (S + (T / S + 1)) (c := 2 ^ 50) (by norm_num)
    generalize T / S + 1 = T' at *
    have r : ENNReal.ofReal (g / 2 ^ 55 + T / S ^ 2 + g / 2 ^ 55 * (T / S ^ 2)) ≤ .ofReal ((T' + (S + T') / 2 ^ 50 + 1 : ℕ) / S) := by
      refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ S0).2 ?_)
      have T0 : (0 : ℝ) ≤ T / S := by positivity
      rw [add_assoc T', Nat.cast_add T']
      rw [Nat.cast_add S, Nat.cast_pow, Nat.cast_ofNat] at e2
      have z : ((g : ℝ) / 2 ^ 55 + T / S ^ 2 + g / 2 ^ 55 * (T / S ^ 2)) * S = g / 2 ^ 55 * (S + T / S) + T / S := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_right l1' (add_nonneg S0.le T0)]
    exact ⟨(Dp_le l0 (by positivity) hl ((min_le_left ..).trans a)).trans r, (Dm_le l0 (by positivity) hl a).trans r⟩
  have hd : ds.headD S = ds.getD 0 0 := by cases e : ds <;> [simp [e] at len; rfl]
  rw [hd] at d1 fin
  have a0 : 0 < α := by omega
  have far (y : ℝ) : gg g εs α b.row.B (rule b.row) (env h.toShape) X y ≤ .ofReal ((((R ^ g / S ^ (g - 1) + 1 + (R ^ g / S ^ (g - 1) + 1) / 2 ^ 50 + 1) ^ α /
      S ^ (α - 1) + 1 + α * S : ℕ) : ℝ) / S) := by
    have R1 : (1 : ℝ) ≤ R / S := (one_le_div S0).2 (Nat.cast_le.2 h.top.2.1)
    have R2 : (0 : ℝ) ≤ (R / S) ^ g - 1 := sub_nonneg.2 (one_le_pow₀ R1)
    have t : T2 g X y ≤ .ofReal ((R / S) ^ g - 1) := by
      refine tsub_le_iff_right.2 ?_
      simp only [X, data, lintegral_const, measure_univ, mul_one]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add R2 zero_le_one, sub_add_cancel]
    refine (gg_far (by positivity) (Dp_le l0 R2 hl ((min_le_right ..).trans t))).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 := pow_div_le R (n := g) (by omega)
    generalize R ^ g / S ^ (g - 1) + 1 = U at *
    have e2 := lt_div_succ U (c := 2 ^ 50) (by norm_num)
    rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_cancel_right₀ _ S0.ne']
    refine add_le_add_left ((pow_le_pow_left₀ (by positivity) ?_ α).trans (pow_div_le _ a0)) _
    rw [le_div_iff₀ S0] at e1 ⊢
    rw [add_assoc U, Nat.cast_add U]
    rw [Nat.cast_pow, Nat.cast_ofNat] at e2
    linarith [mul_le_mul l1' e1 (by positivity) (by positivity)]
  have tails := pieces_spec (α := α) g2 (G := fun j => gg g εs α b.row.B (rule b.row) (env h.toShape) X (√g * (j / 80))) (fun _ => far _) ks ds.tail k k0 c
    (by rw [List.length_tail, len]; rfl) fun t ht => by
      have e : ds.tail.getD t 0 = ds.getD (t + 1) 0 := by cases ds <;> rfl
      have := dev (t + 1) (by omega)
      exact e ▸ (gg_psi (by positivity) this.1 this.2).trans (ENNReal.ofReal_le_ofReal (psi_spec _ a0))
  have d0 := (dev 0 (Nat.succ_pos _)).1
  generalize pieces .. = Q at tails fin
  generalize ds.getD 0 0 = d at *
  have e1 : 1 ≤ e1r εs ∧ e1r εs ≤ 1 + 1 / 2 ^ 100 := by
    unfold e1r εs; exact ⟨by rw [le_div_iff₀ (by norm_num)]; norm_num, by rw [div_le_iff₀ (by norm_num)]; norm_num⟩
  have s : √(e1r εs) ≤ 1 + 1 / 2 ^ 100 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have m1 : (ENNReal.ofReal (e1r εs) * sharpL b.row.γ g b.row.B (rule b.row) ^ 2 + ENNReal.ofReal (6.1 * εs)) ^ (1 / 2 : ℝ) ≤
      .ofReal ((1 + 1 / 2 ^ 100) * u + 1 / 2 ^ 53) := by
    have : ENNReal.ofReal (e1r εs) * sharpL b.row.γ g b.row.B (rule b.row) ^ 2 + ENNReal.ofReal (6.1 * εs) ≤ .ofReal (((1 + 1 / 2 ^ 100) * u + 1 / 2 ^ 53) ^ 2) := by
      refine (add_le_add_left (mul_le_mul' (ENNReal.ofReal_le_ofReal e1.2) (pow_le_pow_left' hu 2)) _).trans ?_
      rw [← ENNReal.ofReal_pow u0, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by unfold εs; positivity)]
      have : 6.1 * εs ≤ (1 / 2 ^ 53) ^ 2 := by unfold εs; norm_num
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg u])
    refine (ENNReal.rpow_le_rpow this (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have m2 : l1 g εs b.row.B (rule b.row) (env h.toShape) - 1 ≤ .ofReal (g / 2 ^ 55) := tsub_le_iff_left.2 (hl.trans_eq (by
    rw [ENNReal.ofReal_add zero_le_one l0, ENNReal.ofReal_one]))
  have m3 : ENNReal.ofReal α * Dp g εs b.row.B (rule b.row) (env h.toShape) X (X.y 0) ≤ .ofReal (α * (d / S)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), show X.y 0 = √g * (k / 80) by simp only [X, data, cut_zero]]; exact mul_le_mul_right d0 _
  have m4 : expE (ENNReal.ofReal α * Dp g εs b.row.B (rule b.row) (env h.toShape) X (X.y 0)) ≤
      .ofReal (((S + d + d * d / S + 1) ^ α / S ^ (α - 1) + 1 : ℕ) / S) := by
    rw [expE, if_neg (ne_top_of_le_ne_top ENNReal.ofReal_ne_top m3)]
    refine ENNReal.ofReal_le_ofReal ((exp_le_exp.2 (ENNReal.toReal_le_of_le_ofReal (by positivity) m3)).trans (le_trans ?_ (pow_div_le _ a0)))
    rw [exp_nat_mul]
    refine pow_le_pow_left₀ (exp_pos _).le ((exp_small (by rw [abs_of_nonneg (by positivity)]; exact (div_le_one S0).2 (Nat.cast_le.2 d1))).trans ?_) α
    have := lt_div_succ (d * d) S_pos
    rw [le_div_iff₀ S0, add_assoc (S + d), Nat.cast_add (S + d), show (1 + (d : ℝ) / S + (d / S) ^ 2) * S = S + d + d * d / S by field_simp]
    push_cast at this ⊢; linarith
  generalize (S + d + d * d / S + 1) ^ α / S ^ (α - 1) + 1 = E at m4 fin
  unfold Xi
  calc _ ≤ ENNReal.ofReal (α ^ 2 / 2) * .ofReal (E / S) * (.ofReal ((1 + 1 / 2 ^ 100) * u + 1 / 2 ^ 53) +
        .ofReal (1 + 1 / 2 ^ 100) * (.ofReal v + .ofReal 2 * .ofReal (g / 2 ^ 55))) ^ 2 +
        .ofReal 4 * .ofReal g * .ofReal (1 + 1 / 2 ^ 100) * .ofReal (Q / (2 ^ 512 * S)) := by
        rw [ENNReal.ofReal_ofNat 2, ENNReal.ofReal_ofNat 4, ENNReal.ofReal_natCast g]
        exact add_le_add (mul_le_mul' (mul_le_mul_right m4 _) (pow_le_pow_left' (add_le_add m1 (mul_le_mul'
          (ENNReal.ofReal_le_ofReal s) (add_le_add hv (mul_le_mul_right m2 _)))) 2)) (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal e1.2)) tails)
    _ ≤ _ := by
      simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_pow]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 fin) (by positivity)))
      have f1 := lt_div_succ (α ^ 2 * E * L ^ 2) (c := 2 * 2 ^ 136) (by norm_num)
      have f2 := lt_div_succ (4 * g * Q * (2 ^ 100 + 1)) (c := 2 ^ 548) (by positivity)
      rw [Nat.cast_add, add_div]
      refine add_le_add (le_trans ?_ (div_le_div_of_nonneg_right f1 (by positivity))) (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right f2 (by positivity)))
      · have : (1 + 1 / 2 ^ 100) * u + 1 / 2 ^ 53 + (1 + 1 / 2 ^ 100) * (v + 2 * (g / 2 ^ 55)) ≤ L / 2 ^ 100 := by nlinarith
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 2) (by positivity)).trans_eq ?_
        rw [S_cast]; push_cast; ring
      · rw [S_cast, show (548 : ℕ) = 512 + 36 from rfl, pow_add, Nat.cast_mul (2 ^ 512), Nat.cast_pow 2 512, Nat.cast_ofNat]
        generalize (2 : ℝ) ^ 512 = z
        push_cast; ring
end CorrelatedParts.Tables
