import AllLive.Witness.SharpTailsGrid
/-! # The ratios under the envelopes, cell by cell -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory MomentMatching
open MomentMatching.Proof (asm_Rf_mono asm_Rf_nonneg)

theorem getD_mono {D : List ℕ} (hD : D ∈ [env1, env2, env3]) : Monotone fun i => D.getD i (10 ^ 7) := by
  obtain ⟨len, h⟩ := sorted_ok D hD
  refine monotone_nat_of_le_succ fun i => ?_
  rcases lt_or_ge i 198 with c | c
  · exact h i c
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
theorem stepEnv_top {D : List ℕ} (hD : D ∈ [env1, env2, env3]) {x : ℝ} (h : 198 ≤ ⌈20 * x⌉₊) : stepEnv D x = 1 := by
  rw [stepEnv, List.getD_eq_default _ _ (by rw [(sorted_ok D hD).1]; exact h)]; norm_num
theorem le_stepEnv {D : List ℕ} (hD : D ∈ [env1, env2, env3]) {x : ℝ} {k : ℕ} (h : k ≤ ⌈20 * x⌉₊) :
    ((D.getD k (10 ^ 7) : ℕ) : ℝ) / 10 ^ 7 ≤ stepEnv D x :=
  div_le_div_of_nonneg_right (by exact_mod_cast getD_mono hD h) (by positivity)
theorem B_eq : stock3of5.B = 0.0715 := by simp [Row.B, stock3of5]; norm_num
theorem W_floor (y : ℝ) : stock3of5.W y = entZ (⌊20 * (y + 10)⌋ + 1) := by
  rw [← ext_eq]
  have a := Int.floor_le (20 * (y + 10)); have b := Int.lt_floor_add_one (20 * (y + 10))
  refine W_cell (by decide) ?_ ?_ <;> simp only [stock3of5] <;> push_cast <;> linarith
/-- Near a cell the rule takes one of three entries. -/
theorem W_near {θ y : ℝ} {i : ℤ} (h1 : (i : ℝ) ≤ 20 * (θ + 10)) (h2 : 20 * (θ + 10) < i + 1) (h : |y - θ| ≤ εθ) :
    ((vmin i : ℚ) : ℝ) ≤ stock3of5.W y ∧ stock3of5.W y ≤ (vmax i : ℚ) := by
  obtain ⟨a, b⟩ := abs_le.1 (h.trans εθ_le)
  have c : i - 1 ≤ ⌊20 * (y + 10)⌋ := Int.le_floor.2 (by push_cast; linarith)
  have d : ⌊20 * (y + 10)⌋ < i + 2 := Int.floor_lt.2 (by push_cast; linarith)
  rw [W_floor, Rat.cast_le, Rat.cast_le, vmin, vmax]
  rcases (by omega : ⌊20 * (y + 10)⌋ + 1 = i ∨ ⌊20 * (y + 10)⌋ + 1 = i + 1 ∨ ⌊20 * (y + 10)⌋ + 1 = i + 2) with e | e | e <;>
    rw [e] <;> simp
theorem entZ_nonneg (i : ℤ) : 0 ≤ entZ i := by unfold entZ; positivity
theorem rate_cast (hp : RateNear) : (0 : ℝ) < (plo : ℚ) ∧ ((plo : ℚ) : ℝ) ≤ stock3of5.p ∧ stock3of5.p ≤ (phi : ℚ) := by
  unfold plo phi; push_cast; refine ⟨by norm_num, ?_, ?_⟩ <;> linarith [hp.1, hp.2]
/-- The two ratios on the cell with the number `n`. -/
theorem raw_cell (hp : RateNear) {x : ℝ} {n : ℕ} (hn : n < 410) (h1 : (n : ℝ) - 5 ≤ 20 * (x - stock3of5.B + 10))
    (h2 : 20 * (x - stock3of5.B + 10) < n - 5 + 1) :
    ((vmin (n - 5) * (gs3.getD n 0).1 / S60 / phi : ℚ) : ℝ) ≤ Rf stock3of5.B stock3of5.p env0.ψm x ∧
      Rf stock3of5.B stock3of5.p env0.ψp x ≤ (vmax (n - 5) * (gs3.getD (n + 1) 0).2 / S60 / plo : ℚ) := by
  obtain ⟨pl, p1, p2⟩ := rate_cast hp
  have η := εθ_pos
  have a := W_near (θ := x - stock3of5.B) (y := x - stock3of5.B - εθ) (i := n - 5) (by push_cast; exact h1) (by push_cast; exact h2)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos η])
  have b := W_near (θ := x - stock3of5.B) (y := x - stock3of5.B + εθ) (i := n - 5) (by push_cast; exact h1) (by push_cast; exact h2)
    (by rw [add_sub_cancel_left, abs_of_pos η])
  have lo : ((vmin (n - 5) : ℚ) : ℝ) ≤ env0.ψm (x - stock3of5.B) := le_min a.1 b.1
  have hi : env0.ψp (x - stock3of5.B) ≤ (vmax (n - 5) : ℚ) := max_le a.2 b.2
  have g (k : ℕ) (hk : k < 412) := geoTab_encl S60_pos (a := -(41 / 4) * B0 + B0 ^ 2 / 2) (d := B0 / 20)
    (by norm_num [B0, abs_le]) (by norm_num [B0, abs_of_pos]) (t := 30) (by norm_num) hk
  have S0 : (0 : ℝ) < S60 := by exact_mod_cast S60_pos
  have B0' := B_nonneg stock3of5
  have g1 : ((gs3.getD n 0).1 : ℝ) / S60 ≤ Real.exp (stock3of5.B * x - stock3of5.B ^ 2 / 2) :=
    ((div_le_iff₀' S0).2 (g n (by omega)).1).trans (Real.exp_le_exp.2 (by push_cast; rw [B0_cast]; nlinarith))
  have g2 : Real.exp (stock3of5.B * x - stock3of5.B ^ 2 / 2) ≤ ((gs3.getD (n + 1) 0).2 : ℝ) / S60 :=
    (Real.exp_le_exp.2 (by push_cast; rw [B0_cast]; nlinarith)).trans ((le_div_iff₀' S0).2 (g (n + 1) (by omega)).2)
  have m0 := (env_m_mem (hm := plain0.window) (x - stock3of5.B)).1
  have E0 := (Real.exp_pos (stock3of5.B * x - stock3of5.B ^ 2 / 2)).le
  have v0 : (0 : ℝ) ≤ (vmax (n - 5) : ℚ) := (env_p_mem _).1.trans hi
  push_cast
  rw [mul_div_assoc, mul_div_assoc (_ : ℝ) _ (S60 : ℝ)]
  exact ⟨div_le_div₀ (mul_nonneg m0 E0) (mul_le_mul lo g1 (by positivity) m0) (pl.trans_le p1) p2,
    div_le_div₀ (mul_nonneg v0 (by positivity)) (mul_le_mul hi g2 E0 v0) pl p1⟩
/-- The number of the cell of `x`. -/
theorem cell_of {x : ℝ} (h1 : -10 ≤ x) (h2 : x ≤ 10.2) : ∃ n : ℕ, 3 ≤ n ∧ n < 408 ∧ (n : ℝ) - 5 ≤ 20 * (x - stock3of5.B + 10) ∧
    20 * (x - stock3of5.B + 10) < n - 5 + 1 := by
  have a := Int.floor_le (20 * (x - stock3of5.B + 10)); have b := Int.lt_floor_add_one (20 * (x - stock3of5.B + 10))
  have c : -2 ≤ ⌊20 * (x - stock3of5.B + 10)⌋ := Int.le_floor.2 (by rw [B_eq]; push_cast; linarith)
  have d : ⌊20 * (x - stock3of5.B + 10)⌋ < 403 := Int.floor_lt.2 (by rw [B_eq]; push_cast; linarith)
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊20 * (x - stock3of5.B + 10)⌋ + 5 by omega)
  have e' : ((⌊20 * (x - stock3of5.B + 10)⌋ : ℤ) : ℝ) = n - 5 := by
    have := congrArg (Int.cast : ℤ → ℝ) e; push_cast at this; linarith
  exact ⟨n, by omega, by omega, e' ▸ a, e' ▸ b⟩
theorem Rp_top (hp : RateNear) (x : ℝ) : Rf stock3of5.B stock3of5.p env0.ψp x ≤ 1.027 := by
  have η := εθ_le; have η0 := εθ_pos; have p := hp.1
  rcases le_total 10.2 x with a | a
  · have : env0.ψp (x - stock3of5.B) = 0 := by
      show max _ _ = _
      rw [W_top plain0.top plain0.m0 (by rw [B_eq]; linarith), W_top plain0.top plain0.m0 (by rw [B_eq]; linarith), max_self]
    rw [Rf, this]; norm_num
  rcases le_total x (-10) with b | b
  · have e : Real.exp (stock3of5.B * x - stock3of5.B ^ 2 / 2) ≤ 0.6 := by
      refine (Real.exp_le_exp.2 (show _ ≤ -(0.7 : ℝ) by rw [B_eq]; linarith)).trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (0.7 : ℝ)]
    rw [Rf, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul (env_p_mem (hm := plain0.window) (x - stock3of5.B)).2 e (Real.exp_pos _).le zero_le_one]
  obtain ⟨n, n3, n4, h1, h2⟩ := cell_of b a
  have t := List.all_eq_true.1 raw_ok.2 (n - 3) (List.mem_range.2 (by omega))
  simp only [Nat.sub_add_cancel n3, decide_eq_true_eq] at t
  refine (raw_cell hp (by omega) h1 h2).2.trans (((Rat.cast_le (K := ℝ)).2 t).trans_eq ?_)
  push_cast; norm_num
/-- A value between the two ratios deviates from 1 by 1 at most. -/
theorem dev_le_one (hp : RateNear) {x y : ℝ} (h1 : Rf stock3of5.B stock3of5.p env0.ψm x ≤ y)
    (h2 : y ≤ Rf stock3of5.B stock3of5.p env0.ψp x) : |y - 1| ≤ 1 := by
  have a := Rp_top hp x
  have b : 0 ≤ Rf stock3of5.B stock3of5.p env0.ψm x := asm_Rf_nonneg (by linarith [hp.1]) (fun x => (env_m_mem x).1) x
  rw [abs_le]; constructor <;> linarith
theorem raw_env (hp : RateNear) {x y : ℝ} (h1 : Rf stock3of5.B stock3of5.p env0.ψm x ≤ y)
    (h2 : y ≤ Rf stock3of5.B stock3of5.p env0.ψp x) : |y - 1| ≤ stepEnv env3 |x| := by
  have mem : env3 ∈ [env1, env2, env3] := by simp
  rcases le_or_gt 198 ⌈20 * |x|⌉₊ with c | c
  · rw [stepEnv_top mem c]; exact dev_le_one hp h1 h2
  have k := Nat.le_ceil (20 * |x|)
  have k' : (⌈20 * |x|⌉₊ : ℝ) ≤ 197 := by exact_mod_cast Nat.lt_succ_iff.1 c
  have x1 := le_abs_self x; have x2 := neg_abs_le x
  obtain ⟨n, -, -, e1, e2⟩ := cell_of (x := x) (by linarith) (by linarith)
  have f1 := e1; have f2 := e2
  rw [B_eq] at f1 f2
  have u : n < 204 + ⌈20 * |x|⌉₊ := by
    have : (n : ℝ) < 204 + ⌈20 * |x|⌉₊ := by linarith
    exact_mod_cast this
  have l : 202 < n + ⌈20 * |x|⌉₊ := by
    have : (202 : ℝ) < n + ⌈20 * |x|⌉₊ := by linarith
    exact_mod_cast this
  have t := List.all_eq_true.1 raw_ok.1 (n - 6) (List.mem_range.2 (by omega))
  simp only [show n - 6 + 1 + 5 = n by omega, decide_eq_true_eq, rawBounds] at t
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some] at t
  obtain ⟨r1, r2⟩ := raw_cell hp (n := n) (by omega) e1 e2
  have t' := (Rat.cast_le (K := ℝ)).2 t
  refine le_trans ?_ (le_stepEnv mem (k := need3 (n - 6 + 1)) (by unfold need3; omega))
  rw [Rat.cast_add, Rat.cast_max, Rat.cast_sub, Rat.cast_sub] at t'
  have z : (0 : ℝ) ≤ ((3 / 10 ^ 10 : ℚ) : ℝ) := by positivity
  have m1 := le_max_left (((vmax (n - 5) * (gs3.getD (n + 1) 0).2 / S60 / plo : ℚ) : ℝ) - (1 : ℚ))
    ((1 : ℚ) - ((vmin (n - 5) * (gs3.getD n 0).1 / S60 / phi : ℚ) : ℝ))
  have m2 := le_max_right (((vmax (n - 5) * (gs3.getD (n + 1) 0).2 / S60 / plo : ℚ) : ℝ) - (1 : ℚ))
    ((1 : ℚ) - ((vmin (n - 5) * (gs3.getD n 0).1 / S60 / phi : ℚ) : ℝ))
  have e : ((((env3.getD (need3 (n - 6 + 1)) (10 ^ 7) : ℕ) : ℚ) / 10 ^ 7 : ℚ) : ℝ) =
      ((env3.getD (need3 (n - 6 + 1)) (10 ^ 7) : ℕ) : ℝ) / 10 ^ 7 := by push_cast; rfl
  rw [← e, abs_le]; rw [Rat.cast_one] at *
  constructor <;> linarith
end AllLive.Witness
