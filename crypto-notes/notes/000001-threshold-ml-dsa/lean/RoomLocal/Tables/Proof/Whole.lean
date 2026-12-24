import RoomLocal.Tables.Proof.Level
import AllLive.Witness.SharpSum
/-! # The bound `Ξ` from the checks -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open AllLive.Witness (Dp_le Dm_le mills)
attribute [local irreducible] S S1 W
variable {b : Base} {R : ℕ}

theorem exp_small {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le h)).2]
/-- `Ψ(1 + a)` at a natural order. -/
def Ψ (n : ℕ) (a : ℝ) : ℝ := (1 + a) ^ n - 1 - n * a
theorem Ψ_le {a d : ℝ} (h1 : -1 ≤ a) (h2 : |a| ≤ d) : ∀ n, 0 ≤ Ψ n a ∧ Ψ n a ≤ Ψ n d
  | 0 => by simp [Ψ]
  | n + 1 => by
    have e (x : ℝ) : Ψ (n + 1) x = (1 + x) * Ψ n x + n * x ^ 2 := by simp only [Ψ]; push_cast; ring
    obtain ⟨i1, i2⟩ := Ψ_le h1 h2 n
    have s : a ^ 2 ≤ d ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    rw [e, e]
    exact ⟨add_nonneg (mul_nonneg (by linarith) i1) (by positivity),
      add_le_add (mul_le_mul (by linarith [le_abs_self a]) i2 i1 (by linarith [abs_nonneg a])) (by gcongr)⟩
section
variable {g n : ℕ} {ε B η : ℝ} {ψ : Rule} {E : Env ψ.ψ η} {X : XiData} {y d : ℝ}
theorem PsiE_up {x : ℝ≥0∞} (hx : x ≠ ⊤) : PsiE n (1 + x) = .ofReal (Ψ n x.toReal) := by
  rw [PsiE, if_neg (by simpa), ENNReal.toReal_add ENNReal.one_ne_top hx, ENNReal.toReal_one, rpow_natCast, add_sub_cancel_left, Ψ]
theorem PsiE_down {x : ℝ≥0∞} (hx : x ≤ 1) : PsiE n (1 - x) = .ofReal (Ψ n (-x.toReal)) := by
  rw [PsiE, if_neg (by simp), ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_one, rpow_natCast, Ψ]; congr 1; ring
theorem gg_psi (d0 : 0 ≤ d) (hp : Dp g ε B ψ E X y ≤ .ofReal d) (hm : Dm g ε B ψ E X y ≤ .ofReal d) : gg g ε n B ψ E X y ≤ .ofReal (Ψ n d) := by
  have one : Dm g ε B ψ E X y ≤ 1 := min_le_left ..
  rw [gg, PsiE_up (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp), PsiE_down one]
  refine max_le (ENNReal.ofReal_le_ofReal (Ψ_le (by linarith [ENNReal.toReal_nonneg (a := Dp g ε B ψ E X y)]) ?_ n).2)
    (ENNReal.ofReal_le_ofReal (Ψ_le (neg_le_neg (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top one)) ?_ n).2)
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_le_of_le_ofReal d0 hp
  · rw [abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_le_of_le_ofReal d0 hm
theorem gg_far (d0 : 0 ≤ d) (hp : Dp g ε B ψ E X y ≤ .ofReal d) : gg g ε n B ψ E X y ≤ .ofReal ((1 + d) ^ n + n) := by
  have one : Dm g ε B ψ E X y ≤ 1 := min_le_left ..
  have e1 : (Dm g ε B ψ E X y).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top one
  have e0 := ENNReal.toReal_nonneg (a := Dm g ε B ψ E X y)
  have a0 := ENNReal.toReal_nonneg (a := Dp g ε B ψ E X y)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [gg, PsiE_up (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp), PsiE_down one]
  refine max_le (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_) <;> unfold Ψ
  · have := pow_le_pow_left₀ (by linarith) (add_le_add_right (ENNReal.toReal_le_of_le_ofReal d0 hp) 1) n
    nlinarith
  · have := pow_le_one₀ (n := n) (show 0 ≤ 1 + -(Dm g ε B ψ E X y).toReal by linarith) (by linarith)
    have := pow_pos (show 0 < 1 + d by linarith) n
    nlinarith
end
theorem pow_div_le (x : ℕ) {n : ℕ} (hn : 0 < n) : ((x : ℝ) / S) ^ n ≤ (x ^ n / S ^ (n - 1) + 1 : ℕ) / S := by
  have S0 := S_real
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lt_div_succ _ (pow_pos S_pos _)) S0.le)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one]; push_cast; rw [div_pow, pow_succ (S : ℝ)]; field_simp
theorem psi_spec (d : ℕ) {n : ℕ} (hn : 0 < n) : Ψ n (d / S) ≤ psi n d / S := by
  have S0 := S_real
  refine le_trans ?_ (div_le_div_of_nonneg_right (lt_div_succ _ (pow_pos S_pos _)) S0.le)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (sub_cast _ _) (Nat.cast_nonneg _)) S0.le)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, Ψ, show 1 + (d : ℝ) / S = (S + d) / S by field_simp]; push_cast; rw [div_pow, pow_succ (S : ℝ)]; field_simp; ring
theorem tailAt_spec {g k : ℕ} (g0 : 0 < g) (k0 : 0 < k) : 0.4 * exp (-(√g * (k / 80)) ^ 2 / 2) / (√g * (k / 80)) ≤ tailAt g k / 2 ^ 512 := by
  simp only [tailAt, force_eq, maxN_eq]
  have u := le_negHi (g * k ^ 2) (d := 12800 * 256) (by norm_num)
  have s : ((max 1 (sqrtLo (g * 2 ^ 64)) : ℕ) : ℝ) ≤ √g * 2 ^ 32 := by
    have : max 1 (sqrtLo (g * 2 ^ 64)) ^ 2 ≤ g * 2 ^ 64 := by
      rcases max_cases 1 (sqrtLo (g * 2 ^ 64)) with e | e <;> rw [e.1]
      exacts [by omega, sqrtLo_le _]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg g)]; exact_mod_cast this
  have s0 : 0 < max 1 (sqrtLo (g * 2 ^ 64)) := lt_max_of_lt_left one_pos
  generalize max 1 _ = a at *
  generalize negHi .. = v at *
  have ⟨g', k', a'⟩ : (0 : ℝ) < g ∧ (0 : ℝ) < k ∧ (0 : ℝ) < a := ⟨by exact_mod_cast g0, by exact_mod_cast k0, by exact_mod_cast s0⟩
  have e : exp (-(√g * (k / 80)) ^ 2 / 2) * 2 ^ 512 ≤ (v ^ 256 * 2 ^ 512 / S ^ 256 + 1 : ℕ) := by
    refine le_trans ?_ (lt_div_succ _ (pow_pos S_pos _))
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, mul_div_right_comm, ← div_pow, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (pow_le_pow_left₀ (exp_pos _).le ((le_div_iff₀' S_real).2 (S_cast ▸ u)) 256)) (by positivity)
    rw [← exp_nat_mul, mul_pow, sq_sqrt g'.le]; congr 1; push_cast; ring
  generalize v ^ 256 * 2 ^ 512 / S ^ 256 + 1 = w at *
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (lt_div_succ _ (Nat.mul_pos s0 k0))
  generalize (2 : ℝ) ^ 512 = z at *
  have r : 0 < √(g : ℝ) := by positivity
  push_cast
  calc _ = exp (-(√g * (k / 80)) ^ 2 / 2) * z * 32 * 2 ^ 32 / (√g * 2 ^ 32 * k) := by field_simp; ring
    _ ≤ _ := by rw [show (4294967296 : ℝ) = 2 ^ 32 by norm_num]; gcongr
theorem far_sum {g k : ℕ} (g0 : 2 ≤ g) (k0 : 40 ≤ k) : ∑' j : ℕ, γ1 (Set.Ioi (√g * ((k + 80 * j : ℕ) / 80))) ≤ .ofReal (2 * (tailAt g k / 2 ^ 512)) := by
  have ⟨g', k'⟩ : (2 : ℝ) ≤ g ∧ (40 : ℝ) ≤ k := ⟨by exact_mod_cast g0, by exact_mod_cast k0⟩
  have r : 0 < √(g : ℝ) := by positivity
  have half : exp (-1) ≤ 1 / 2 := by rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith [exp_one_gt_d9]
  have t := tailAt_spec (g := g) (k := k) (by omega) (by omega)
  generalize (tailAt g k : ℝ) / 2 ^ 512 = τ at t ⊢
  have τ0 : 0 ≤ τ := le_trans (by positivity) t
  rw [mul_comm, ← tsum_geometric_two, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_left _)]
  refine ENNReal.tsum_le_tsum fun j => (mills (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right t (by positivity))))
  have j0 : (0 : ℝ) ≤ j := by positivity
  have e : exp (-(√g * (((k + 80 * j : ℕ) : ℝ) / 80)) ^ 2 / 2) ≤ exp (-(√g * (k / 80)) ^ 2 / 2) * (1 / 2) ^ j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le half j) (exp_pos _).le)
    rw [← exp_nat_mul, ← exp_add, mul_pow, mul_pow, sq_sqrt (by linarith)]; refine exp_le_exp.2 ?_; push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ g by linarith) (sq_nonneg (j : ℝ)), mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ g * k by nlinarith) j0]
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (mul_le_mul_of_nonneg_left (by push_cast; linarith) r.le)
/-- The listed cuts, and then steps of 80. -/
def cut : ℕ → List ℕ → ℕ → ℕ
  | k, [], i => k + 80 * i
  | k, _ :: _, 0 => k
  | _, k' :: ks, i + 1 => cut k' ks i
theorem cut_zero (k : ℕ) (ks : List ℕ) : cut k ks 0 = k := by cases ks <;> rfl
theorem cut_lt : ∀ (k : ℕ) (ks : List ℕ), (k :: ks).IsChain (· < ·) → ∀ i, cut k ks i < cut k ks (i + 1)
  | _, [], _, _ => by simp [cut]
  | k, k' :: ks, h, 0 => by rw [cut, cut, cut_zero]; exact (List.isChain_cons_cons.1 h).1
  | _, k' :: ks, h, i + 1 => cut_lt k' ks (List.isChain_cons_cons.1 h).2 i
theorem pieces_spec {α g far : ℕ} (g0 : 2 ≤ g) {G : ℕ → ℝ≥0∞} (hf : ∀ k, G k ≤ .ofReal (far / S)) : ∀ (ks ds : List ℕ) (k : ℕ), 40 ≤ k → (k :: ks).IsChain (· < ·) →
    ds.length = ks.length → (∀ t < ks.length, G (ks.getD t 0) ≤ .ofReal (psi α (ds.getD t 0) / S)) →
    ∑' i, γ1 (Set.Ioi (√g * (cut k ks i / 80))) * G (cut k ks (i + 1)) ≤ .ofReal (pieces α g far ks ds k / (2 ^ 512 * S))
  | [], _, k, k0, _, _, _ => by
    refine (ENNReal.tsum_le_tsum fun i => mul_le_mul_right (hf _) _).trans ?_
    rw [ENNReal.tsum_mul_right]
    simp only [cut]
    refine (mul_le_mul_left (far_sum g0 k0) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc 2, div_mul_div_comm]
    exact congrArg (fun x => ENNReal.ofReal (x / _)) (by simp only [pieces]; push_cast; rfl)
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | k' :: ks, d :: ds, k, k0, c, l, h => by
    have c' := List.isChain_cons_cons.1 c
    have ih := pieces_spec g0 hf ks ds k' (by omega) c'.2 (by simpa using l) fun t ht => h (t + 1) (by simpa using ht)
    have e : pieces α g far (k' :: ks) (d :: ds) k = tailAt g k * min far (psi α d) + pieces α g far ks ds k' := by rw [← minN_eq]; rfl
    have one : G k' ≤ .ofReal ((min far (psi α d) : ℕ) / S) := by
      rcases min_cases far (psi α d) with a | a <;> rw [a.1]
      exacts [hf _, h 0 (Nat.succ_pos _)]
    have k1 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have g1 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    rw [tsum_eq_zero_add' ENNReal.summable, e, Nat.cast_add, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ih
    rw [cut, cut, cut_zero, Nat.cast_mul, ← div_mul_div_comm, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' ((mills (by positivity)).trans (ENNReal.ofReal_le_ofReal (tailAt_spec (by omega) (by omega)))) one

def data (b : Base) (R g n1 n2 n3 k : ℕ) (ks : List ℕ) : XiData where
  Dbar r z := .ofReal (steps (envOf b g r (subOf g n1 n2 n3 r)) (b.m * subOf g n1 n2 n3 r) z)
  Rbar _ := .ofReal (R / S)
  y i := √g * (cut k ks i / 80)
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
theorem T1_le (h : Shape b) {g n1 n2 n3 k t : ℕ} {ks l : List ℕ} (g2 : 2 ≤ g) (hg : g ≤ 32) (h1 : 0 < n1) (h2 : 0 < n2) (h3 : 0 < n3) (ht : t < l.length) :
    T1 g (data b R g n1 n2 n3 k ks) (√g * (l.getD t 0 / 80)) ≤ .ofReal ((levels b g n1 n2 n3 l g).getD t 0 / S ^ 2) := by
  have r0 : √(g : ℝ) ≠ 0 := by have : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
                               positivity
  rw [(levels_eq g n1 n2 n3 l g).2 t ht, Nat.cast_sum, sum_div, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, T1, mul_div_cancel_left₀ _ r0]
  exact sum_le_sum fun r hr => level_spec h (mem_Icc.1 hr).1 (mem_Icc.1 hr).2 hg
    (by unfold subOf; cases Nat.beq r 1 <;> cases Nat.beq r g <;> assumption) l ht

theorem whole (h : Fit b R) {α g n1 n2 n3 k L x w J n : ℕ} {ks : List ℕ} {Ls : List (ℕ × ℕ)} (hm : mainOk b w J n Ls = true) (mem : (g, L) ∈ Ls)
    (ok : tailOk b R α g n1 n2 n3 k ks L x = true) : 2 ≤ α ∧ α ≤ 256 ∧ ∃ X, XiOK g b.row.B (rule b.row) (env h.toShape) X ∧
      sharpL b.γ g b.row.B (rule b.row) + sharpLD b.γ g b.row.B (rule b.row) (env h.toShape) / 2 ≤ 1 ∧
      Xi b.γ g εs α b.row.B (rule b.row) (env h.toShape) X ≤ .ofReal (x / 2 ^ 128) := by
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
  have m1 : (ENNReal.ofReal (e1r εs) * sharpL b.γ g b.row.B (rule b.row) ^ 2 + ENNReal.ofReal (6.1 * εs)) ^ (1 / 2 : ℝ) ≤
      .ofReal ((1 + 1 / 2 ^ 100) * u + 1 / 2 ^ 53) := by
    have : ENNReal.ofReal (e1r εs) * sharpL b.γ g b.row.B (rule b.row) ^ 2 + ENNReal.ofReal (6.1 * εs) ≤ .ofReal (((1 + 1 / 2 ^ 100) * u + 1 / 2 ^ 53) ^ 2) := by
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
end RoomLocal.Tables.Proof
