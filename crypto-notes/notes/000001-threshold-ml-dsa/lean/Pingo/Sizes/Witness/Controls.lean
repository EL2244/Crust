import Pingo.Sizes.Main
/-! # The hidden sum: a witness and controls

The row with a centre meets the premises with three kinds of groups, and so does a key with four hidden pieces. No other variance and no other centre meets the claim at
any factor. Narrower noises leave the hidden sum too narrow, and the claim on sums fails for narrow draws. -/
noncomputable section
namespace Pingo.Sizes.Witness
open Classical Finset Common Common.Gauss Pingo.Sizes.Proof
open scoped ENNReal

/-- The row 9 of 17. -/
def centred : Row := ramp 9 17 8 11.37 [(3, 137.1), (7, 120.8)] (some 100) 1 120 1511

/-- **The premises are met** in both parts of the row 9 of 17, with groups of 3 and of 7 among nine parties and a centre. -/
theorem met : centred ∈ rows ∧ ∀ h ∈ [hard.1, hard.2], (centred.key h).Ok ∧ (centred.key h).X = 9 ∧ (centred.key h).g = 9 ∧
    (centred.key h).listed = {0, 3, 7} := by
  have m : centred ∈ rows := by simp [centred, rows]
  obtain ⟨a, b, -⟩ := rowsHold _ m
  have l : ∀ h, (centred.key h).listed = {0, 3, 7} := fun h => by rw [listed_eq]; decide
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨m, ⟨a, rfl, rfl, l _⟩, b, rfl, rfl, l _⟩

/-- Four hidden pieces, each held by three of four parties, with groups of one and of two and a centre. -/
def four : Key := ⟨4, 3, {1, 2}, 1000, fun _ => 1000, some 1000⟩

/-- **Several pieces, several sizes and a centre** meet the premises together. -/
theorem met_four : four.Ok ∧ four.pieces = 4 ∧ four.listed = {0, 1, 2} ∧ four.spread = 4000 / 17 := by
  have l : four.listed = {0, 1, 2} := by decide
  refine ⟨⟨by decide, fun s hs => ?_, by norm_num [four], (theta_small ?_).trans (by norm_num), fun w e => ?_⟩, by decide, l, ?_⟩
  · have : s = 1 ∨ s = 2 := by simpa [four] using hs
    rcases this with rfl | rfl <;> norm_num [four]
  · rw [Key.least, l]; norm_num [four, Key.var, Nat.choose]
  · obtain rfl : 1000 = w := Option.some.inj e
    exact ⟨by norm_num, (theta_small (by norm_num)).trans (by norm_num)⟩
  · rw [Key.spread, l]; norm_num [four, Key.var, Key.pieces, Nat.choose]

theorem flat {α β γ C : ℝ} (h : ∀ x : ℤ, |α * x ^ 2 + β * x + γ| ≤ C) : α = 0 ∧ β = 0 := by
  have key : ∀ a D : ℝ, (∀ n : ℕ, |a| * n ≤ D) → a = 0 := fun a D k => by
    by_contra ne
    obtain ⟨n, hn⟩ := exists_nat_gt (D / |a|)
    rw [div_lt_iff₀ (abs_pos.2 ne)] at hn
    linarith [k n]
  have h0 := abs_le.1 (h 0)
  refine ⟨key α (2 * C) fun n => ?_, key β C fun n => ?_⟩ <;> have h1 := abs_le.1 (h n) <;> have h2 := abs_le.1 (h (-n)) <;>
    push_cast at h0 h1 h2
  · have : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    refine (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (sq_nonneg (n : ℝ)), ← abs_mul, abs_le]
    constructor <;> nlinarith
  · rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_le]
    constructor <;> nlinarith

theorem gauss_pinned {a b u u' x : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Within x (gauss √a u) (gauss √b u')) : a = b ∧ u = u' := by
  have one : ∀ {a b u u' : ℝ}, 0 < a → 0 < b → RatioLe (.ofReal (Real.exp x)) (gauss √a u) (gauss √b u') → ∀ z : ℤ,
      (z - u') ^ 2 / (2 * b) - (z - u) ^ 2 / (2 * a) ≤ x + Real.log (Gauss.theta √a u) - Real.log (Gauss.theta √b u') :=
    fun {a b u u'} ha hb k z => by
      have s := (Real.sqrt_pos.2 ha).ne'; have s' := (Real.sqrt_pos.2 hb).ne'
      have := k.apply_toReal_le (Real.exp_pos _).le z
      rw [gauss_apply_real s, gauss_apply_real s', rho, rho, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at this
      have t := theta_pos' s u; have t' := theta_pos' s' u'
      have := Real.log_le_log (by positivity) this
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) t.ne', Real.log_div (by positivity) t'.ne',
        Real.log_exp, Real.log_exp, Real.log_exp, neg_div, neg_div] at this
      linarith
  obtain ⟨e1, e2⟩ := flat (α := 1 / (2 * b) - 1 / (2 * a)) (β := u / a - u' / b) (γ := u' ^ 2 / (2 * b) - u ^ 2 / (2 * a))
    (C := |x| + |Real.log (Gauss.theta √a u) - Real.log (Gauss.theta √b u')|) fun z => by
      have h1 := one ha hb h.1 z; have h2 := one hb ha h.2 z
      have e : (1 / (2 * b) - 1 / (2 * a)) * z ^ 2 + (u / a - u' / b) * z + (u' ^ 2 / (2 * b) - u ^ 2 / (2 * a)) =
          (z - u') ^ 2 / (2 * b) - (z - u) ^ 2 / (2 * a) := by field_simp; ring
      have := le_abs_self x
      have := le_abs_self (Real.log (Gauss.theta √a u) - Real.log (Gauss.theta √b u'))
      have := neg_abs_le (Real.log (Gauss.theta √a u) - Real.log (Gauss.theta √b u'))
      rw [e, abs_le]; constructor <;> linarith
  obtain rfl : a = b := by field_simp at e1; linarith
  exact ⟨rfl, by field_simp at e2; linarith⟩

theorem spread_pos {K : Key} (ok : K.Ok) : 0 < K.spread := by
  have := ok.piece
  have : (0 : ℝ) < K.pieces := Nat.cast_pos.2 (pieces_pos ok)
  refine inv_pos.2 (add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun s hs => ?_))
  have := var_pos ok hs
  positivity

/-- **The claim pins `ϱ²` and `m(y)`.** Another positive variance or another centre fails at each factor. -/
theorem pinned {K : Key} (ok : K.Ok) {x a : ℝ} {c : (K.Group → ℤ) → ℝ} (ha : 0 < a) (h : Within x K.joint (K.beside a c)) :
    a = K.spread ∧ c = K.mid := by
  have two := h.symm.trans (hiddenSum K ok)
  have mass : ∀ a c y S, K.beside a c (y, S) = (K.joint.map Prod.fst) y * gauss √a (c y) S := fun a c y S => by
    have : K.beside a c = (K.joint.map Prod.fst).bind fun y => (gauss √a (c y)).bind fun z => .pure (y, z) :=
      by rw [PMF.bind_map]; rfl
    rw [this, PMF.bind_apply, tsum_eq_single y fun y' ne => by simp [PMF.pure_apply, ne.symm]]
    rw [PMF.bind_apply, tsum_eq_single S fun z hz => by simp [PMF.pure_apply, hz.symm]]; simp
  have one : ∀ y, a = K.spread ∧ c y = K.mid y := fun y => by
    have pos : (K.joint.map Prod.fst) y ≠ 0 := by
      have e : K.joint = jointOf (fun (G : K.Group) (V : K.Piece) => G.1 ⊆ V.1) K.v K.noise := by
        unfold Key.joint jointOf; congr!
      have g : ∀ {v : ℝ}, 0 < v → ∀ z, gauss √v 0 z ≠ 0 := fun hv z => (gauss_pos (Real.sqrt_pos.2 hv).ne' 0 z).ne'
      rw [e, jointOf_eq, ← PMF.mem_support_iff]
      refine (PMF.mem_support_map_iff _ _ _).2 ⟨(y, 0), (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_,
        (PMF.mem_support_bind_iff _ _ _).2 ⟨y, (noises ok).2.support_subset ?_, by simp⟩⟩, rfl⟩ <;>
        rw [PMF.mem_support_iff, indep_apply, prod_ne_zero_iff]
      · exact fun _ _ => g ok.piece _
      · exact fun G _ => g (var_pos ok G.2) _
    have cancel : ∀ {k p q : ℝ≥0∞}, (K.joint.map Prod.fst) y * p ≤ k * ((K.joint.map Prod.fst) y * q) → p ≤ k * q := fun k => by
      rwa [mul_left_comm, ENNReal.mul_le_mul_iff_right pos (PMF.apply_ne_top _ _)] at k
    exact gauss_pinned ha (spread_pos ok)
      ⟨fun S => cancel (by simpa only [mass] using two.1 (y, S)), fun S => cancel (by simpa only [mass] using two.2 (y, S))⟩
  exact ⟨(one 0).1, funext fun y => (one y).2⟩

/-- **The centre counts.** In the first part of the row 9 of 17, the variance that leaves the centre out fails at each factor and each centre. -/
theorem centre_counts (x : ℝ) (c) : ¬ Within x (centred.key hard.1).joint
    ((centred.key hard.1).beside ({ centred with centre := none }.key hard.1).spread c) := fun h => by
  have ne : spreadQ { centred with centre := none } hard.1 1 1 ≠ spreadQ centred hard.1 1 1 ∧
      0 < spreadQ { centred with centre := none } hard.1 1 1 := by decide +kernel
  have := (pinned (met.2 _ (by simp)).1 (by rw [spread_eq]; exact_mod_cast ne.2) h).1
  rw [spread_eq, spread_eq] at this
  exact ne.1 (by exact_mod_cast this)

/-- The numbers with the variances of the noises 1% smaller, or those of the pieces where no estimate stands. -/
def thin (K : Key) : Key :=
  if K.listed = ∅ then { K with v := 0.99 * K.v } else { K with w := fun s => 0.99 * K.w s, centre := K.centre.map (0.99 * ·) }

/-- **Narrower noises.** On each row they leave `ϱ² < ρ²` in both parts. -/
theorem narrower : ∀ r ∈ rows, ∀ h ∈ [hard.1, hard.2], (thin (r.key h)).spread < h := by
  have k : ∀ r ∈ rows, ∀ h ∈ [hard.1, hard.2], (if listedQ r = ∅ then spreadQ r h 1 0.99 else spreadQ r h 0.99 1) < h := by
    decide +kernel
  intro r hr h hh
  refine lt_of_eq_of_lt ?_ ((Rat.cast_lt (K := ℝ)).2 (k r hr h hh))
  unfold thin
  rw [listed_eq]
  split_ifs with e
  · have l : ({ r.key h with v := 0.99 * (r.key h).v } : Key).listed = ∅ := (listed_eq r h).trans e
    simp only [Key.spread, spreadQ, l, e, sum_empty, Key.pieces]; simp [Row.key]
  · have l : ({ r.key h with w := fun s => 0.99 * (r.key h).w s, centre := (r.key h).centre.map (0.99 * ·) } : Key).listed =
        listedQ r := by rw [← listed_eq r h]; simp [Key.listed]
    have v : ∀ s, ({ r.key h with w := fun s => 0.99 * (r.key h).w s, centre := (r.key h).centre.map (0.99 * ·) } : Key).var s =
        0.99 * varQ r h s := fun s => by
      rw [← var_eq]; unfold Key.var
      cases (r.key h).centre <;> split_ifs <;> simp; ring
    simp only [Key.spread, spreadQ, l, v, Key.pieces]; simp [Row.key]

theorem theta_le {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : Gauss.theta s 0 ≤ 2 * √(2 * Real.pi) := by
  have a : Gauss.theta s 0 ≤ Gauss.theta 1 0 := (summable_rho h0 0).tsum_le_tsum (fun j => Real.exp_le_exp.2 (by
    rw [neg_div, neg_div, neg_le_neg_iff]; gcongr)) (summable_rho one_pos 0)
  rw [theta_zero_eq one_pos] at a
  nlinarith [delta_lt_one le_rfl, Real.sqrt_nonneg (2 * Real.pi)]

/-- **Narrow draws.** Without the bound on `ϑ`, the claim on sums fails for two draws of variance `10⁻⁴`. -/
theorem rough : ¬ Within (3 * 2 * theta (1 / 10000 / 2)) ((fun x => ∑ i, x i) <$> indep fun _ : Fin 2 => gauss √(1 / 10000))
    (gauss √(2 * (1 / 10000))) := fun h => by
  have r0 : 0 < √(2 * Real.pi) := by positivity
  have r3 : √(2 * Real.pi) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have s0 : √(1 / 10000 : ℝ) ≠ 0 := by positivity
  set g := gauss √(1 / 10000) 0 with hg
  have up : ((fun x => ∑ i, x i) <$> indep fun _ : Fin 2 => g) 1 ≤ 2 * g 1 := by
    rw [← mean_ind_eq, mean_map', mean, ← (piFinTwoEquiv fun _ => ℤ).symm.tsum_eq, ENNReal.tsum_prod']
    refine le_trans (ENNReal.tsum_le_tsum (g := fun a => g 1 * g a + g 1 * g (1 - a)) fun a => ?_) ?_
    · rw [tsum_eq_single (1 - a) fun b hb => by rw [ind_neg (by simp; omega), mul_zero], indep_apply]
      refine (mul_le_mul' le_rfl (ind_le_one _)).trans ?_
      simp only [mul_one, Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
      by_cases z : a = 0
      · rw [z, sub_zero, mul_comm]; exact le_self_add
      · refine le_trans (mul_le_mul_left (gauss_anti s0 0 ?_) _) le_add_self
        simpa using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs z)
    · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, show ∑' i, g (1 - i) = ∑' i, g i from (Equiv.subLeft 1).tsum_eq g,
        PMF.tsum_coe, mul_one, two_mul]
  have g1 : (g 1).toReal ≤ Real.exp (-5000) := by
    have t := theta_pos' s0 0
    have : 1 ≤ Gauss.theta √(1 / 10000) 0 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one g 0)
      rw [gauss_apply_real s0, div_le_iff₀ t] at this
      simpa [rho] using this
    rw [gauss_apply_real s0, rho, Real.sq_sqrt (by norm_num), div_le_iff₀ t]
    exact le_trans (le_of_eq (by norm_num)) (le_mul_of_one_le_right (Real.exp_pos _).le this)
  have c0 : 0 < √(2 * (1 / 10000) : ℝ) := by positivity
  have lo : Real.exp (-2500) / 6 ≤ (gauss √(2 * (1 / 10000)) 0 1).toReal := by
    rw [gauss_apply_real c0.ne', rho, Real.sq_sqrt (by norm_num)]
    have := theta_le c0 (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    refine div_le_div₀ (Real.exp_pos _).le (by norm_num) (theta_pos c0 0) (by linarith)
  have th : theta (1 / 10000 / 2) ≤ 300 := by
    have t0 : (1 / 150 : ℝ) ≤ √(1 / 10000 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have := theta_le (s := √(1 / 10000 / 2)) (by positivity) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    rw [theta_zero_eq (by positivity), mul_right_comm, mul_le_mul_iff_left₀ r0] at this
    unfold theta
    nlinarith [delta_nonneg √(1 / 10000 / 2)]
  have k := h.2.apply_toReal_le (Real.exp_pos _).le 1
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _)) up
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at u
  have e : Real.exp (3 * 2 * theta (1 / 10000 / 2)) ≤ Real.exp 1800 := Real.exp_le_exp.2 (by linarith)
  have fin : Real.exp (-2500) / 6 ≤ Real.exp 1800 * (2 * Real.exp (-5000)) :=
    lo.trans (k.trans (mul_le_mul e (u.trans (by linarith)) ENNReal.toReal_nonneg (Real.exp_pos _).le))
  rw [mul_left_comm, ← Real.exp_add, show (-2500 : ℝ) = 700 + (1800 + -5000) by norm_num, Real.exp_add] at fin
  have p := Real.exp_pos (1800 + -5000 : ℝ)
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 700) p.le
  generalize Real.exp (1800 + -5000 : ℝ) = y at *
  linarith

end Pingo.Sizes.Witness
