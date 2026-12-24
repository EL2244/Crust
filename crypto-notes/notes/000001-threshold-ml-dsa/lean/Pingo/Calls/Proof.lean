import Pingo.Calls.Statement
import Pingo.Rate.MainPrograms
import Pingo.Refused.Main

/-! # Pingo: the joined bound for any number of hash calls -/
noncomputable section
namespace Pingo.Calls.Proof
open Classical Finset Function Real
open Common Common.Threshold Coin JointTest Pingo.Looped Game Game.Programs

theorem calls_eq (N : Budget) : (N.calls : ℝ) = N.q + N.quiet.calls := by
  simp only [Budget.calls, Budget.quiet]; push_cast; ring

theorem shift {q c A a k t E E' F G x x' p u : ℝ} {h : ℕ} (h1 : 0 < h) (q0 : 0 ≤ q) (a0 : 0 ≤ a) (k1 : 1 ≤ k) (E0 : 0 < E) (F0 : 0 ≤ F)
    (G0 : 0 ≤ G) (p0 : 0 ≤ p) (x0 : 0 ≤ x + u) (e0 : 0 ≤ E') (up : x + u ≤ x') :
    A + (q + c) * a * k / E + a * k ^ h * t + F * (G * (x + u)) ^ p ≤
      A + c * a * k / E + a * k ^ h * (t + q / E) + F * (G * (x' + E')) ^ p := by
  have b1 : q * a * k / E ≤ a * k ^ h * (q / E) := by
    rw [show q * a * k / E = a * k * (q / E) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ k1 h1.ne') a0) (div_nonneg q0 E0.le)
  have b2 : F * (G * (x + u)) ^ p ≤ F * (G * (x' + E')) ^ p :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg G0 x0) (mul_le_mul_of_nonneg_left (by linarith) G0) p0) F0
  have b3 : (q + c) * a * k / E = q * a * k / E + c * a * k / E := by ring
  rw [b3, mul_add (a * k ^ h)]; linarith

theorem inner_shift (N : Budget) {ρ : Row} {R Z t α' x x' : ℝ} {L : ℕ} (some : 0 < ρ.active) (hk : 1 ≤ (Scores.figures ρ Z α' t).k)
    (hl : 1 ≤ loopFactor (Scores.figures ρ Z α' t) L) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hα : 1 ≤ α') (hx : 0 ≤ x)
    (up : x + (N.calls + 2 ^ 8 * (L + 2) * N.acts + 4) ^ 2 / 2 ^ 513 ≤ x') :
    N.inner ρ R Z t α' L x ≤ N.quiet.inner ρ R Z (t + N.q / 2 ^ 6000) α' L x' := by
  have e : 0 ≤ 1 - 1 / α' := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have k0 := zero_le_one.trans hk
  have p (n : ℕ) : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  refine le_trans (le_of_eq ?_) (shift (q := N.q) (c := N.quiet.calls + 2 ^ 13 * (L + 2) * (N.acts + 2)) (A := 1 / 2 ^ 219) (a := N.a) (t := t)
    (F := (Z * (Scores.figures ρ Z α' t).k ^ ρ.active) ^ N.a * (Scores.figures ρ Z α' t).M ^ (N.r / α'))
    (G := loopFactor (Scores.figures ρ Z α' t) L ^ N.a * R) (E' := (N.quiet.calls + 2 ^ 8 * (L + 2) * N.acts + 4) ^ 2 / 2 ^ 513)
    some (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk (p 6000)
    (mul_nonneg (pow_nonneg (mul_nonneg hZ (pow_nonneg k0 _)) _) (rpow_nonneg (exp_nonneg _) _))
    (mul_nonneg (pow_nonneg (zero_le_one.trans hl) _) hR) e (add_nonneg hx (div_nonneg (sq_nonneg _) (p 513).le))
    (div_nonneg (sq_nonneg _) (p 513).le) up)
  rw [← add_assoc (N.q : ℝ), ← calls_eq]; rfl

theorem figures_at {N : Budget} {ρ : Row} {x : Bound.Printed} (hx : (ρ, x) ∈ Bound.lines) (hr : ρ ∈ rows) {R Z t φ y : ℝ} (R1 : 1 ≤ R)
    (z : 1 ≤ Z ∧ 2 ^ 72 * (Z - 1) ≤ (x.lack3 + 0.5) / 1000) (ht : 0 ≤ t ∧ t ≤ 1 / 2 ^ 350 + ρ.f * 2 ^ (-169.9 : ℝ)) (hy : 1 / 2 ^ 192 ≤ y)
    (key : φ ≤ N.fixedBound ρ R Z t x.order 12000 (2 ^ 18) y) (i : 1 / 2 ^ 192 ≤ N.inner ρ R Z t 12000 (2 ^ 18) y) :
    N.Figures ρ R (φ / 2 ^ (0.044 : ℝ)) y := by
  have within {a b : ℕ} (c : N.Capped a b) : N.Within (ρ, x) a b Z t := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    refine ⟨c1, c2, c3, c4, c5, c6, c7, ⟨z.1, le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 z.1)) z.2⟩, ht⟩
    exact_mod_cast c4
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have go {a b : ℕ} (c : N.Capped a b) := (div_le_div_of_nonneg_right key (by positivity)).trans
    (fixed_le N ρ R Z _ x.order 12000 _ _ c.2.2.2.1 (Scores.Proof.row_facts ρ hr).2.2.2.1 (by exact_mod_cast o1) i)
  rw [Budget.Figures, max_eq_left hy]
  refine ⟨fun c => (go c).trans ((wholeBound _ hx).2 N R _ _ _ (within c) R1 hy), fun c => (go c).trans ?_⟩
  obtain ⟨b1, b2, -⟩ := wideBound _ hx N R _ _ (within c) R1
  exact (parts_at hx (within c) R1 (le_trans (by positivity) hy)).trans (add_le_add b1 (b2 _ hy))

/-- The counts under the caps. -/
theorem counts {N : Budget} {a b : ℕ} (ha : a ≤ 17) (c : N.quiet.Capped a b) :
    N.relayed.calls + 2 ^ 8 * (2 ^ 18 + 2) * N.acts + 4 ≤ N.q + 2 ^ 107 ∧ N.q + N.m ≤ N.relayed.calls ∧ N.n ≤ 17 * 2 ^ 62 := by
  obtain ⟨-, c2, c3, c4, c5, -⟩ := c
  have := c5.trans (Nat.mul_le_mul_right _ ha)
  simp only [Budget.quiet, Budget.calls, Budget.acts, Budget.relayed] at *
  omega

theorem extras {Γ : Family} {κ : Arith Γ} (C) {N : Budget} (fit : κ.Fit) {a b : ℕ} (ha : a ≤ 17) (c : N.quiet.Capped a b) (small : N.q < 2 ^ 250) :
    let Q : ℝ := N.q + 2 ^ 107
    (N.relayed.calls + 2 ^ 8 * ((2 ^ 18 : ℕ) + 2) * N.relayed.acts + 4 : ℝ) ^ 2 ≤ Q ^ 2 ∧
    N.relayed.small ≤ N.quiet.small + (4 * Q ^ 2 / 2 ^ 512 + Q / 2 ^ 251) ∧
    N.engine κ C ≤ Q / 2 ^ 251 + 2 * Q ^ 2 / 2 ^ 512 + 1 / 2 ^ 123 ∧ (N.relayed.q / 2 ^ 6000 : ℝ) ≤ 1 / 2 ^ 351 := by
  intro Q
  obtain ⟨c1, c2, c3⟩ := counts ha c
  have d1 : (N.relayed.calls + 2 ^ 8 * ((2 ^ 18 : ℕ) + 2) * N.relayed.acts + 4 : ℝ) ≤ Q := by simp only [Q]; exact_mod_cast c1
  have d2 : (N.q + N.m : ℝ) ≤ N.relayed.calls := by exact_mod_cast c2
  have d3 : (N.n : ℝ) ≤ 17 * 2 ^ 62 := by exact_mod_cast c3
  have d4 : (N.relayed.calls : ℝ) ≤ Q := le_trans (by
    have : (0 : ℝ) ≤ 2 ^ 8 * ((2 ^ 18 : ℕ) + 2) * N.relayed.acts := by positivity
    linarith) d1
  have g := engineFigure Γ κ C N fit (c3.trans (by norm_num))
  have e0 : (N.q + N.m : ℝ) ≤ Q := d2.trans d4
  have p (n : ℕ) : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  have sq {u v w : ℝ} (n : ℕ) (u0 : 0 ≤ u) (w0 : 0 ≤ w) (h : u ≤ v) : w * u ^ 2 / 2 ^ n ≤ w * v ^ 2 / 2 ^ n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 h 2) w0) (p n).le
  have z (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨pow_le_pow_left₀ (by exact_mod_cast z (N.relayed.calls + 2 ^ 8 * (2 ^ 18 + 2) * N.relayed.acts + 4)) d1 2, ?_, g.trans (add_le_add (add_le_add ?_ (sq _ (add_nonneg (z _) (z _)) zero_le_two e0)) ?_), ?_⟩
  · have e1 := sq (w := 4) 512 (z _) (by norm_num) d4
    have e2 := div_le_div_of_nonneg_right d4 (p 251).le
    have e3 := div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (sq_nonneg (N.quiet.calls : ℝ))) (p 512).le
    have e4 := div_nonneg (z N.quiet.calls) (p 251).le
    unfold Budget.small
    rw [show N.quiet.n = N.relayed.n from rfl, show N.quiet.s = N.relayed.s from rfl]
    generalize (2 : ℝ) ^ 512 = a1, (2 : ℝ) ^ 257 = a2 at *
    linarith
  · exact div_le_div₀ ((add_nonneg (z _) (z _)).trans e0) e0 (p _) (pow_le_pow_right₀ one_le_two (Nat.le_succ 251))
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (z _) d3 2) (p _).le).trans (by norm_num)
  · have : N.relayed.q ≤ 2 ^ 251 := by have := c.2.1; simp only [Budget.quiet, Budget.relayed] at *; omega
    rw [div_le_div_iff₀ (p _) (p _), one_mul]
    refine (mul_le_mul_of_nonneg_right (show (N.relayed.q : ℝ) ≤ 2 ^ 251 by exact_mod_cast this) (p _).le).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by norm_num)

theorem whole' : Calls.Whole := by
  intro Γ D vec κ C h some deal pass R A N k n p hr fit hR hN ample y hy
  have R1 := Written.one_le_rate hR
  have q0 : (0 : ℝ) ≤ N.q := Nat.cast_nonneg _
  have y0 : (1 : ℝ) / 2 ^ 192 ≤ max y (1 / 2 ^ 192) := le_max_right _ _
  by_cases big : 2 ^ 250 ≤ N.q
  · have one : Contents.wholeForgery Γ κ C A ≤ 1 := Env.pr_le_one _ _
    have : (2 : ℝ) ^ 250 ≤ N.q := by exact_mod_cast big
    have s : (1 : ℝ) ≤ (N.q + 2 ^ 107) / 2 ^ 250 := by rw [le_div_iff₀ (by positivity)]; linarith [show (0 : ℝ) ≤ 2 ^ 107 by positivity]
    have s' : (0 : ℝ) ≤ 1 / 2 ^ 123 + 6 * (N.q + 2 ^ 107) ^ 2 / 2 ^ 512 := by positivity
    rw [Budget.AnyCalls, Budget.Figures]
    generalize (6 * (N.q + 2 ^ 107) ^ 2 / 2 ^ 512 : ℝ) = E at s'
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
  have two (n : ℕ) : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  have q := p.proper
  have hN' := Engine.relayCounts Γ κ C A N hN
  obtain ⟨x, hx⟩ := line_of q.row
  obtain ⟨hl, ht⟩ := Scores.fromRotations Γ.exactly C q.row q.few hr
  have z1 : 1 ≤ Scores.rowZ Γ.row + 2⁻¹ ^ 118 := le_add_of_le_of_nonneg (Bound.rowLack _ hx).1 (by positivity)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) ample.2
  have z3 := one_le_mul_of_one_le_of_one_le z1 (Looped.one_le_price k hn).2
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have t0 : 0 ≤ Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ) := by unfold Scores.rowTail; positivity
  have hm := loopedMeets Γ.exactly C h.exactly some _ 12000 _ k n q.row rfl q.few z1 (by norm_num) (by norm_num) t0 hl ht hr.own
    (Written.deep_of ample) hn
  obtain ⟨calls, same⟩ := recast _ (forms (Γ := Γ.exactly) C h.exactly some k n) (exactPlayer C h some (relay C A))
  obtain ⟨a, b⟩ := inner_of (N := N.relayed) hm (L := 2 ^ 18) (by norm_num) hR (calls _ _ (exact_calls some _ q.row hN'))
    (spoilt_le (Γ := Γ.exactly) goodMatrices q) (hy.trans (le_max_left _ (1 / 2 ^ 192)))
  rw [same (Looped.passes_eq (Γ := Γ.exactly) C h.exactly some k n q.row)] at a
  have w := Game.Contents.withEngine Γ κ C A N q.row q.few fit hN
  have T : Γ.row.T ≤ 17 := (Coin.rowSizes.2 _ q.row).corrupt.2.2.2
  have go {a' b' : ℕ} (ha : a' ≤ 17) (c : N.quiet.Capped a' b') : N.AnyCalls Γ.row R (Contents.wholeForgery Γ κ C A) y := by
    obtain ⟨d1, small, engine, tail⟩ := extras C fit ha c (not_le.1 big)
    set Q : ℝ := N.q + 2 ^ 107
    have s := inner_shift N.relayed (x' := max y (1 / 2 ^ 192) + Q ^ 2 / 2 ^ 513) some hm.ranges.1
      (JointTest.Proof.one_le_loopFactor hm (L := 2 ^ 18) (by norm_num)) (zero_le_one.trans z3) (zero_le_one.trans R1) (by norm_num)
      (le_trans (by norm_num) y0) (add_le_add le_rfl (div_le_div_of_nonneg_right d1 (two 513).le))
    have f := to_exactAt (middleDrawnAt_of Game.Contents.wireHop Game.wireCounts Game.innerHops) p some _ hN' _ (α := x.order)
      (by exact_mod_cast o1) (by exact_mod_cast o2) (a.trans s)
    have b352 : Glaze.Terms.bits 352 ≤ 1 / 2 ^ 351 := by
      unfold Glaze.Terms.bits
      rw [show (1 : ℝ) / 2 ^ 351 = 2 ^ (-351 : ℝ) by rw [Real.rpow_neg zero_le_two, one_div]; norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    refine figures_at hx q.row R1 ⟨z3, (loopedLack _ hx k n ample.2).2⟩ ⟨add_nonneg t0 (div_nonneg (Nat.cast_nonneg _) (two _).le), ?_⟩
      (le_add_of_le_of_nonneg y0 (div_nonneg (sq_nonneg _) (two _).le)) ?_ ((b y0).trans s)
    · have := (Bound.rowTail _ q.row).trans b352
      have e : (1 : ℝ) / 2 ^ 350 = 1 / 2 ^ 351 + 1 / 2 ^ 351 := by rw [pow_succ (2 : ℝ) 350]; field_simp; norm_num
      rw [e]; linarith
    · have e : Q / 2 ^ 250 = Q / 2 ^ 251 + Q / 2 ^ 251 := by rw [pow_succ (2 : ℝ) 250]; field_simp; norm_num
      have e' : 6 * Q ^ 2 / 2 ^ 512 = 4 * Q ^ 2 / 2 ^ 512 + 2 * Q ^ 2 / 2 ^ 512 := by ring
      refine le_trans ?_ (add_le_add_right (le_of_eq rfl) N.quiet.small)
      rw [e, e']
      refine sub_le_iff_le_add.2 (w.trans ((add_le_add (f.trans (add_le_add small le_rfl)) engine).trans_eq ?_))
      show _ + _ + exp (N.quiet.masks _ _) * _ + _ = _ + exp (N.quiet.masks _ _) * _ + _
      ac_rfl
  exact ⟨fun c => (go (by omega) c).1 c, fun c => (go T c).2 c⟩

theorem ranged : Ranged := by
  intro _ ρ h C U some N k n K shape ample ramp hC hU Γ κ A fit cover B
  have row := Written.row_of ample
  rw [Refused.Proof.whole_eq]
  refine Rate.figures_of_rate ENNReal.toReal_nonneg (Rate.rangedRate ρ row ramp) fun R rate => ?_
  have pos : (K.deal ρ shape).toOuterMeasure {d | Rate.AllRanged ρ d} ≠ 0 := fun z => by simp [K, shape, z] at rate
  have room := Ramp.embeds.2 ρ row ramp Ramp.premise (le_sqrt_of_sq_le (by norm_num)) (sqrt_le_iff.2 (by norm_num))
    (le_sqrt_of_sq_le (by norm_num)) (sqrt_le_iff.2 (by norm_num))
  have hp := Ramp.Proof.proper_of (h := h) row room.1 hC hU Scores.printedHolds.2.1 (fun _ _ (p : Rate.AllRanged ρ _) A hA i hi => (p A hA i hi).1)
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have s0 : 0 < Ramp.scale ρ := lcm_pos _
  have D0 : (0 : ℤ) < 1024 * Ramp.scale ρ := by positivity
  exact whole' Γ _ _ κ C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (K.deal ρ shape) _ R _ N k n
    ⟨hp, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 (ramp_scale (mem_given hd) T.2 hi j t)⟩, Scores.printedTurns, fun _ => id⟩
    Scores.printedHolds.2.2 fit rate (Refused.Proof.covers cover) ample _ ((Ramp.decides' ρ K shape U Ramp.premise row room hU).2.1 B)

theorem stock : Calls.Stock := by
  intro _ ρ h C x some N k n K ample stock hC Γ κ A fit cover B
  have row := Written.row_of ample
  obtain ⟨few, meet, apart⟩ := Rate.stock_sets row hC
  rw [Refused.Proof.whole_eq]
  refine Rate.figures_of_rate ENNReal.toReal_nonneg (Rate.stockRate ρ row stock) fun R rate => ?_
  have pos : K.deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [K, z] at rate
  obtain ⟨hp, same⟩ := stockKey.1 ρ h Scores.printed K C x row few Scores.printedHolds.2.1 meet apart
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have D0 : (0 : ℤ) < ((Icc 1 ρ.active).lcm id : ℕ) := Int.natCast_pos.2 (lcm_pos _)
  refine Eq.mp (congrArg (N.AnyCalls ρ R _) ?_) (whole' Γ _ _ κ C (ownParts Γ C ()) some K.deal (AllPass ρ) R _ N k n
    ⟨hp, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 ?_⟩, Scores.printedTurns, fun _ => id⟩ Scores.printedHolds.2.2 fit rate
    (Refused.Proof.covers cover) ample _ ((JointTest.ends _ B).1 _))
  · exact congrArg₂ _ (same _) (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _))
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (mem_given hd)
  show ∃ m : ℤ, (((Icc 1 ρ.active).lcm id : ℕ) : ℝ) * ∑ u with i ∈ K.holders u, (Pieces.coeff (s u) j t : ℝ) / #(T.1 ∩ K.holders u) = m
  exact sum_int _ fun u hu => scaled_div (card_pos.2 (meet u _ T.2)) ((card_le_card inter_subset_left).trans T.2.le) _

theorem inBits : InBits := by
  intro N ρ R x y fig hR hq c
  have a := (Rate.inBits _ ρ R _ _ fig (1.131, 0.766) (by simp) hR).2 c
  set m := max y (1 / 2 ^ 192)
  have m0 : (1 : ℝ) / 2 ^ 192 ≤ m := le_max_right _ _
  have q0 : (0 : ℝ) ≤ N.q := Nat.cast_nonneg _
  have q1 : (N.q : ℝ) ≤ 2 ^ 200 := by exact_mod_cast hq
  set Q : ℝ := N.q + 2 ^ 107
  rw [max_eq_left (le_add_of_le_of_nonneg m0 (by positivity)), div_le_iff₀ (by positivity), add_mul, mul_right_comm, ← rpow_add two_pos,
    ← rpow_add two_pos, show (0.766 + 0.1 + 0.044 : ℝ) = 0.91 by norm_num, show (-90.8 + 0.044 : ℝ) = -90.7 + -0.056 by norm_num,
    rpow_add two_pos] at a
  have b1 : (2 : ℝ) ^ (0.91 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
  have b2 : (2 : ℝ) ^ (-0.056 : ℝ) ≤ 0.97 := by
    rw [rpow_neg zero_le_two, inv_le_comm₀ (by positivity) (by norm_num), rpow_def_of_pos two_pos]
    refine le_trans ?_ (add_one_le_exp _); linarith [log_two_gt_d9]
  have b3 : (1 : ℝ) / 2 ^ 91 ≤ 2 ^ (-90.7 : ℝ) := by
    rw [show (1 : ℝ) / 2 ^ 91 = 2 ^ (-91 : ℝ) by rw [Real.rpow_neg zero_le_two, one_div]; norm_cast]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have b4 : Q ^ 2 ≤ Q * 2 ^ 201 := by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [show (2 : ℝ) ^ 107 + 2 ^ 200 ≤ 2 ^ 201 by norm_num]) (by positivity)
  have b5 : Q ^ 2 / 2 ^ 513 ≤ Q / 2 ^ 312 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), show (513 : ℕ) = 201 + 312 from rfl, pow_add, ← mul_assoc]; gcongr
  have b6 : 6 * Q ^ 2 / 2 ^ 512 = 12 * (Q ^ 2 / 2 ^ 513) := by rw [pow_succ (2 : ℝ) 512]; field_simp; ring
  have b7 := mul_le_mul b1 b5 (by positivity) zero_le_two
  have b8 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 2 ^ (-90.7 : ℝ) by positivity)
  have b9 : 14 * (Q / 2 ^ 312) ≤ Q / 2 ^ 255 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), show (312 : ℕ) = 57 + 255 from rfl, pow_add, ← mul_assoc, mul_comm 14]
    gcongr; norm_num
  rw [b6, mul_add] at a
  have : Q / 2 ^ 250 + Q / 2 ^ 255 + 1 / 2 ^ 123 ≤ N.q / 2 ^ 249 + 0.03 * (1 / 2 ^ 91) := by simp only [Q]; linarith
  generalize Q ^ 2 / 2 ^ 513 = u, Q / 2 ^ 312 = v at *
  linarith
end Pingo.Calls.Proof
