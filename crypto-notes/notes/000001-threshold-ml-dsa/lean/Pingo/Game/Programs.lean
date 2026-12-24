import Pingo.Game.Drawn.Programs
import Pingo.Main
import Pingo.Scores.Fixed.Main

/-! # Pingo: the claims on forgery under the integer programs -/
noncomputable section
namespace Pingo.Game.Programs
open Classical Finset Function Real
open Common Common.Threshold Coin JointTest Pingo.Looped
variable {Γ : Family} {D : ℤ} {vec : Γ.tw.W → Squares.Vectors} {C : Finset (Party Γ)} {h : Handed Γ}

theorem calls_across {T : Test} {L draw score} {α : Type} {o : Bytes ⊕ T.Call → Bool} {o' : Bytes ⊕ (T.redraw L draw score).Call → Bool}
    (h1 : ∀ y, o' (.inl y) = o (.inl y)) (h2 : ∀ x x', o' (.inr x') = o (.inr x)) (A : T.Player α) (κ : T.Open) {m : ℕ}
    (h : Law.Calls o (A κ) m) : Law.Calls o' (Test.Player.across (draw := draw) (score := score) A κ) m := by
  unfold Test.Player.across
  generalize A κ = p at h
  induction p generalizing m with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with y | u | ⟨a, x⟩
    · exact ⟨h1 y ▸ h.1, fun r => h1 y ▸ ih r (h.2 r)⟩
    · exact ⟨h2 (.inl u) _ ▸ h.1, fun r => h2 (.inl u) _ ▸ ih r (h.2 r)⟩
    · exact ⟨h2 (.inr (a, x)) _ ▸ h.1, fun r => h2 (.inr (a, x)) _ ▸ ih _ (h.2 _)⟩

theorem exact_calls (some A) {N : Budget} (hr : Γ.row ∈ rows) (hN : N.Holds A) : (exactPlayer C h some A).Calls N.calls N.acts :=
  fun κ => ⟨calls_across (T := test Γ C h some) (draw := (test Γ.exactly C h.exactly some).draw)
      (score := (test Γ.exactly C h.exactly some).score) (fun _ => rfl) (fun _ _ => rfl) _ κ (reductionCalls Γ C h some A N hr hN κ).1,
    calls_across (T := test Γ C h some) (draw := (test Γ.exactly C h.exactly some).draw)
      (score := (test Γ.exactly C h.exactly some).score) (fun _ => rfl) (fun _ _ => rfl) _ κ (reductionCalls Γ C h some A N hr hN κ).2⟩

/-- From the protocol to the game with exact draws. -/
theorem to_exactAt {φ} (m : MiddleDrawnAt φ) {deal} (p : Γ.Programmed D vec C h deal) (some A) {N : Budget} (hN : N.Holds A) (L : ℕ) {α x : ℝ} (h2 : 2 ≤ α)
    (h12 : α ≤ 2 ^ 12) (hx : (test Γ.exactly C h.exactly some).forgery ⟨N.a, N.r, L⟩ deal (exactPlayer C h some A) ≤ x) :
    φ Γ C A ≤ N.small + exp (N.masks Γ.row α) * (1 / 2 ^ 219 + exp (N.a * Γ.row.active * 2 ^ (-81.6 : ℝ)) *
      x ^ (1 - 1 / 16384 : ℝ)) ^ (1 - 1 / α) := by
  have q := p.proper
  have fits : ∀ d ∈ Γ.deal.support, h.Fits C d.2 d.1 := fun d hd =>
    let f := q.fits d hd; ⟨f.more, f.part, f.rests, f.shares, f.passes⟩
  have a := m Γ C h some deal A N L α ⟨q.row, q.few, programsDrawn Γ D vec q.row p.draws q.twists p.vectors.1 p.vectors.2,
    q.twists, q.deal, fits⟩ hN h2 h12
  have b := Scores.fixedDraws Γ C h some D vec ⟨N.a, N.r, L⟩ deal (reduction C h some A) q.row p.scale.1 p.vectors.1 p.draws
    fun d hd B i hi => ⟨p.scale.2 d hd B i hi, (fits d.swap (by
      rw [show Γ.deal = _ from q.deal, PMF.mem_support_map_iff]; exact ⟨d, hd, rfl⟩)).passes B i hi⟩
  have e : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rpow_le_rpow ENNReal.toReal_nonneg (b.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rpow_le_rpow ENNReal.toReal_nonneg hx (by norm_num)) (exp_nonneg _)))) e) (exp_nonneg _)))

theorem inner_of {T : Test} {good} {ρ : Row} {Z t α' R : ℝ} {N : Budget} {L : ℕ} {deal pass} {A : T.Player (Bytes × Sig)} {x : ℝ}
    (hm : T.Meets good (Scores.figures ρ Z α' t)) (hL : 0 < L) (hR : (deal.toOuterMeasure {d | pass d}).toReal * R = 1)
    (calls : A.Calls N.calls N.acts) (sp : spoilt (given deal pass) good ≤ 1 / 2 ^ 219)
    (hx : keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger ⟨N.a, N.r, L⟩ A) ≤ x) :
    T.forgery ⟨N.a, N.r, L⟩ (given deal pass) A ≤ N.inner ρ R Z t α' L x ∧ (1 / 2 ^ 192 ≤ x → 1 / 2 ^ 192 ≤ N.inner ρ R Z t α' L x) := by
  obtain ⟨hk, hZ, hα, hM, ht, -⟩ := hm.ranges
  have hl : 1 ≤ loopFactor (Scores.figures ρ Z α' t) L := JointTest.Proof.one_le_loopFactor hm hL
  have R1 := Written.one_le_rate hR
  replace hZ : 1 ≤ Z := hZ
  replace hα : 1 < α' := hα
  replace ht : 0 ≤ t := ht
  have e : 0 ≤ 1 - 1 / α' := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have c1 : 1 ≤ (Z * (Scores.figures ρ Z α' t).k ^ (Scores.figures ρ Z α' t).h) ^ N.a * (Scores.figures ρ Z α' t).M ^ (N.r / α') :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ hk))) (one_le_rpow hM (by positivity))
  have c2 : 1 ≤ loopFactor (Scores.figures ρ Z α' t) L ^ N.a * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) R1
  have k0 : 0 ≤ keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger ⟨N.a, N.r, L⟩ A) := ENNReal.toReal_nonneg
  refine ⟨(forges T good _ ⟨N.a, N.r, L⟩ deal pass R A _ _ hm hL hR calls).trans (add_le_add (add_le_add (add_le_add sp le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) (by positivity)) e)
      (by positivity))), fun l => le_add_of_nonneg_of_le ?_ (le_trans ?_ (le_mul_of_one_le_left (by positivity) c1))⟩
  · unfold freshTerm; positivity
  · refine le_trans ?_ (rpow_le_rpow (by positivity) (le_trans (l.trans (le_add_of_nonneg_right (by positivity)))
      (le_mul_of_one_le_left (by positivity) c2)) e)
    exact self_le_rpow_of_le_one (by positivity) (by norm_num) (sub_le_self _ (by positivity))

theorem fixedToKeyOnly : FixedToKeyOnly := fun Γ D vec C h some deal pass R Z t α α' A N L p hR hN h2 h12 h2' h28 hL hZ ht hl htl x hx =>
  to_exactAt (φ := forgery) middleDrawn p some A hN L h2 h12 (inner_of (T := test Γ.exactly C h.exactly some) (Scores.meets Γ.exactly C h.exactly some Z α' t p.proper.row rfl p.proper.few hZ h2' h28 ht hl htl) hL hR
    (exact_calls some A p.proper.row hN) (spoilt_le (Γ := Γ.exactly) goodMatrices p.proper) hx).1

/-- The price of the programs is a factor of at most `2^0.044`. -/
theorem fixed_le (N : Budget) (ρ : Row) (R Z t α α' : ℝ) (L : ℕ) (x : ℝ) (a : N.a ≤ 2 ^ 72) (T : ρ.active ≤ 17) (h2 : 2 ≤ α)
    (i : 1 / 2 ^ 192 ≤ N.inner ρ R Z t α' L x) : N.fixedBound ρ R Z t α α' L x / 2 ^ (0.044 : ℝ) ≤ N.bound ρ R Z t α α' L x := by
  show _ ≤ N.small + exp _ * N.inner ρ R Z t α' L x ^ (1 - 1 / α)
  unfold Budget.fixedBound
  generalize N.inner ρ R Z t α' L x = I at i
  have I0 : 0 < I := lt_of_lt_of_le (by positivity) i
  have K1 : (1.0309 : ℝ) ≤ 2 ^ (0.044 : ℝ) := by
    rw [rpow_def_of_pos two_pos]
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))
    nlinarith [log_two_gt_d9]
  have b1 : (2 : ℝ) ^ (-81.6 : ℝ) ≤ 1.32 / 2 ^ 82 := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-81.6 : ℝ)), ← rpow_mul zero_le_two, show (-81.6 * (5 : ℕ) : ℝ) = -(408 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast, show (408 : ℕ) = 200 + 208 from rfl, pow_add, div_pow, ← pow_mul,
      show 82 * 5 = 200 + 210 from rfl, pow_add]; norm_num)
  have b2 : (N.a * ρ.active * 2 ^ (-81.6 : ℝ) : ℝ) ≤ 0.022 := by
    have a' : (N.a : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
    have T' : (ρ.active : ℝ) ≤ 17 := by exact_mod_cast T
    exact (mul_le_mul (mul_le_mul a' T' (by positivity) (by positivity)) b1 (by positivity) (by positivity)).trans (by norm_num)
  have b3 : I ^ (1 - 1 / 16384 : ℝ) ≤ exp 0.00813 * I := by
    rw [rpow_sub I0, rpow_one, div_le_iff₀ (by positivity), mul_right_comm]
    refine le_mul_of_one_le_left I0.le (le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) i (by norm_num))
      (exp_nonneg _)))
    rw [rpow_def_of_pos (by positivity), ← exp_add, one_div (2 ^ 192 : ℝ), log_inv, log_pow]
    exact one_le_exp (by push_cast; linarith [log_two_lt_d9])
  have b4 : exp (0.022 : ℝ) * exp 0.00813 ≤ 1.0307 := by
    rw [← exp_add]; exact (exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num)).trans (by
      simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
  have b5 : 1 / 2 ^ 219 + exp (N.a * ρ.active * 2 ^ (-81.6 : ℝ)) * I ^ (1 - 1 / 16384 : ℝ) ≤ 2 ^ (0.044 : ℝ) * I := by
    have := mul_le_mul (exp_le_exp.2 b2) b3 (by positivity) (exp_nonneg _)
    have : (1 : ℝ) / 2 ^ 219 ≤ 0.0001 * (1 / 2 ^ 192) := by norm_num
    nlinarith
  have e : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have b6 := (rpow_le_rpow (by positivity) b5 e).trans_eq (mul_rpow (by positivity) I0.le)
  have b7 : ((2 : ℝ) ^ (0.044 : ℝ)) ^ (1 - 1 / α) ≤ 2 ^ (0.044 : ℝ) :=
    rpow_le_self_of_one_le (by linarith) (sub_le_self _ (by positivity))
  have s0 : 0 ≤ N.small := by
    have p (n : ℕ) : (0 : ℝ) ≤ 2 ^ n := pow_nonneg zero_le_two n
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (p _)) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (p _)))
      (div_nonneg (Nat.cast_nonneg _) (p _))) (div_nonneg (Nat.cast_nonneg _) (p _))) (div_nonneg zero_le_one (p _))
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left (b6.trans (mul_le_mul_of_nonneg_right b7 (by positivity))) (exp_nonneg (N.masks ρ α))
  nlinarith

theorem figures_of {N : Budget} {ρ : Row} {x : Bound.Printed} (hx : (ρ, x) ∈ Bound.lines) (hr : ρ ∈ rows) {R Z φ y : ℝ} (R1 : 1 ≤ R)
    (z : 1 ≤ Z ∧ 2 ^ 72 * (Z - 1) ≤ (x.lack3 + 0.5) / 1000)
    (key : φ ≤ N.fixedBound ρ R Z (Scores.rowTail ρ + ρ.f * 2 ^ (-169.9 : ℝ)) x.order 12000 (2 ^ 18) (max y (1 / 2 ^ 192)))
    (i : 1 / 2 ^ 192 ≤ N.inner ρ R Z (Scores.rowTail ρ + ρ.f * 2 ^ (-169.9 : ℝ)) 12000 (2 ^ 18) (max y (1 / 2 ^ 192))) :
    N.Figures ρ R (φ / 2 ^ (0.044 : ℝ)) y := by
  have t0 : 0 ≤ Scores.rowTail ρ + ρ.f * 2 ^ (-169.9 : ℝ) := by unfold Scores.rowTail; positivity
  have b352 : Glaze.Terms.bits 352 ≤ 1 / 2 ^ 350 := by
    unfold Glaze.Terms.bits
    rw [show (1 : ℝ) / 2 ^ 350 = 2 ^ (-350 : ℝ) by rw [Real.rpow_neg zero_le_two, one_div]; norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have within {a b : ℕ} (c : N.Capped a b) : N.Within (ρ, x) a b Z (Scores.rowTail ρ + ρ.f * 2 ^ (-169.9 : ℝ)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    refine ⟨c1, c2, c3, c4, c5, c6, c7, ⟨z.1, le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 z.1)) z.2⟩,
      t0, add_le_add ((Bound.rowTail _ hr).trans b352) le_rfl⟩
    exact_mod_cast c4
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have hy : 1 / 2 ^ 192 ≤ max y (1 / 2 ^ 192) := le_max_right _ _
  have go {a b : ℕ} (c : N.Capped a b) := (div_le_div_of_nonneg_right key (by positivity)).trans
    (fixed_le N ρ R Z _ x.order 12000 _ _ c.2.2.2.1 (Scores.Proof.row_facts ρ hr).2.2.2.1 (by exact_mod_cast o1) i)
  refine ⟨fun c => (go c).trans ((wholeBound _ hx).2 N R _ _ _ (within c) R1 hy), fun c => (go c).trans ?_⟩
  obtain ⟨b1, b2, -⟩ := wideBound _ hx N R _ _ (within c) R1
  exact (parts_at hx (within c) R1 (le_trans (by positivity) hy)).trans (add_le_add b1 (b2 _ hy))

theorem line_of {ρ : Row} (hr : ρ ∈ rows) : ∃ x, (ρ, x) ∈ Bound.lines := by
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (Bound.ranges.2.1 ▸ hr : ρ ∈ Bound.lines.map Prod.fst)
  exact ⟨x.2, e ▸ hx⟩

theorem fixedSized : FixedSized := by
  intro Γ D vec C h some deal pass R A N p hr hR hN y hy
  have q := p.proper
  obtain ⟨x, hx⟩ := line_of q.row
  obtain ⟨hl, ht⟩ := Scores.fromRotations Γ.exactly C q.row q.few hr
  obtain ⟨z1, z2⟩ := Bound.rowLack _ hx
  rw [show Glaze.Terms.bits 118 = 2⁻¹ ^ 118 by unfold Glaze.Terms.bits; rw [Real.rpow_neg zero_le_two, inv_pow]; norm_cast] at z2
  have z : 1 ≤ Scores.rowZ Γ.row + 2⁻¹ ^ 118 := le_add_of_le_of_nonneg z1 (by positivity)
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  obtain ⟨a, b⟩ := inner_of (T := test Γ.exactly C h.exactly some) (N := N) (Scores.meets Γ.exactly C h.exactly some _ 12000 _ q.row rfl q.few z (by norm_num) (by norm_num)
    (by unfold Scores.rowTail; positivity) hl ht) (L := 2 ^ 18) (by norm_num) hR (exact_calls some A q.row hN)
    (spoilt_le (Γ := Γ.exactly) goodMatrices q) (hy.trans (le_max_left _ (1 / 2 ^ 192)))
  exact figures_of hx q.row (Written.one_le_rate hR) ⟨z, z2⟩
    (to_exactAt (φ := forgery) middleDrawn p some A hN _ (by exact_mod_cast o1) (by exact_mod_cast o2) a) (b (le_max_right _ _))

theorem fixedWholeAt {φ ψ} (m : MiddleDrawnAt φ) (u : Pingo.Contents.WithEngineAt φ ψ) (Γ : Family) (D : ℤ) (vec) (κ : Arith Γ)
    (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ)
    (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget) (k n : ℕ) (p : Γ.Programmed D vec C h (given deal pass))
    (hr : Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ))) (fit : κ.Fit)
    (hR : (deal.toOuterMeasure {d | pass d}).toReal * R = 1) (hN : N.Covers A) (ample : Ample Γ.row k n) (y : ℝ)
    (hy : keyOnly (deal.map fun d => (h.seen d.1, d.2)) (fixedLooped C h some (relay C A) N.relayed (2 ^ 18) k n) ≤ y) :
    N.relayed.Figures Γ.row R ((ψ Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) y := by
  have q := p.proper
  have hN' := Engine.relayCounts Γ κ C A N hN
  obtain ⟨x, hx⟩ := line_of q.row
  obtain ⟨hl, ht⟩ := Scores.fromRotations Γ.exactly C q.row q.few hr
  have z1 : 1 ≤ Scores.rowZ Γ.row + 2⁻¹ ^ 118 := le_add_of_le_of_nonneg (Bound.rowLack _ hx).1 (by positivity)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) ample.2
  have z3 := one_le_mul_of_one_le_of_one_le z1 (Looped.one_le_price k hn).2
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have hm := loopedMeets Γ.exactly C h.exactly some _ 12000 _ k n q.row rfl q.few z1 (by norm_num) (by norm_num)
    (by unfold Scores.rowTail; positivity) hl ht hr.own (Written.deep_of ample) hn
  obtain ⟨calls, same⟩ := recast _ (forms (Γ := Γ.exactly) C h.exactly some k n) (exactPlayer C h some (relay C A))
  obtain ⟨a, b⟩ := inner_of (N := N.relayed) hm (L := 2 ^ 18) (by norm_num) hR (calls _ _ (exact_calls some _ q.row hN'))
    (spoilt_le (Γ := Γ.exactly) goodMatrices q) (hy.trans (le_max_left _ (1 / 2 ^ 192)))
  rw [same (Looped.passes_eq (Γ := Γ.exactly) C h.exactly some k n q.row)] at a
  have f := figures_of hx q.row (Written.one_le_rate hR) ⟨z3, (loopedLack _ hx k n ample.2).2⟩
    (to_exactAt m p some _ hN' _ (by exact_mod_cast o1) (by exact_mod_cast o2) a) (b (le_max_right _ _))
  have w := u Γ κ C A N q.row q.few fit hN
  have T : Γ.row.T ≤ 17 := (Coin.rowSizes.2 _ q.row).corrupt.2.2.2
  have e {a b : ℕ} (ha : a ≤ 17) (c : N.relayed.Capped a b) :
      (ψ Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ) ≤ φ Γ C (relay C A) / 2 ^ (0.044 : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [engineAtCaps Γ κ C N fit c.1 (c.2.2.2.2.1.trans (Nat.mul_le_mul_right _ ha))])
      (by positivity)
  exact ⟨fun c => (e (by omega) c).trans (f.1 c), fun c => (e T c).trans (f.2 c)⟩

theorem fixedWhole : FixedWhole := fixedWholeAt (φ := forgery) middleDrawn atApproval

theorem on_scale {D : ℤ} (D0 : 0 < D) {x : ℝ} (h : ∃ m : ℤ, D * x = m) : x = round (D * x) / D := by
  obtain ⟨m, e⟩ := h
  rw [e, round_intCast, ← e, mul_div_cancel_left₀ _ (by positivity)]

theorem scaled_div {m n : ℕ} (n0 : 0 < n) (l : n ≤ m) (c : ℤ) : ∃ z : ℤ, (((Icc 1 m).lcm id : ℕ) : ℝ) * (c / n) = z := by
  obtain ⟨d, e⟩ : n ∣ (Icc 1 m).lcm id := dvd_lcm (f := id) (mem_Icc.2 ⟨n0, l⟩)
  exact ⟨d * c, by rw [e]; push_cast; field_simp⟩

theorem lcm_pos (m : ℕ) : 0 < (Icc 1 m).lcm id :=
  Nat.pos_of_ne_zero fun z => by obtain ⟨i, hi, e⟩ := Finset.lcm_eq_zero_iff.1 z; exact absurd (mem_Icc.1 hi).1 (by simp_all)

theorem sum_int {ι : Type} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, ∃ z : ℤ, c * f i = z) : ∃ z : ℤ, c * ∑ i ∈ s, f i = z := by
  choose! z hz using h
  exact ⟨∑ i ∈ s, z i, by rw [mul_sum, Int.cast_sum]; exact sum_congr rfl hz⟩

theorem ramp_scale {ρ : Row} {K : Ramp} {shape : Shape} {d} (hd : d ∈ (K.deal ρ shape).support) {T : Finset (Fin ρ.N)}
    (hT : #T = ρ.active) {i} (hi : i ∈ T) (j t) : ∃ m : ℤ, ((1024 * Ramp.scale ρ : ℤ) : ℝ) * (d.1.2 i T).rest j t = m := by
  have s0 : 0 < Ramp.scale ρ := lcm_pos _
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
  simp only [Ramp.Draw.store, if_pos hi, Ramp.Draw.part]
  obtain ⟨z, hz⟩ := sum_int (c := Ramp.scale ρ) {V : Sets ρ.N (ρ.active - 1) | i ∉ V.1}
    (f := fun V => (Pieces.coeff (w.piece V) j t : ℝ) / #(T \ V.1)) fun V hV => scaled_div
      (card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, (mem_filter.1 hV).2⟩⟩) (le_min ((card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)).trans (by
        rw [card_univ_diff, V.2, Fintype.card_fin, Ramp.holders]; omega)) ((card_le_card sdiff_subset).trans hT.le)) _
  generalize ((Ramp.scale ρ * Pieces.coeff _ j t + 2 ^ 19) / 2 ^ 20 : ℤ) = m
  refine ⟨z - m, ?_⟩
  have s1 : (Ramp.scale ρ : ℝ) ≠ 0 := by positivity
  rw [Int.cast_sub, ← hz]
  push_cast; field_simp

theorem fixedRamp : FixedRamp := by
  intro _ ρ h C U some R N k n K D shape ample ramp hC hU rate Γ κ A fit hN B
  have row := Written.row_of ample
  have pos : (K.deal ρ shape).toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨proper, key⟩ := (rampKey ρ h Scores.printed K shape C (7.2, 1.475) row
    ((rampRows.1 ρ row ramp).2.2.1 _ (by norm_num) le_rfl (by norm_num) le_rfl)).2 U hC hU
  have hp := proper Scores.printedHolds.2.1 ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have s0 : 0 < Ramp.scale ρ := lcm_pos _
  have D0 : 0 < D := by positivity
  have := fixedWhole Γ D _ κ C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (K.deal ρ shape) (AllPass ρ) R A N k n
    ⟨hp, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 (ramp_scale (mem_given hd) T.2 hi j t)⟩, Scores.printedTurns, fun _ => id⟩
    Scores.printedHolds.2.2 fit rate hN ample _ (key B).1
  have e : ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)).map (·.1) = (K.deal ρ shape).map fun d => K.seen U d.1 :=
      PMF.map_comp _ _ _
  exact e ▸ this

theorem fixedStock : FixedStock := by
  intro _ ρ h K C x some R N k n D _ ample few meet apart rate Γ κ A fit hN B
  have pos : K.deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨hp, same⟩ := stockKey.1 ρ h Scores.printed K C x (Written.row_of ample) few Scores.printedHolds.2.1 meet apart
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have D0 : 0 < D := Int.natCast_pos.2 (lcm_pos _)
  refine Eq.mp (congrArg _ ?_) (fixedWhole Γ D _ κ C (ownParts Γ C ()) some K.deal (AllPass ρ) R A N k n
    ⟨hp, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 ?_⟩, Scores.printedTurns, fun _ => id⟩ Scores.printedHolds.2.2 fit rate hN ample _
    ((JointTest.ends _ B).1 _))
  · exact congrArg₂ _ (same _) (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _))
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (mem_given hd)
  exact sum_int _ fun u hu => scaled_div (card_pos.2 (meet u _ T.2)) ((card_le_card inter_subset_left).trans T.2.le) _
end Pingo.Game.Programs
