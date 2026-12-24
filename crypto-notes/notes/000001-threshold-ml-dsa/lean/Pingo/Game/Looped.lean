import Pingo.Statement.ContentsWritten
import Pingo.Game.Looped.Recast
import Pingo.Game.Looped.Trial
import Pingo.Game.Join
import Pingo.Game.Stock
import Pingo.Game.Numbers
import JointTest.Nonce.Main
/-! The claims on forgery, with the tilted draw as a loop. -/
noncomputable section
namespace Pingo.Game.Looped
open Classical Finset Function Real Common Common.Threshold Coin Relation Scores Pingo.Looped JointTest
open scoped ENNReal

theorem capped_covers {β : Type} (p : PMF (Option β)) (last : PMF β) {M Z : ℝ} {n : ℕ} (M0 : 0 < M)
    (lo : 1 ≤ .ofReal M * ∑' y, p (some y)) (hi : .ofReal M * ∑' y, p (some y) ≤ .ofReal Z) (he : exp (-n / M) < 1) (x : β) :
    .ofReal M * p (some x) ≤ .ofReal (Z / (1 - exp (-n / M))) * capped p last n x := by
  have one : p none + ∑' y, p (some y) = 1 := by rw [← p.tsum_coe, tsum_option]
  have q : p none ≤ .ofReal (exp (-1 / M)) := by
    have a : ENNReal.ofReal (1 / M) ≤ ∑' y, p (some y) := by
      rw [ENNReal.ofReal_div_of_pos M0, ENNReal.ofReal_one, ENNReal.div_le_iff' (by simpa using M0) ENNReal.ofReal_ne_top]; exact lo
    refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add_right a _).trans_eq one)).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), neg_div]
    exact ENNReal.ofReal_le_ofReal (one_sub_le_exp_neg _)
  have qn : p none ^ n ≤ .ofReal (exp (-n / M)) := by
    rw [show -n / M = n * (-1 / M) by ring, exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le]; exact pow_le_pow_left' q _
  have t : .ofReal (1 - exp (-n / M)) * p (some x) ≤ (∑' y, p (some y)) * capped p last n x := by
    rw [← ENNReal.add_le_add_iff_right (a := .ofReal (exp (-n / M)) * p (some x))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top _)), ← add_mul,
      ← ENNReal.ofReal_add (sub_pos.2 he).le (exp_pos _).le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
    exact (capped_ge p last x n).trans (add_le_add_right (mul_le_mul_left qn _) _)
  rw [ENNReal.ofReal_div_of_pos (sub_pos.2 he), ENNReal.mul_comm_div, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (.inl (by simpa using he)) (.inl ENNReal.ofReal_ne_top), mul_assoc, mul_comm (p _)]
  exact (mul_le_mul_right t _).trans ((mul_assoc ..).symm.trans_le (mul_le_mul_left hi _))

theorem meets_recast {T : Test} (F : Forms T) {good n} (m : T.Meets good n) (p : F.passes = T.passes) (s : F.safe = T.safe) {Z : ℝ}
    (hZ : 1 ≤ Z) (t : ∀ A e c, Fit c → ∀ ω v, T.toss A ω * (T.total A).map (·.1) v ≤ .ofReal Z * F.tilted A e c (ω, v) ∧
      (F.safe A e ω c v → T.toss A ω * T.top A v ≤ .ofReal Z * F.tilted A e c (ω, v))) :
    F.test.Meets good { n with Z := Z } :=
  ⟨⟨m.ranges.1, hZ, m.ranges.2.2⟩, m.crews, m.sums, m.even, m.flat, m.shown, m.release,
    fun A e c hc => by simpa only [p, s] using m.tail A e c hc, t⟩

variable {Γ : Family} (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (k n : ℕ)

theorem passes_eq (hr : Lasting.OnLine Γ.row) : (forms C h some k n).passes = (test Γ C h some).passes := by
  funext A e ω c v s
  simp only [forms, (closedEnds_on Γ C A e ω c hr.tuned).1]

theorem safe_eq (hr : Lasting.OnLine Γ.row) : (forms C h some k n).safe = (test Γ C h some).safe := by
  funext A e ω c v
  obtain ⟨-, a, b⟩ := closedEnds_on Γ C A e ω c hr.tuned
  exact propext ⟨fun s => ⟨a.1 s.1, (b s.1).1 ▸ s.2.1, (b s.1).2.1 ▸ s.2.2⟩,
    fun s => ⟨a.2 s.1, (b (a.2 s.1)).1 ▸ s.2.1, (b (a.2 s.1)).2.1 ▸ s.2.2⟩⟩

theorem trial_le {A : Team Γ} {e c} {Z : ℝ} (hr : Lasting.OnLine Γ.row) (hZ : 1 ≤ Z) (hn : 0 < n)
    (lack : mean (unif (Party Γ → Γ.tw.W)) (fun ω => ∑' v, lackAt C A e ω c v) ≤ .ofReal (Z - 1)) (x) :
    (1 + 2⁻¹ ^ 90) * ((2 ^ k + 1) * trial C A e c k (.some x)) ≤
      .ofReal (Z * price k n) * capped (trial C A e c k) (ordinary C A) n x := by
  have M : ENNReal.ofReal (2 ^ k + 1) = 2 ^ k + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  have lo : 1 ≤ ENNReal.ofReal (2 ^ k + 1) * ∑' y, trial C A e c k (.some y) := by
    rw [M, ← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum fun y => (covers_on Γ C A e c k y.1 y.2 hr).1)
    simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hi : ENNReal.ofReal (2 ^ k + 1) * ∑' y, trial C A e c k (.some y) ≤ .ofReal Z := by
    rw [M, ← ENNReal.tsum_mul_left, show Z = 1 + (Z - 1) by ring, ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hZ), ENNReal.ofReal_one]
    refine (ENNReal.tsum_le_tsum (g := tilt C A e c) fun ⟨ω, v⟩ => (covers_on Γ C A e c k ω v hr).2.1).trans ?_
    rw [Scores.Proof.tsum_tilt]
    exact add_le_add_right lack 1
  rw [← M, price, show ∀ a b : ℝ, Z * (a / b) = a * (Z / b) from fun a b => by ring, ENNReal.ofReal_mul (by positivity), mul_assoc,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (capped_covers _ _ (by positivity) lo hi (sub_pos.1 (one_le_price k hn).1) x) _

theorem loopedMeets : LoopedMeets := fun Γ C h some Z α t k n hr hd hC hZ a2 a28 ht lacks tails nb deep hn => by
  refine meets_recast _ (Scores.Proof.meets Γ C h some Z α t hr hd hC hZ a2 a28 ht lacks tails) (passes_eq C h some k n hr)
    (safe_eq C h some k n hr) (one_le_mul_of_one_le_of_one_le hZ (one_le_price k hn).2) fun A e c hc ω v => ?_
  have key := trial_le C k n hr hZ hn (lacks A e c hc) (ω, v)
  obtain ⟨lo, -, cover⟩ := covers Γ C A e c k ω v hr
  refine ⟨le_trans ?_ key, fun s => (cover hC nb deep s).trans key⟩
  rw [Scores.Proof.total_eq, Scores.Proof.map_fst_flaggedTotal]
  exact lo.trans (le_mul_of_one_le_left' le_self_add)

theorem loopedCalls_of (c : ReductionCalls) : LoopedCalls := fun Γ C h some A N L k n hr hN =>
  JointTest.forgerCalls _ ⟨N.a, N.r, L⟩ _ _ _ ((recast _ (forms C h some k n) _).1 _ _ (c Γ C h some A N hr hN))

theorem toKeyOnlyLoopedAt_of {φ} (m : Contents.MiddleAt φ) (c : ReductionCalls) : Contents.ToKeyOnlyLoopedAt φ := by
  intro Γ C h some deal pass R Z t α α' A N L k n hp hR hN h2 h12 h2' h28 hL hZ ht hl htl deep hn x h4
  have h1 := m Γ C h some _ A N L α hp hN h2 h12
  have hm := loopedMeets Γ C h some Z α' t k n hp.row hp.draws hp.few hZ h2' h28 ht hl htl (fun w v y =>
    ((hp.twists w).2 v y).trans (mul_le_mul_of_nonneg_right (by norm_num [Squares.close, near]) (norm_nonneg y))) deep hn
  obtain ⟨calls, same⟩ := recast _ (forms C h some k n) (reduction C h some A)
  have h3 := JointTest.forges _ _ _ ⟨N.a, N.r, L⟩ deal pass R _ N.calls N.acts hm hL hR (calls _ _ (c Γ C h some A N hp.row hN))
  rw [same (passes_eq C h some k n hp.row)] at h3
  have h5 := spoilt_le JointTest.goodMatrices hp
  set Z' := Z * price k n
  have hR0 : 0 ≤ R := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})) (not_le.1 hn).le
    linarith
  have hk : 0 ≤ (figures Γ.row Z' α' t).k := zero_le_one.trans hm.ranges.1
  have hM : 0 ≤ (figures Γ.row Z' α' t).M := zero_le_one.trans hm.ranges.2.2.2.1
  have hlf : 0 ≤ loopFactor (figures Γ.row Z' α' t) L := by
    unfold loopFactor smoothFactor
    have : exp (-L / 1025) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 L.cast_nonneg) (by norm_num))
    have h1 := hm.ranges.2.2.2.2.2.1; have h2 := hm.ranges.2.2.2.2.2.2.1
    exact div_nonneg (pow_nonneg (div_nonneg (by linarith) (by linarith)) _) (by linarith)
  have hko : 0 ≤ keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forgerLooped C h some A N L k n) := ENNReal.toReal_nonneg
  have hf0 : 0 ≤ (test Γ C h some).forgery ⟨N.a, N.r, L⟩ (given deal pass) (reduction C h some A) := ENNReal.toReal_nonneg
  have e1 : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have e2 : 0 ≤ 1 - 1 / α' := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rpow_le_rpow hf0 (h3.trans ?_) e1) (exp_nonneg _)))
  exact add_le_add (add_le_add (add_le_add h5 le_rfl) le_rfl) (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (mul_nonneg (mul_nonneg (pow_nonneg hlf _) hR0) (add_nonneg hko (div_nonneg (sq_nonneg _)
      (pow_nonneg zero_le_two _)))) (mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) (mul_nonneg (pow_nonneg hlf _) hR0)) e2)
    (mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans hm.ranges.2.1) (pow_nonneg hk _)) _) (rpow_nonneg hM _)))
theorem toKeyOnlyLooped_of (m : Middle) (c : ReductionCalls) : ToKeyOnlyLooped := toKeyOnlyLoopedAt_of (φ := forgery) m c

theorem stockLooped_of (u : ToKeyOnlyLooped) : StockLooped := by
  intro ρ h tw K C x some R Z t α α' N L k n row few fit meet apart rate Γ A hN h2 h12 h2' h28 hL hZ ht hl htl deep hn B
  have pos : K.deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨proper, same⟩ := stockKey.1 ρ h tw K C x row few fit meet apart ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have := u Γ C (ownParts Γ C ()) some K.deal (AllPass ρ) R Z t α α' A N L k n proper rate hN h2 h12 h2' h28 hL hZ ht hl htl deep hn
    _ ((JointTest.ends _ _).1 _)
  exact this.trans_eq (congrArg _ (congrArg₂ _ (same _) (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _))))

theorem loopedInNumbers_of (u : ToKeyOnlyLooped) : LoopedInNumbers := by
  intro Γ C h some deal pass R Z t A N x k n hx hp hR hN hZ hl ht deep hn B seen y
  have R1 : 1 ≤ R := by
    have a : (deal.toOuterMeasure {d | pass d}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
      exact (ENNReal.tsum_le_tsum fun d => Set.indicator_le_self _ _ d).trans_eq deal.tsum_coe)
    have b := ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})
    have R0 : 0 ≤ R := by
      by_contra n
      linarith [mul_nonpos_of_nonneg_of_nonpos b (not_le.1 n).le]
    linarith [mul_le_of_le_one_left R0 a]
  have hy : 1 / 2 ^ 192 ≤ y := le_max_right _ _
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have key {h' p : ℕ} (c : N.Within (Γ.row, x) h' p (Z * price k n) t) : forgery Γ C A ≤ N.boundAt (Γ.row, x) R (Z * price k n) t y :=
    u Γ C h some deal pass R Z t x.order 12000 A N (2 ^ 18) k n hp hR hN (by exact_mod_cast o1) (by exact_mod_cast o2) (by norm_num)
      (by norm_num) (by norm_num) hZ c.tail.1 hl ht deep hn y (((JointTest.ends _ B).1 seen).trans (le_max_left _ _))
  refine ⟨fun c => (key c).trans ((wholeBound _ hx).2 N R _ t y c R1 hy), fun c => (key c).trans ?_⟩
  obtain ⟨b1, b2, -⟩ := wideBound _ hx N R _ t c R1
  exact (parts_at hx c R1 (le_trans (by positivity) hy)).trans (add_le_add b1 (b2 y hy))
end Pingo.Game.Looped
