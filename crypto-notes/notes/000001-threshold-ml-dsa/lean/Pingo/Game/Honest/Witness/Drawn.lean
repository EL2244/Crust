import Pingo.Game.Honest.ExactWitness
import Pingo.Game.Honest.Witness.Ball
import JointTest.Witness.Nonce

/-! # Pingo, an honest run: values that exact draws can take

The rounded direction can lie on an axis, and the nonce can be any vector with a good image. All later draws come from one real
direction and radius. -/
noncomputable section
namespace Pingo.Honest.Keyed
open Classical Finset Function MeasureTheory
open Common JointTest.Proof
open JointTest hiding real
open Pingo.Coin (Row rows delta)
open Relation (Leaf)
open scoped ENNReal Matrix

section Look
variable {X β : Type} [MeasurableSpace X] [Countable β] [Inhabited β] {μ : Measure X} [IsProbabilityMeasure μ] {k : X → PMF β}
  (hk : ∀ b, Measurable fun x => k x b)
include hk
omit [Countable β] [IsProbabilityMeasure μ] in
theorem look_mem {r : β × Measure X} (h : r ∈ (look μ k).support) : ∀ᵐ x ∂r.2, r.1 ∈ (k x).support := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact Measure.ae_smul_measure ((ae_withDensity_iff (hk b)).2 (.of_forall fun _ => id)) _
theorem mem_look {b : β} (h : μ {x | b ∈ (k x).support} ≠ 0) : (b, posterior μ k b) ∈ (look μ k).support :=
  (PMF.mem_support_map_iff ..).2 ⟨b, fun z => h ((lintegral_eq_zero_iff (hk b)).1 ((mix_apply μ hk b).symm.trans z)), rfl⟩
end Look

/-- The leaf: the direction on the second axis, and the largest `u`. -/
def axis : Leaf → ℤ | .dir t => if t = 1 then 8192 else 0 | .u => 2 ^ 32 - 1
variable {r : Row} {tw : Twists} {A : Mat} {x : Part} {w : tw.W} {c : Challenge}

theorem sphere_ball {n : ℕ} {u : Glaze.Vec n} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) : Glaze.sphereLaw n (Metric.ball u ε) ≠ 0 := by
  rw [Glaze.sphereLaw, Measure.smul_apply, Measure.map_apply measurable_subtype_coe measurableSet_ball, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) ((Metric.isOpen_ball.preimage continuous_subtype_val).measure_ne_zero _
    ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, (Metric.mem_ball_self hε : u ∈ _)⟩)
theorem axis_near {v : Glaze.Vec 257} (h : v ∈ Metric.ball (EuclideanSpace.single 1 1) (1 / 2 ^ 15)) :
    (fun t => axis (.dir t)) ∈ (Squares.direction fun t => ⌊2 ^ 80 * v t⌋).support := by
  refine (PMF.mem_support_map_iff ..).2 ⟨fun _ => ⟨2 ^ 31, by norm_num⟩, PMF.mem_support_uniformOfFintype _, funext fun t => ?_⟩
  have n := abs_lt.1 ((PiLp.norm_apply_le (v - EuclideanSpace.single 1 1) t).trans_lt (dist_eq_norm v _ ▸ Metric.mem_ball.1 h))
  have e : (v - EuclideanSpace.single 1 1 : Glaze.Vec 257) t = v t - (axis (.dir t) : ℝ) / 8192 := by
    simp only [axis, PiLp.sub_apply, EuclideanSpace.single_apply]; split_ifs <;> simp
  rw [e] at n
  have a : 2 ^ 67 * axis (.dir t) - 2 ^ 65 ≤ ⌊2 ^ 80 * v t⌋ := Int.le_floor.2 (by push_cast; linarith [n.1])
  have b : ⌊2 ^ 80 * v t⌋ < 2 ^ 67 * axis (.dir t) + 2 ^ 65 := Int.floor_lt.2 (by push_cast; linarith [n.2])
  simp only [Squares.rounded]
  omega
theorem fix_axis : ∃ h : Held, (axis, h) ∈ (exact r tw).fix.support ∧ IsProbabilityMeasure h.2 ∧ ∀ᵐ z ∂h.2, z.2 = 0 := by
  haveI := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  have m := mem_look (μ := Glaze.sphereLaw 257) Scores.Proof.measurable_direction (b := fun t => axis (.dir t))
    fun z => sphere_ball (u := EuclideanSpace.single 1 1) (by simp) (by positivity) (measure_mono_null (fun _ => axis_near) z)
  haveI := look_prob _ Scores.Proof.measurable_direction _ m
  refine ⟨(.refl _ _, (posterior _ _ _).map (·, 0)), (PMF.mem_support_bind_iff ..).2 ⟨2 ^ 32 - 1,
    (PMF.mem_support_map_iff ..).2 ⟨Fin.last _, PMF.mem_support_uniformOfFintype _, by simp⟩,
    (PMF.mem_support_bind_iff ..).2 ⟨_, m, (PMF.mem_support_pure_iff ..).2 (Prod.ext (funext fun e => by cases e <;> rfl) rfl)⟩⟩,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, (ae_map_iff (by fun_prop) (measurable_snd (measurableSet_singleton 0))).2 (.of_forall fun _ => rfl)⟩

/-! ## The nonce -/
/-- Each integer vector has a positive mass before the test on its image. -/
def Full (r : Row) (x : Part) : Prop := ∀ u y, y ∈ (Lattice.gaussMat (noise (x.party r 0))⁻¹ u).support
theorem full_of (hr : r ∈ rows) (hx : x.Passes r) : Full r x := fun u y => by
  obtain ⟨B, hB⟩ := JointTest.Witness.good_exists
  obtain ⟨-, pos, smooth⟩ := Scores.Proof.honest_zero hr hB hx
  refine support_given_subset (test := fun y => (images B).image y ∈ (univ : Finset _)) ?_
  rw [PMF.mem_support_iff, given_apply' pos smooth (by norm_num) univ_nonempty, if_pos (mem_univ _)]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (normal_pos pos _)).ne' (ENNReal.inv_ne_zero.2 (over_ne smooth (by norm_num) univ_nonempty u).2)
theorem mem_given {β : Type} {p : PMF β} {test : β → Prop} {y} (h : y ∈ p.support) (t : test y) : y ∈ (given p test).support := by
  rw [PMF.mem_support_iff, given_apply (event_ne_zero_iff.2 ⟨y, t, h⟩), if_pos t]
  exact mul_ne_zero h (ENNReal.inv_ne_zero.2 (mean_ind _ _ ▸ mean_ind_ne_top _ _))
instance radius_prob (v : ℤ) : IsProbabilityMeasure (radiusLaw (Scores.shell v)) := Scores.Proof.within'_prob _ (Scores.Proof.shell_lt v)
instance first_prob (μ : Measure (Glaze.Vec 257 × ℝ)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map Prod.fst) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
theorem reads_nonce (O) (y) : Measurable fun z => nonceLaw (images A) (x.party r 0) (latentOf O z) y :=
  (measurable_nonce _ _ y).comp (Scores.Proof.measurable_latentOf _)
theorem reads_score (O) (n) : Measurable fun z => Scores.scoreLaw ((x.party r c).padded (latentOf O z)) n :=
  ((Scores.Proof.measurable_scoreLaw n).comp (Scores.Proof.measurable_padded _)).comp (Scores.Proof.measurable_latentOf _)
theorem commit_any (hx : Full r x) {y : Nonce} (hy : ∀ i, image A (parts y) i ≠ -1) (e) (h : Held) [IsProbabilityMeasure h.2] :
    ∃ h' : Held, (y, h') ∈ ((exact r tw).commit A x w e h).support ∧ IsProbabilityMeasure h'.2 := by
  have m := mem_look (μ := (h.2.map Prod.fst).prod (radiusLaw (Scores.shell (Scores.rank (e .u) (tw.shift w)))))
    (reads_nonce (A := A) (x := x) (r := r) (tw.turn w)) (b := y) (by
      refine (congrArg _ (Set.eq_univ_of_forall fun z => ?_)).trans_ne (measure_univ.trans_ne one_ne_zero)
      exact mem_given (hx _ y) (by simpa [images] using hy))
  exact ⟨(tw.turn w, _), (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, look_prob _ (reads_nonce _) _ m⟩
theorem score_any (h : Held) [IsProbabilityMeasure h.2] : ∃ n ∈ ((exact r tw).score x c h).support,
    IsProbabilityMeasure (n.2 : Held).2 ∧ ∀ P : Glaze.Vec 257 × ℝ → Prop, (∀ᵐ z ∂h.2, P z) → ∀ᵐ z ∂(n.2 : Held).2, P z := by
  obtain ⟨n, m⟩ := (look h.2 fun z => Scores.scoreLaw ((x.party r c).padded (latentOf h.1 z))).support_nonempty
  exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨n, m, rfl⟩, look_prob _ (reads_score _) _ m, fun _ => look_ae m⟩

/-! ## One real draw behind all values -/
theorem origin {e h y h' n h''} (he : (e, h) ∈ (exact r tw).fix.support) (hy : (y, h') ∈ ((exact r tw).commit A x w e h).support)
    (hn : (n, h'') ∈ ((exact r tw).score x c h').support) : IsProbabilityMeasure (h'' : Held).2 ∧ ∀ᵐ z ∂(h'' : Held).2,
      ‖z.1‖ = 1 ∧ (fun t => e (.dir t)) ∈ (Squares.direction fun t => ⌊2 ^ 80 * z.1 t⌋).support ∧
      z.2 ∈ Set.Ioc (max 8 (Scores.edge 257 (Scores.shell (Scores.rank (e .u) (tw.shift w)))))
        (Scores.reach 257 (Scores.shell (Scores.rank (e .u) (tw.shift w)))) ∧
      n ∈ (Scores.scoreLaw ((x.party r c).padded (latentOf (tw.turn w) z))).support := by
  haveI := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  obtain ⟨u, hu, ha⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨a', ha', ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 ha)
  obtain ⟨y', hy', e₁⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
  obtain ⟨n', hn', e₂⟩ := (PMF.mem_support_map_iff ..).1 hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  haveI := look_prob _ Scores.Proof.measurable_direction a' ha'
  have back : (a'.2.map (·, (0 : ℝ))).map Prod.fst = a'.2 := by
    rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
  dsimp only at hy' hn' ⊢
  rw [back] at hy'
  haveI := look_prob _ (reads_nonce _) y' hy'
  have s₁ := (look_ae ha' (Glaze.sphereLaw_ae_norm 257)).and (look_mem Scores.Proof.measurable_direction ha')
  have s₂ := look_ae hn' (look_ae hy' ((measurePreserving_fst.quasiMeasurePreserving.ae s₁).and
    (measurePreserving_snd.quasiMeasurePreserving.ae (ProbabilityTheory.ae_cond_mem (μ := Glaze.chiLaw 257) measurableSet_Ioc))))
  exact ⟨look_prob _ (reads_score _) n' hn', (s₂.and (look_mem (reads_score _) hn')).mono fun z k => ⟨k.1.1.1, k.1.1.2, k.1.2, k.2⟩⟩

/-! ## The test of Entries passes at each radius -/
open Pingo.Witness Toy Squares Relation
open scoped RealInnerProductSpace
theorem spin_flat (k) : spin c (Relation.whole (flat 0)) k = c k * 6000 := by
  have e : Relation.whole (flat 0) = Pi.single 0 (6000 : ℤ) := funext fun m => by
    have := m.2
    simp only [Relation.whole, flat, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega
  rw [e, spin, sum_eq_single 0 (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp)]; simp
theorem inner_le {n : ℕ} (k e : Glaze.Vec n) {b : ℝ} (h : ∀ t, |e t| ≤ b) : |⟪k, e⟫| ≤ (∑ t, |k t|) * b := by
  rw [inner_eq, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by rw [abs_mul]; gcongr; exact h t)
theorem axis_passes (hr : r ∈ rows) (hx : x.Passes r) (hκ : x.kappa = flat 0) {w : still.W} {h y h' n h'' ϱ}
    (he : (axis, h) ∈ (exact r still).fix.support) (hy : (y, h') ∈ ((exact r still).commit A x w axis h).support)
    (hn : (n, h'') ∈ ((exact r still).score x challenge h').support) (hϱ : ϱ ∈ ((exact r still).radius h'').support) (sums) {s}
    (sent : s = Coin.shown n (∑ l : Fin 13, 2 ^ l.val * (sums l % 2) : ℤ)) :
    (⟨x.kappa, fun t => axis (.dir t), axis .u, ϱ, n, sums⟩ : Secrets).Passes r ⟨challenge, still.matrix w, still.shift w, s⟩ ∧
      -4 ≤ n ∧ n ≤ 1 := by
  obtain ⟨_, ae⟩ := origin he hy hn
  obtain ⟨⟨v, l⟩, ⟨n1, da, sh, sc⟩, e⟩ := mem_mix (measurable_pure (Int.measurable_floor.comp (by fun_prop))) hϱ ae
  obtain rfl := (PMF.mem_support_pure_iff ..).1 e
  let P : Relation.Public := ⟨challenge, still.matrix w, still.shift w, s⟩
  let E : Exact := ⟨x.kappa, v, axis .u, l, n, sums⟩
  have d : E.Drawn r P (still.turn w) (Scores.reach 257) (x.party r P.c) := by
    refine ⟨⟨rfl, rfl, rfl⟩, room_of hx fit, n1, ⟨le_trans ?_ sh.1.le, sh.2⟩, ((Scores.Proof.rounding _).2.1 n sc).le,
      by simp [E, axis], (still_fit w).1, sent⟩
    rw [show E.shell P = 0 from show Scores.shell (Scores.rank (2 ^ 32 - 1) 0) = 0 by decide +kernel, if_pos rfl]
    exact max_le (le_max_left ..) (le_max_of_le_left (by norm_num))
  have core := Exact.core Scores.Proof.ends' d
  obtain ⟨u, -, da⟩ := (PMF.mem_support_map_iff ..).1 da
  have near t := (tail_proof E.hat).2 u t
  rw [show Squares.rounded E.hat u = _ from da] at near
  set z := (E.draws (still.turn w)).withScore n fun t => axis (.dir t)
  have key (k : Fin 256) : z.key r P k.castSucc = challenge k * 6000 := by
    rw [Secrets.key, Fin.snoc_castSucc, Secrets.kc, show z.kappa = flat 0 from hκ, spin_flat]
  have err t : |(real (fun t => axis (.dir t)) - (2 ^ 67 : ℝ)⁻¹ • real E.hat) t| ≤ 1.001 := by
    simp only [real, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact (near t).le.trans (by norm_num)
  have τ : (7.47 : ℝ) ≤ 7.47 + √257 / 2 ^ 32 := le_add_of_nonneg_right (by positivity)
  have pass : z.Passes r P := by
    have nr : Near close P.matrix (still.turn w) := (still_fit w).2 fun f => f
    refine core.passes (a := fun t => axis (.dir t)) (allTuned r hr) Scores.Proof.ends' nr near ((inner_le _ _ err).trans ?_) ?_
    · have one t : |(E.draws (still.turn w)).unit t| ≤ (if t = 1 then 1 else 0) + 1 / 8000 := by
        split_ifs with q
        · exact (core.unit.2 t).trans (by norm_num)
        have := abs_lt.1 (near t)
        simp only [axis, if_neg q] at this
        show |(2 ^ 80 : ℝ)⁻¹ * E.hat t| ≤ _
        rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
      have all := sum_le_sum fun t (_ : t ∈ univ) => one t
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
      have := (abs_le.1 core.unit.1).1
      norm_num at this all
      nlinarith
    · have bk (k : Glaze.Vec 257) : back P.matrix k = k := by
        ext t; simp [back, P, Witness.still, ite_div, ite_mul]; norm_num
      rw [bk]
      refine (inner_le _ _ err).trans ?_
      have p0 : (0 : ℝ) ≤ z.pad r P := by exact_mod_cast (Secrets.pad_mem (core.honest Scores.Proof.ends' _)).1
      have sq k : |(challenge k : ℝ)| = challenge k ^ 2 := by
        have := abs_le.1 (fit.2.2 k)
        rcases (by omega : challenge k = -1 ∨ challenge k = 0 ∨ challenge k = 1) with e | e | e <;> simp [e]
      have c49 : ∑ k, (challenge k : ℝ) ^ 2 = 49 := by exact_mod_cast fit.1
      have last : z.key r P (Fin.last 256) = z.pad r P := Fin.snoc_last ..
      have l1 : ∑ t, |real (z.key r P) t| = 294000 + z.pad r P := by
        simp only [Fin.sum_univ_castSucc (n := 256), real, key, last, abs_of_nonneg p0]
        push_cast
        simp only [abs_mul, sq, ← sum_mul, c49]; norm_num
      have l2 : ‖real (z.key r P)‖ ^ 2 = 49 * 6000 ^ 2 + z.pad r P ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256), real, key, last]
        push_cast
        simp only [mul_pow, ← sum_mul, c49]
      rw [l1]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right τ (norm_nonneg _))
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, mul_pow, l2]
      nlinarith [sq_nonneg (7 * (z.pad r P : ℝ) - 42000)]
  have prod : z.product r P = 0 := sum_eq_zero fun i _ => by
    by_cases q : i = 1
    · subst q; rw [show z.key r P 1 = _ from key 1, show challenge 1 = 0 by decide +kernel]; simp
    · simp [P, Witness.still, z, Draws.withScore, axis, q]
  have gap := abs_le.1 pass.2.2
  rw [Secrets.gap, prod, show z.n = n from rfl] at gap
  have f : ∀ r ∈ rows, r.half + r.theta < 5 * 2 ^ 63 ∧ r.theta < 2 * 2 ^ 63 := by decide +kernel
  have := f r hr
  exact ⟨pass, by omega, by omega⟩
end Pingo.Honest.Keyed
