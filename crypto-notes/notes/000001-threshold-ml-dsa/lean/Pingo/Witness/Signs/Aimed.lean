import Pingo.Game.Honest.Witness.Keyed

/-! # Pingo: a direction at which the test of Entries passes under each rotation

For a rotation `O` some unit vector with three entries is sent to a vector that is orthogonal to the challenge and to the last axis. Its rounding has a small
product with each constant `κ`, so the test passes at each radius once the score comes from a direction near it. -/
noncomputable section
namespace Pingo.Honest.Keyed.Aimed
open Classical Finset Function MeasureTheory Common Toy JointTest.Proof Squares Pingo.Relation
open JointTest hiding real
open Pingo.Coin (Row rows delta varpi)
open scoped ENNReal RealInnerProductSpace

/-- `κ` is a constant that is not negative. -/
def Level (x : Part) : Prop := (∀ t, t ≠ 0 → x.kappa t = 0) ∧ 0 ≤ x.kappa 0
theorem Level.spin {x : Part} (h : Level x) (c : Challenge) (k) : Relation.spin c (Relation.whole x.kappa) k = c k * x.kappa 0 := by
  rw [Relation.spin, sum_eq_single 0 (fun m _ hm => ?_) (by simp)]
  · simp [Relation.whole]
  have : m.val ≠ 0 := fun e => hm (Fin.ext e)
  unfold Relation.whole
  split_ifs <;> first | exact mul_zero _ | rw [h.1 _ fun e => by have := congrArg Fin.val e; simp at this; omega]; simp
theorem kappa_small {ρ : Row} (hr : ρ ∈ rows) {x : Part} (ok : x.Passes ρ) (t) : |x.kappa t| ≤ 2 ^ (14 + 4) :=
  ((Squares.room _ _ ok).2.2.2.1 (Relation.allTuned _ hr).deviation t).le

abbrev Turn := Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257
/-- The unit vector `v` has three entries, and `O v` is orthogonal to the challenge and to the last axis. -/
structure Aims (O : Turn) (v : Glaze.Vec 257) : Prop where
  (unit : ‖v‖ = 1) (short : ∀ t : Fin 254, v (t.natAdd 3) = 0)
  (across : ∑ k : Fin 256, (challenge k : ℝ) * O v k.castSucc = 0) (last : O v (Fin.last 256) = 0)
theorem aims (O : Turn) : ∃ v, Aims O v := by
  let f : Glaze.Vec 257 →ₗ[ℝ] ℝ × ℝ × (Fin 254 → ℝ) :=
    { toFun v := (∑ k : Fin 256, (challenge k : ℝ) * O v k.castSucc, O v (Fin.last 256), fun t => v (t.natAdd 3))
      map_add' x y := by ext <;> simp [mul_add, sum_add_distrib]
      map_smul' c x := by ext <;> simp [mul_sum, mul_left_comm] }
  obtain ⟨x, hx, ne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp))
  have e := (LinearMap.ker f).smul_mem ‖x‖⁻¹ hx
  exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm ne, congrFun (congrArg (·.2.2) e), congrArg (·.1) e, congrArg (·.2.1) e⟩
variable {O : Turn} {v : Glaze.Vec 257}
theorem Aims.perp (h : Aims O v) {k : Glaze.Vec 257} {a : ℝ} (e : ∀ t : Fin 256, k t.castSucc = challenge t * a) (x) :
    ∀ b : ℝ, |⟪k, O x⟫| ≤ ‖k‖ * ‖x - b • v‖ := fun b => by
  have z : ⟪k, O v⟫ = 0 := by
    rw [inner_eq, Fin.sum_univ_castSucc, h.last, mul_zero, add_zero]
    simp only [e, mul_right_comm _ a, ← sum_mul, h.across, zero_mul]
  have := abs_real_inner_le_norm k (O (x - b • v))
  rwa [O.norm_map, map_sub, map_smul, inner_sub_right, inner_smul_right, z, mul_zero, sub_zero] at this
/-- The leaf: the rounded direction, and the largest `u`. -/
def aim (v : Glaze.Vec 257) : Leaf → ℤ | .dir t => round (8192 * v t) | .u => 2 ^ 32 - 1
theorem Aims.near (h : Aims O v) : ‖real (fun t => aim v (.dir t)) - (8192 : ℝ) • v‖ ≤ 0.9 := by
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  have one t : (real (fun t => aim v (.dir t)) - (8192 : ℝ) • v) t ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by
    have := (abs_le.1 (abs_sub_round (8192 * v t))).2; simp only [real, aim, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith) (by
    have := (abs_le.1 (abs_sub_round (8192 * v t))).1; simp only [real, aim, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add (a := 3) (b := 254), sum_eq_zero (s := univ (α := Fin 254)) fun t _ => by
    simp [real, aim, h.short], Fin.sum_univ_three]
  linarith [one (Fin.castAdd 254 0), one (Fin.castAdd 254 1), one (Fin.castAdd 254 2)]
/-- The directions near `v`. -/
abbrev Around (v : Glaze.Vec 257) := Metric.ball v (1 / 2 ^ 21)
theorem aim_near {x : Glaze.Vec 257} (h : x ∈ Around v) : (fun t => aim v (.dir t)) ∈ (Squares.direction fun t => ⌊2 ^ 80 * x t⌋).support := by
  have k t : 2 ^ 67 * aim v (.dir t) - 3 * 2 ^ 65 ≤ ⌊2 ^ 80 * x t⌋ ∧ ⌊2 ^ 80 * x t⌋ < 2 ^ 67 * aim v (.dir t) + 3 * 2 ^ 65 := by
    have n := abs_lt.1 ((PiLp.norm_apply_le (x - v) t).trans_lt (dist_eq_norm x v ▸ Metric.mem_ball.1 h))
    have r := abs_le.1 (abs_sub_round (8192 * v t))
    rw [PiLp.sub_apply] at n
    exact ⟨Int.le_floor.2 (by simp only [aim]; push_cast; linarith [n.1, r.1]), Int.floor_lt.2 (by simp only [aim]; push_cast; linarith [n.2, r.2])⟩
  refine (PMF.mem_support_map_iff ..).2 ⟨fun t => ⟨(2 ^ 32 * aim v (.dir t) - ⌊2 ^ 80 * x t⌋ / 2 ^ 35).toNat, by have := k t; omega⟩,
    PMF.mem_support_uniformOfFintype _, funext fun t => ?_⟩
  have := k t
  simp only [Squares.rounded]
  omega

/-! ## Draws that keep these directions possible -/
theorem posterior_pos {X β : Type} [MeasurableSpace X] [Inhabited β] {μ : Measure X} {k : X → PMF β} (hk : ∀ b, Measurable fun x => k x b)
    {b} {s : Set X} (h : μ ({x | b ∈ (k x).support} ∩ s) ≠ 0) : posterior μ k b s ≠ 0 :=
  mul_ne_zero (ENNReal.inv_ne_zero.2 (PMF.apply_ne_top _ _)) fun z => h ((withDensity_apply_eq_zero' (hk b).aemeasurable).1 z)
variable {r : Row} {tw : Twists} {A : Mat} {x : Part} {w : tw.W} {c : Challenge}
theorem fix_aim (u : ‖v‖ = 1) : ∃ h : Held, (aim v, h) ∈ (exact r tw).fix.support ∧ IsProbabilityMeasure h.2 ∧
    h.2 (Prod.fst ⁻¹' Around v) ≠ 0 ∧ ∀ᵐ z ∂h.2, z.2 = 0 := by
  have := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  have p := sphere_ball u (ε := 1 / 2 ^ 21) (by positivity)
  have m := mem_look (μ := Glaze.sphereLaw 257) Scores.Proof.measurable_direction (b := fun t => aim v (.dir t))
    fun z => p (measure_mono_null (fun _ => aim_near) z)
  have := look_prob _ Scores.Proof.measurable_direction _ m
  refine ⟨(.refl _ _, (posterior _ _ _).map (·, 0)), (PMF.mem_support_bind_iff ..).2 ⟨2 ^ 32 - 1,
    (PMF.mem_support_map_iff ..).2 ⟨Fin.last _, PMF.mem_support_uniformOfFintype _, by simp⟩,
    (PMF.mem_support_bind_iff ..).2 ⟨_, m, (PMF.mem_support_pure_iff ..).2 (Prod.ext (funext fun e => by cases e <;> rfl) rfl)⟩⟩,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, ?_,
    (ae_map_iff (by fun_prop) (measurable_snd (measurableSet_singleton 0))).2 (.of_forall fun _ => rfl)⟩
  rw [Measure.map_apply (by fun_prop) (measurable_fst measurableSet_ball)]
  exact posterior_pos Scores.Proof.measurable_direction fun z => p (measure_mono_null (fun _ h => Set.mem_inter (aim_near h) h) z)
theorem commit_aim (hx : Full r x) {y : Nonce} (hy : ∀ i, image A (parts y) i ≠ -1) (e) (h : Held) [IsProbabilityMeasure h.2]
    (p : h.2 (Prod.fst ⁻¹' Around v) ≠ 0) : ∃ h' : Held, (y, h') ∈ ((exact r tw).commit A x w e h).support ∧ IsProbabilityMeasure h'.2 ∧
      h'.2 (Prod.fst ⁻¹' Around v) ≠ 0 := by
  have all : {z | y ∈ (nonceLaw (images A) (x.party r 0) (latentOf (tw.turn w) z)).support} = Set.univ :=
    Set.eq_univ_of_forall fun z => mem_given (hx _ y) (by simpa [images] using hy)
  have m := mem_look (μ := (h.2.map Prod.fst).prod (radiusLaw (Scores.shell (Scores.rank (e .u) (tw.shift w)))))
    (reads_nonce (A := A) (x := x) (r := r) (tw.turn w)) (b := y) ((congrArg _ all).trans_ne (measure_univ.trans_ne one_ne_zero))
  refine ⟨(tw.turn w, _), (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, look_prob _ (reads_nonce _) _ m, posterior_pos (reads_nonce _) ?_⟩
  rwa [all, Set.univ_inter, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one, Measure.map_apply measurable_fst measurableSet_ball]
theorem score_aim (h : Held) [IsProbabilityMeasure h.2] (p : h.2 (Prod.fst ⁻¹' Around v) ≠ 0) : ∃ n ∈ ((exact r tw).score x c h).support,
    IsProbabilityMeasure (n.2 : Held).2 ∧ (n.2 : Held).2 (Prod.fst ⁻¹' Around v) ≠ 0 ∧
      ∀ P : Glaze.Vec 257 × ℝ → Prop, (∀ᵐ z ∂h.2, P z) → ∀ᵐ z ∂(n.2 : Held).2, P z := by
  obtain ⟨n, k⟩ : ∃ n, h.2 ({z | n ∈ (Scores.scoreLaw ((x.party r c).padded (latentOf h.1 z))).support} ∩ Prod.fst ⁻¹' Around v) ≠ 0 := by
    by_contra! z
    refine p (measure_mono_null (fun y hy => Set.mem_iUnion.2 ?_) (measure_iUnion_null z))
    exact (PMF.support_nonempty _).imp fun _ m => Set.mem_inter m hy
  have m := mem_look (reads_score (r := r) (x := x) (c := c) h.1) fun z => k (measure_mono_null Set.inter_subset_left z)
  exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, look_prob _ (reads_score _) _ m, posterior_pos (reads_score _) k, fun _ => look_ae m⟩

/-! ## The test passes at each radius -/
theorem half_real {δ n y B H : ℝ} (d : 0.0027 < δ) (s : |δ * n - (-y - B / 2)| < 1.001 * δ) (t : |y| ≤ 25 * (0.17 * (1 / 2 ^ 21)))
    (hf : |2 ^ 63 * (B / 2 / δ) - H| ≤ 1 / 2) : 1000 * |2 ^ 63 * n + H| ≤ 1002 * 2 ^ 63 + 1000 := by
  have d0 : 0 < δ := by linarith
  have b : |n + B / 2 / δ| ≤ 1.002 := by
    rw [show n + B / 2 / δ = (δ * n + B / 2) / δ by field_simp, abs_div, abs_of_pos d0, div_le_iff₀ d0, abs_le]
    rw [abs_lt] at s; rw [abs_le] at t
    constructor <;> linarith [s.1, s.2, t.1, t.2]
  rw [abs_le] at b hf
  rcases abs_cases (2 ^ 63 * n + H) with e | e <;> rw [e.1] <;> linarith [b.1, b.2, hf.1, hf.2]
theorem half_near (tuned : Tuned r) {n : ℤ} {y : ℝ} (s : |delta * n - (-y - dev r ^ 2 / 2)| < 1.001 * delta) (t : |y| ≤ 25 * (0.17 * (1 / 2 ^ 21))) :
    1000 * |2 ^ 63 * n + (r.half : ℤ)| ≤ 1002 * 2 ^ 63 + 1000 := by
  have hf := abs_sub_round (2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta))
  rw [← tuned.half, show 2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta) = 2 ^ 63 * (dev r ^ 2 / 2 / delta) by rw [dev]; ring] at hf
  have := half_real (lt_trans (by norm_num) Scores.Proof.delta_mem.1) s t hf
  generalize (r.half : ℤ) = H at this ⊢
  exact Int.cast_le (R := ℝ).1 (by norm_num at this ⊢; exact this)
theorem score_near (hr : r ∈ rows) (hx : x.Passes r) (hκ : Level x) (a : Aims (tw.turn w) v) {h y h' n h''}
    (he : (aim v, h) ∈ (exact r tw).fix.support) (hy : (y, h') ∈ ((exact r tw).commit A x w (aim v) h).support)
    (hn : (n, h'') ∈ ((exact r tw).score x challenge h').support) (p : (h'' : Held).2 (Prod.fst ⁻¹' Around v) ≠ 0) :
    1000 * |2 ^ 63 * n + (r.half : ℤ)| ≤ 1002 * 2 ^ 63 + 1000 := by
  obtain ⟨_, ae⟩ := origin he hy hn
  obtain ⟨⟨u, l⟩, near, n1, -, sh, sc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae p (ae_restrict_of_ae ae)
  have tuned := allTuned r hr
  have l0 : 0 ≤ l := le_trans (by norm_num) ((le_max_left ..).trans sh.1.le)
  have l4 : l ≤ 25 := by
    have hl := Scores.Proof.shell_lt (Scores.rank (aim v .u) (tw.shift w))
    have a1 := Int.le_ceil (2 ^ 12 * Scores.reach 257 (Scores.shell (Scores.rank (aim v .u) (tw.shift w))))
    rw [Scores.Proof.ends' _ hl] at a1
    have a3 : (Scores.ends (Scores.shell (Scores.rank (aim v .u) (tw.shift w))) : ℝ) ≤ 98377 := by
      exact_mod_cast (by decide +kernel : ∀ k < 16, Scores.ends k ≤ 98377) _ hl
    push_cast at a1; linarith [sh.2]
  let q := x.party r challenge
  have room : ‖q.kc‖ ≤ q.len := room_of hx Toy.fit
  have kc := Exact.kc_eq (e := ⟨x.kappa, u, 0, l, n, 0⟩) (O := tw.turn w) (P := ⟨challenge, tw.matrix w, tw.shift w, 0⟩) (p := q) (r := r) ⟨rfl, rfl, rfl⟩
  have key (t : Fin 256) : q.key t.castSucc = challenge t * (varpi⁻¹ * x.kappa 0) := by
    simp only [Glaze.Party.key, Fin.snoc_castSucc, kc, PiLp.smul_apply, real, Draws.kc, Exact.draws, hκ.spin, smul_eq_mul]
    push_cast; ring
  have len : ‖q.key‖ ≤ 0.17 := by
    refine le_trans (abs_le_of_sq_le_sq' (le_of_eq ?_) (Scores.Proof.dev_nonneg r)).2 tuned.deviation
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256), Glaze.Party.key, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← EuclideanSpace.real_norm_sq_eq, Glaze.Party.pad, Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) room 2))]
    exact add_sub_cancel ..
  have i := (a.perp key u 1).trans (mul_le_mul len (show _ ≤ 1 / 2 ^ 21 by
    rw [one_smul, ← dist_eq_norm]; exact (Metric.mem_ball.1 near).le) (norm_nonneg _) (by norm_num))
  have s := (Scores.Proof.rounding _).2.1 n sc
  rw [Glaze.Party.padded, latentOf, inner_smul_right] at s
  exact half_near tuned s ((abs_mul l _).trans_le (mul_le_mul ((abs_of_nonneg l0).trans_le l4) i (abs_nonneg _) (by norm_num)))
theorem aim_passes (hr : r ∈ rows) (hκ : Level x) (a : Aims O v) {P : Relation.Public} (hc : P.c = challenge) (nr : Near Squares.close P.matrix O)
    {ϱ n sums} (s : 1000 * |2 ^ 63 * n + (r.half : ℤ)| ≤ 1002 * 2 ^ 63 + 1000) :
    let z : Secrets := ⟨x.kappa, fun t => aim v (.dir t), aim v .u, ϱ, n, sums⟩
    z.Honest r P → z.Passes r P ∧ (∀ t, |z.a t| ≤ 2 ^ 13) ∧ -4 ≤ n ∧ n ≤ 1 := by
  intro z h
  have n8 : ‖(8192 : ℝ) • v‖ = 8192 := by rw [norm_smul, a.unit]; simp
  have len := abs_le.1 ((abs_norm_sub_norm_le _ _).trans a.near)
  rw [n8] at len
  have sq : ‖real z.a‖ ^ 2 = (∑ t, z.a t ^ 2 : ℤ) := by simp [EuclideanSpace.real_norm_sq_eq, real]
  have s₁ : ((∑ t, z.a t ^ 2 : ℤ) : ℝ) ≤ 8200 ^ 2 := sq ▸ pow_le_pow_left₀ (norm_nonneg _) (by linarith [len.2]) 2
  have s₂ : (8191 : ℝ) ^ 2 ≤ (∑ t, z.a t ^ 2 : ℤ) := sq ▸ pow_le_pow_left₀ (by norm_num) (by linarith [len.1]) 2
  have key (t : Fin 256) : real (z.key r P) t.castSucc = challenge t * x.kappa 0 := by
    simp only [real, Secrets.key, Fin.snoc_castSucc, Secrets.kc, hc, z, hκ.spin]; push_cast; rfl
  have kn : ‖real (z.key r P)‖ ≤ r.Bt := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have := (Secrets.pad_mem h).2.2.1
    rw [Secrets.room] at this
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256), real, Secrets.key, Fin.snoc_castSucc, Fin.snoc_last]
    exact_mod_cast (by linarith : ∑ k, z.kc P k ^ 2 + z.pad r P ^ 2 ≤ r.Bt ^ 2)
  have B0 : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
  have prod : |(z.product r P : ℝ)| ≤ 2 ^ 24 * (1.1 * r.Bt) := by
    have e : (z.product r P : ℝ) = 2 ^ 24 * ⟪real (z.key r P), WithLp.toLp 2 fun i => ∑ t, (P.matrix i t : ℝ) / 2 ^ 24 * real z.a t⟫ := by
      simp only [Secrets.product, inner_eq, real, mul_sum]; push_cast
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have a₁ := (a.perp key (real z.a) 8192).trans (mul_le_mul kn a.near (norm_nonneg _) B0)
    have a₂ := (abs_real_inner_le_norm (real (z.key r P)) _).trans (mul_le_mul kn ((nr (real z.a)).trans
      (mul_le_mul_of_nonneg_left (show _ ≤ 8193 by linarith [len.2]) (by unfold Squares.close; norm_num))) (norm_nonneg _) B0)
    rw [inner_sub_right, Squares.close] at a₂
    rw [e, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> linarith [abs_le.1 a₁, abs_le.1 a₂]
  have prod' : 10 * |z.product r P| ≤ 2 ^ 24 * 11 * r.Bt := by
    have : (10 : ℝ) * |(z.product r P : ℝ)| ≤ 2 ^ 24 * 11 * r.Bt := by linarith
    exact_mod_cast this
  have rad : |z.radius| ≤ 98377 := by
    have := (by decide +kernel : ∀ k < 16, Scores.ends k ≤ 98377) _ (z.shell_mem P).1
    have := h.radius
    rw [abs_le]; omega
  have f := (by decide +kernel : ∀ r ∈ rows, 1002 * 2 ^ 63 + 1000 + 98377 * (2 ^ 24 * 1100 * r.Bt) ≤ 1000 * r.theta ∧ r.half < 3 * 2 ^ 63 - 2 ^ 62) r hr
  have g := mul_le_mul rad prod' (by positivity) (by norm_num)
  have t := abs_add_le (2 ^ 63 * n + (r.half : ℤ)) (z.radius * z.product r P)
  rw [abs_mul] at t
  refine ⟨⟨?_, ?_, ?_⟩, fun t => ?_, ?_⟩
  · rw [Secrets.slack]; exact sub_nonneg.2 (by exact_mod_cast s₁)
  · have : (8191 : ℤ) ^ 2 ≤ ∑ t, z.a t ^ 2 := by exact_mod_cast s₂
    rw [Secrets.slack]; omega
  · have : (1002 : ℤ) * 2 ^ 63 + 1000 + 98377 * (2 ^ 24 * 1100 * r.Bt) ≤ 1000 * r.theta := by exact_mod_cast f.1
    rw [Secrets.gap]; nlinarith
  · have b := abs_le.1 (a.unit ▸ PiLp.norm_apply_le v t)
    have e := round_eq (8192 * v t)
    have b₁ : -8192 ≤ ⌊8192 * v t + 1 / 2⌋ := Int.le_floor.2 (by push_cast; linarith [b.1])
    have b₂ : ⌊8192 * v t + 1 / 2⌋ < 8193 := Int.floor_lt.2 (by push_cast; linarith [b.2])
    show |round (8192 * v t)| ≤ _
    rw [abs_le]; omega
  · have := f.2; have := abs_le.1 (show |2 ^ 63 * n + (r.half : ℤ)| ≤ 2 ^ 63 + 2 ^ 60 by omega); omega
end Pingo.Honest.Keyed.Aimed
