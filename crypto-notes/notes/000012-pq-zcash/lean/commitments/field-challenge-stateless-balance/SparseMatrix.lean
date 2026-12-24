import Mathlib
import Slopes
import BadOutputs
/-! Lemma A2(c), the theta sum of Lemma A1(e), and Lemma B8(a): a uniform matrix is sparse except with
probability δ_A. -/
open Finset Module MeasureTheory Real

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ OpeningCounts

/-- Lemma A2(c): at most (1 + 2r/r')^ℓ points of a ball of radius r are pairwise at least r' apart. -/
theorem separated {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset ι) (x : ι → E) (r r' : ℝ) (h0 : 0 ≤ r) (h1 : 0 < r') (hx : ∀ i ∈ S, ‖x i‖ ≤ r)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r' ≤ ‖x i - x j‖) : (#S : ℝ) ≤ (1 + 2 * r / r') ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have D : Set.Pairwise (S : Set ι) (Function.onFun Disjoint fun i => Metric.ball (x i) (r' / 2)) :=
    fun i hi j hj hne => Metric.ball_disjoint_ball (by rw [dist_eq_norm]; have := far i hi j hj hne; linarith)
  have sub : (⋃ i ∈ S, Metric.ball (x i) (r' / 2)) ⊆ Metric.ball 0 (r + r' / 2) := by
    refine Set.iUnion₂_subset fun i hi => Metric.ball_subset_ball' ?_
    rw [dist_zero_right]; have := hx i hi; linarith
  have I := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset D fun _ _ => measurableSet_ball] at I
  simp only [μ.addHaar_ball_of_pos _ (half_pos h1), μ.addHaar_ball_of_pos _ (show 0 < r + r' / 2 by positivity),
    sum_const, nsmul_eq_mul, ← mul_assoc] at I
  have J := (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne).1 I
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) J
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ← le_div_iff₀ (by positivity), ← div_pow] at this
  convert this using 2; field_simp; ring

/-- 1 + e(b), where e(b) = 2 ∑_{j ≥ 1} exp(-2π²j²/b²) -/
noncomputable def oneAddE (b : ℝ) : ℝ := ∑' j : ℤ, exp (-(2 * π ^ 2 / b ^ 2) * j ^ 2)

theorem summable_gauss {c : ℝ} (hc : 0 < c) : Summable fun j : ℤ => exp (-c * j ^ 2) := by
  have : Summable fun n : ℕ => exp (-c * n ^ 2) := by
    refine .of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => exp_le_exp.2 ?_)
      (summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc))
    have : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith
  exact .of_nat_of_neg (by simpa using this) (by simpa using this)

theorem oneAddE_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : oneAddE a ≤ oneAddE b := by
  have hb := ha.trans_le h
  refine (summable_gauss (by positivity)).tsum_le_tsum (fun j => exp_le_exp.2 ?_) (summable_gauss (by positivity))
  gcongr

theorem summable_shift {c : ℝ} (hc : 0 < c) (ξ : ℝ) : Summable fun j : ℤ => exp (-c * (j + ξ) ^ 2) := by
  refine .of_nonneg_of_le (fun _ => (exp_pos _).le) (fun j => ?_)
    ((summable_gauss (half_pos hc)).mul_left (exp (c * ξ ^ 2)))
  rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [mul_nonneg hc.le (sq_nonneg (j + 2 * ξ))])

/-- Lemma A1(e), upper end, by Poisson summation -/
theorem theta (s : ℝ) (hs : 0 < s) (ξ : ℝ) :
    ∑' j : ℤ, exp (-(1 / (2 * s ^ 2)) * (j + ξ) ^ 2) ≤ √(2 * π) * s * oneAddE (1 / s) := by
  set a : ℝ := 1 / (2 * π * s ^ 2) with ha
  have a0 : 0 < a := by positivity
  have h := congrArg (fun z : ℂ => ‖(exp (-π * a * ξ ^ 2) : ℂ) * z‖)
    (Complex.tsum_exp_neg_quadratic (a := a) (by simpa using a0) (-(a * ξ) : ℝ))
  have l : (exp (-π * a * ξ ^ 2) : ℂ) * ∑' n : ℤ, Complex.exp (-π * a * (n : ℂ) ^ 2 + 2 * π * (-(a * ξ) : ℝ) * n) =
      (∑' j : ℤ, exp (-(1 / (2 * s ^ 2)) * (j + ξ) ^ 2) : ℝ) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [show -(1 / (2 * s ^ 2)) = -π * a by rw [ha]; field_simp]
    push_cast; rw [← Complex.exp_add]; congr 1; ring
  have n : ∀ j : ℤ, ‖Complex.exp (-π / a * (j + Complex.I * (-(a * ξ) : ℝ)) ^ 2)‖ =
      exp (π * a * ξ ^ 2) * exp (-(2 * π ^ 2 / (1 / s) ^ 2) * j ^ 2) := fun j => by
    rw [Complex.norm_exp, ← exp_add, show -(2 * π ^ 2 / (1 / s) ^ 2) = -π / a by rw [ha]; field_simp,
      ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.re_ofReal_mul]
    congr 1; simp [sq]; field_simp; ring
  simp only [l, norm_mul, Complex.norm_real] at h
  refine (le_abs_self _).trans (h.le.trans ?_)
  have sm : Summable fun j : ℤ => ‖Complex.exp (-π / a * (j + Complex.I * (-(a * ξ) : ℝ)) ^ 2)‖ := by
    simp only [n]; exact (summable_gauss (by positivity)).mul_left _
  have e : ‖1 / (a : ℂ) ^ (1 / 2 : ℂ)‖ = √(2 * π) * s := by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos a0, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
      ← sqrt_eq_rpow, ha, one_div (2 * π * s ^ 2), sqrt_inv, one_div, inv_inv, sqrt_mul (by positivity), sqrt_sq hs.le]
  rw [e, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sm) (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  simp only [n]
  rw [tsum_mul_left, mul_left_comm, ← mul_assoc (exp _), ← exp_add, oneAddE]; simp

theorem gauss_count {ι : Type*} [Fintype ι] (w ξ : ι → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ) (hD : 0 < D)
    (S : Finset (ι → ℤ)) (hS : ∀ x ∈ S, ∑ i, (x i + ξ i) ^ 2 / w i ^ 2 ≤ 1) :
    (#S : ℝ) ≤ exp (D / 2) * ∏ i, √(2 * π) * (w i / √D) * oneAddE (1 / (w i / √D)) := by
  classical
  let g : ι → ℤ → ℝ := fun i j => exp (-(1 / (2 * (w i / √D) ^ 2)) * (j + ξ i) ^ 2)
  calc (#S : ℝ) = ∑ _x ∈ S, 1 := by simp
    _ ≤ ∑ x ∈ S, exp (D / 2) * ∏ i, g i (x i) := sum_le_sum fun x hx => by
        rw [← exp_sum, ← exp_add]
        refine one_le_exp ?_
        have : ∑ i, -(1 / (2 * (w i / √D) ^ 2)) * (x i + ξ i) ^ 2 = -(D / 2) * ∑ i, (x i + ξ i) ^ 2 / w i ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
          rw [div_pow, sq_sqrt hD.le]; have := hw i; field_simp
        rw [this]; nlinarith [hS x hx]
    _ ≤ ∑ x ∈ Fintype.piFinset fun i => S.image (· i), exp (D / 2) * ∏ i, g i (x i) :=
        sum_le_sum_of_subset_of_nonneg (fun x hx => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hx)
          fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← mul_sum, ← prod_univ_sum]
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_) (by positivity)
        have := hw i
        exact ((summable_shift (by positivity) _).sum_le_tsum _ fun _ _ => by positivity).trans (theta _ (by positivity) _)

variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type*} [Field F]
  {pp : Params P F}

/-- the coefficients of a vector over K -/
noncomputable def stack (P : Neg d K) {ι : Type*} (z : ι → K) : EuclideanSpace ℝ (ι × Fin d) :=
  WithLp.toLp 2 fun p => P.b.repr (z p.1) p.2
omit [NeZero d] in
theorem norm_stack {ι : Type*} [Fintype ι] (z : ι → K) : ‖stack P z‖ = √(∑ k, P.nrm (z k) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1; refine sum_congr rfl fun k _ => ?_
  rw [Neg.nrm, sq_sqrt (by positivity)]; simp [stack]

omit [NeZero d] in
theorem ideal_count {ι : Type*} [Fintype ι] (𝔭 : Ideal P.R) (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (long : ∀ x ∈ 𝔭, P.nrm x < s → x = 0) (σ : ι → K) (S : Finset (ι → P.R))
    (hS : ∀ z ∈ S, (∀ k, z k ∈ 𝔭) ∧ ∑ k, P.nrm (z k + σ k) ^ 2 ≤ t ^ 2) :
    (#S : ℝ) ≤ (1 + 2 * t / s) ^ (Fintype.card ι * d) := by
  have := separated S (fun z => stack P fun k => z k + σ k) t s ht hs
    (fun z hz => by rw [norm_stack]; exact sqrt_le_iff.2 ⟨ht, (hS z hz).2⟩) fun z hz z' hz' hne => by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
      rw [show (stack P fun k => z k + σ k) - (stack P fun k => z' k + σ k) = stack P fun k => (z - z') k by
        ext p; simp [stack], norm_stack]
      refine (not_lt.1 fun h => hk (sub_eq_zero.1 (long _ (𝔭.sub_mem ((hS z hz).1 k) ((hS z' hz').1 k)) h))).trans
        (le_sqrt_of_sq_le (single_le_sum (f := fun k => P.nrm ((z - z') k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)))
  simpa using this

theorem dens_biUnion {α β : Type*} [Finite β] (S : Finset α) (f : α → Set β) :
    dens (⋃ a ∈ S, f a) ≤ ∑ a ∈ S, dens (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dens]
  | insert a S ha ih =>
    rw [set_biUnion_insert, sum_insert ha]
    exact (dens_union _ _).trans (by gcongr)

/-- M independent rows hit given targets with probability at most |J|^(-M), and only targets in J -/
theorem hit_dens {Q N M : Type*} [CommRing Q] [Finite Q] [Fintype N] [Fintype M] (w : N → Q) (y : M → Q) :
    dens {A : M → N → Q | ∀ j, ∑ k, A j k * w k = y j} ≤
      (1 / Nat.card (Ideal.span (Set.range w)) : ℝ) ^ Fintype.card M ∧
    ∀ A : M → N → Q, ∀ j, ∑ k, A j k * w k ∈ Ideal.span (Set.range w) := by
  obtain ⟨u1, u2⟩ := uniform_ideal 1 w
  simp only [Units.val_one, one_mul] at u1 u2
  refine ⟨?_, fun A j => u1 _⟩
  have c0 : (0 : ℝ) < Nat.card (N → Q) := by exact_mod_cast Nat.card_pos
  have c1 : (0 : ℝ) < Nat.card (Ideal.span (Set.range w)) := by exact_mod_cast Nat.card_pos
  have e : {A : M → N → Q | ∀ j, ∑ k, A j k * w k = y j} ≃ ∀ j, {a : N → Q // ∑ k, a k * w k = y j} :=
    Equiv.subtypePiEquivPi (β := fun _ : M => N → Q) (p := fun j a => ∑ k, a k * w k = y j)
  rw [dens, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_pi, Nat.card_pi (β := fun _ : M => N → Q)]
  push_cast
  rw [← prod_div_distrib, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  rw [div_le_div_iff₀ c0 c1, one_mul]
  by_cases h : y j ∈ Ideal.span (Set.range w)
  · exact_mod_cast (u2 _ h).le
  · have : IsEmpty {a : N → Q // ∑ k, a k * w k = y j} := ⟨fun a => h (a.2 ▸ u1 a.1)⟩
    simp

theorem ideal_large {Q : Type*} [CommRing Q] [Finite Q] (J : Ideal Q) (n : ℕ) (h1 : n ≤ Nat.card Q)
    (h2 : Nat.card (Q ⧸ J) ^ 2 ≤ n) (h0 : 0 < n) : n ≤ Nat.card J ^ 2 := by
  have := Submodule.card_eq_card_quotient_mul_card J
  refine Nat.le_of_mul_le_mul_right ?_ h0
  calc n * n ≤ Nat.card Q ^ 2 := by rw [sq]; gcongr
    _ = Nat.card J ^ 2 * Nat.card (Q ⧸ J) ^ 2 := by rw [this]; ring
    _ ≤ _ := by gcongr

noncomputable def Params.d0 (pp : Params P F) : ℕ := (pp.n + pp.M) * d
noncomputable def Params.δ0 (pp : Params P F) : ℝ :=
  √(4 * π * exp 1 * pp.B' ^ 2 / pp.d0) ^ pp.d0 * pp.sz ^ (pp.n * d) * pp.key.β ^ (pp.M * d) *
    oneAddE (1 / (pp.B' * min pp.sz (pp.q * pp.key.β) / √pp.d0)) ^ pp.d0
noncomputable def Params.δ' (pp : Params P F) : ℝ :=
  2 * (1 + √(8 / pp.q) * (pp.B' * pp.sz)) ^ (pp.n * d) * (1 + √(8 * pp.q) * pp.B' * pp.key.β) ^ (pp.M * d) /
    √pp.q ^ (pp.M * d)
noncomputable def Params.δA (pp : Params P F) : ℝ := pp.δ0 + pp.δ'

/-- the count behind Lemmas B8(a) and B11, at a radius r = √t B' and with the errors shifted by σ/q -/
theorem short_hits (hv : pp.Valid) (t : ℝ) (t1 : 1 ≤ t) (t2 : t ≤ 2) (σ : Fin pp.M → K) :
    dens {A : Fin pp.M → pp.Vec | ∃ (z : Fin pp.n → P.R) (y : Fin pp.M → P.R), z ≠ 0 ∧
      pp.star z (fun j => (pp.q : ℝ)⁻¹ • (y j + σ j)) ≤ √t * pp.B' ∧
      ∀ j, ∑ k, A j k * Ideal.Quotient.mk _ (z k) = - Ideal.Quotient.mk _ (y j)} ≤ √(t / 2) ^ pp.d0 * pp.δ0 + pp.δ' := by
  classical
  have := hv.finite
  have := Fact.mk hv.prime
  obtain ⟨k, hd⟩ := hv.pow2
  obtain ⟨𝔭, long, idx⟩ := ideals P pp.q hv.mod8 k hd
  have q0 : (0 : ℝ) < pp.q := by exact_mod_cast hv.prime.pos
  have hz := hv.sz_pos; have hf := hv.sf_pos; have hB := hv.B'_pos; have hn := hv.n_pos
  have D0 : (0 : ℝ) < pp.d0 := by exact_mod_cast Nat.mul_pos (by omega) (NeZero.pos d)
  set r := √t * pp.B' with hr
  have r0 : 0 < r := by positivity
  have r2 : r ≤ √2 * pp.B' := by rw [hr]; gcongr
  let mk : P.R →+* Rq P pp.q := Ideal.Quotient.mk _
  let Pt := (Fin pp.n → P.R) × (Fin pp.M → P.R)
  let Short : Pt → Prop := fun p =>
    (∑ k, P.nrm (p.1 k) ^ 2) / (r * pp.sz) ^ 2 + (∑ j, P.nrm (p.2 j + σ j) ^ 2) / (r * (pp.q * pp.key.β)) ^ 2 ≤ 1
  have s1 : ∀ p, Short p → ∑ k, P.nrm (p.1 k) ^ 2 ≤ (r * pp.sz) ^ 2 := fun p h =>
    (div_le_one (by positivity)).1 (le_trans (le_add_of_nonneg_right (by positivity)) h)
  have s2 : ∀ p, Short p → ∑ k, P.nrm (p.2 k + σ k) ^ 2 ≤ (r * (pp.q * pp.key.β)) ^ 2 := fun p h =>
    (div_le_one (by positivity)).1 (le_trans (le_add_of_nonneg_left (by positivity)) h)
  have one : ∀ {ι : Type} [Fintype ι] (z : ι → K) (t : ℝ), 0 ≤ t → ∑ k, P.nrm (z k) ^ 2 ≤ t ^ 2 →
      ∀ k, P.nrm (z k) ≤ t := fun z t ht h k => abs_le_of_sq_le_sq' (le_trans (single_le_sum
        (f := fun k => P.nrm (z k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)) h) ht |>.2
  have fin : {p | Short p}.Finite := ((Set.Finite.pi' fun _ => ball_finite _).prod
    (Set.Finite.pi' fun j => ball_finite (r * (pp.q * pp.key.β) + P.nrm (σ j)))).subset fun p h =>
      ⟨one _ _ (by positivity) (s1 p h), fun j => by
        simpa using (nrm_sub_le (p.2 j + σ j) (σ j)).trans (add_le_add_left (one _ _ (by positivity) (s2 p h) j) _)⟩
  have coef : ∀ (x : K) i, |P.b.repr x i| ≤ P.nrm x := fun x i => abs_le_sqrt
    (single_le_sum (f := fun i => P.b.repr x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  let hit : Pt → Set (Fin pp.M → pp.Vec) := fun p =>
    {A | p.1 ≠ 0 ∧ ∀ j, ∑ k, A j k * mk (p.1 k) = - mk (p.2 j)}
  let In : Bool → Pt → Prop := fun b p => (∀ k, p.1 k ∈ 𝔭 b) ∧ ∀ j, p.2 j ∈ 𝔭 b
  have each : ∀ p ∈ fin.toFinset, dens (hit p) ≤ 1 / pp.q ^ (pp.M * d) +
      ∑ b, if In b p then 1 / √pp.q ^ (pp.M * d) else 0 := by
    intro p hp
    have pos : (0 : ℝ) ≤ ∑ b, if In b p then 1 / √pp.q ^ (pp.M * d) else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> positivity
    rcases (hit p).eq_empty_or_nonempty with e | ⟨A, z0, hA⟩
    · rw [e, dens]; simp only [Set.ncard_empty, Nat.cast_zero, zero_div]; positivity
    obtain ⟨h1, h2⟩ := hit_dens (fun k => mk (p.1 k)) fun j => - mk (p.2 j)
    replace h1 := (dens_mono (s := hit p) fun A h => h.2).trans h1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    obtain ⟨c1, c2⟩ := idx (Ideal.span (Set.range fun k => mk (p.1 k))) fun hJ => by
      have : mk (p.1 i) ∈ (⊥ : Ideal _) := hJ ▸ Ideal.subset_span ⟨i, rfl⟩
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
      suffices t = 0 from hi (by rw [ht, this, mul_zero]; rfl)
      refine Subtype.ext (small_zero P _ t.2 fun l => ?_)
      have a := (coef _ l).trans (one _ _ (by positivity) (s1 p (fin.mem_toFinset.1 hp)) i)
      rw [ht, ← nsmul_eq_mul, AddSubmonoidClass.coe_nsmul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, abs_mul,
        Nat.abs_cast] at a
      have b : r * pp.sz < pp.q := by
        have : √2 ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        have := hv.Bz_lt; have := hv.τ'_ge
        have : 0 < pp.B' * pp.sz := by positivity
        have := mul_le_mul_of_nonneg_right r2 hz.le
        nlinarith
      nlinarith
    have qd := (card_Rq P pp.q hv.prime.pos).2
    rw [Fintype.card_fin] at h1
    rcases c2 with c2 | ⟨b, c2⟩
    · refine le_add_of_le_of_nonneg (h1.trans ?_) pos
      rw [c2, Nat.card_congr (Submodule.topEquiv).toEquiv, mul_comm, pow_mul, ← one_div_pow]
      gcongr; exact_mod_cast qd
    · have hb : In b p := ⟨fun k => c2 _ (Ideal.subset_span ⟨k, rfl⟩), fun j => c2 _ (by
        have := h2 A j; rw [hA j] at this; exact (Ideal.neg_mem_iff _).1 this)⟩
      refine le_add_of_nonneg_of_le (by positivity) (h1.trans (le_trans ?_ (single_le_sum
        (f := fun b => if In b p then 1 / √pp.q ^ (pp.M * d) else 0)
        (fun _ _ => by split_ifs <;> positivity) (mem_univ b))))
      rw [if_pos hb, mul_comm, pow_mul, ← one_div_pow]
      have := ideal_large _ _ qd c1 (pow_pos hv.prime.pos _)
      gcongr
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← pow_mul, mul_comm, pow_mul, sq_sqrt q0.le]; exact_mod_cast this
  refine (dens_mono (t := ⋃ p ∈ fin.toFinset, hit p) ?_).trans ((dens_biUnion _ _).trans ((sum_le_sum each).trans ?_))
  · rintro A ⟨z, y, z0, h2, h3⟩
    refine Set.mem_biUnion (x := (z, y)) (fin.mem_toFinset.2 (?_ : Short (z, y))) ⟨z0, h3⟩
    have sq := (sqrt_le_iff.1 h2).2
    simp only [← co_norm, map_smul, norm_smul, norm_inv, Real.norm_natCast, mul_pow, ← mul_sum, ← sum_div] at sq
    simp only [Short, co_norm] at sq ⊢
    rw [← div_le_one (by positivity)] at sq
    convert sq using 1; field_simp
  rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · let κ : Pt → (Fin pp.n ⊕ Fin pp.M) × Fin d → ℤ := fun p i => (bZ P).repr (i.1.elim p.1 p.2) i.2
    let w : (Fin pp.n ⊕ Fin pp.M) × Fin d → ℝ := fun i => i.1.elim (fun _ => r * pp.sz) fun _ => r * (pp.q * pp.key.β)
    have inj : Function.Injective κ := fun p p' e => Prod.ext
      (funext fun k => (bZ P).repr.injective (Finsupp.ext fun i => congrFun e (.inl k, i)))
      (funext fun k => (bZ P).repr.injective (Finsupp.ext fun i => congrFun e (.inr k, i)))
    have := gauss_count w (fun i => P.b.repr (i.1.elim 0 σ) i.2) (by rintro ⟨_ | _, _⟩ <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;> positivity)
      pp.d0 D0 (fin.toFinset.image κ) fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have := fin.mem_toFinset.1 hp
        simp only [Short, Set.mem_setOf_eq, Neg.nrm, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), sum_div] at this
        simpa only [Fintype.sum_prod_type, Fintype.sum_sum_type, κ, w, bZ_cast, Sum.elim_inl, Sum.elim_inr,
          map_add, Finsupp.add_apply, Pi.zero_apply, map_zero, Finsupp.zero_apply, add_zero] using this
    rw [card_image_of_injective _ inj] at this
    simp only [Fintype.prod_prod_type, Fintype.prod_sum_type, w, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
      Fintype.card_fin, ← pow_mul] at this
    have m0 : 0 < min pp.sz (pp.q * pp.key.β) := by positivity
    have E0 : ∀ b, 0 ≤ oneAddE b := fun b => tsum_nonneg fun _ => (exp_pos _).le
    have mono : ∀ s, min pp.sz (pp.q * pp.key.β) ≤ s →
        oneAddE (1 / (r * s / √pp.d0)) ≤ oneAddE (1 / (pp.B' * min pp.sz (pp.q * pp.key.β) / √pp.d0)) := by
      intro s hs
      have : 0 < s := m0.trans_le hs
      refine oneAddE_mono (by positivity) ?_
      have : pp.B' ≤ r := le_mul_of_one_le_left hB.le (one_le_sqrt.2 t1)
      gcongr
    have root : √(t / 2) * √(4 * π * exp 1 * pp.B' ^ 2 / pp.d0) = exp (1 / 2) * (√(2 * π) * r / √pp.d0) := by
      rw [← sqrt_mul (by positivity), sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow, mul_pow, hr, mul_pow,
        sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity), ← exp_nat_mul]
      norm_num; ring
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    refine this.trans ?_
    have a1 := mono _ (min_le_left _ _); have a2 := mono _ (min_le_right _ _)
    have := E0 (1 / (r * pp.sz / √pp.d0)); have := E0 (1 / (r * (pp.q * pp.key.β) / √pp.d0))
    rw [Params.δ0, ← mul_assoc (√(t / 2) ^ _), ← mul_assoc (√(t / 2) ^ _), ← mul_assoc (√(t / 2) ^ _), ← mul_pow, root, mul_pow (exp _), ← exp_nat_mul, mul_one_div]
    have := E0 (1 / (pp.B' * min pp.sz (pp.q * pp.key.β) / √pp.d0))
    generalize oneAddE (1 / (pp.B' * min pp.sz (pp.q * pp.key.β) / √pp.d0)) = E at *
    calc _ ≤ exp (pp.d0 / 2) * ((√(2 * π) * (r * pp.sz / √pp.d0) * E) ^ (d * pp.n) *
          (√(2 * π) * (r * (pp.q * pp.key.β) / √pp.d0) * E) ^ (d * pp.M)) := by gcongr
      _ = _ := by
        generalize √(pp.d0 : ℝ) = s
        generalize exp ((pp.d0 : ℝ) / 2) = e
        rw [Params.d0]; ring
  · have : ∀ b, ∑ p ∈ fin.toFinset, (if In b p then 1 / √pp.q ^ (pp.M * d) else 0) ≤ pp.δ' / 2 := fun b => by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      set S := fin.toFinset.filter (In b)
      have sq0 : 0 < √(pp.q : ℝ) := sqrt_pos.2 q0
      have c1 := ideal_count (𝔭 b) _ (√2 * pp.B' * pp.sz) sq0 (by positivity) (long b) 0 (S.image Prod.fst) fun z hz' => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hz'
        refine ⟨(mem_filter.1 hp).2.1, ?_⟩
        simp only [Pi.zero_apply, add_zero]
        exact (s1 p (fin.mem_toFinset.1 (mem_filter.1 hp).1)).trans (by gcongr)
      have c2 := ideal_count (𝔭 b) _ (√2 * pp.B' * (pp.q * pp.key.β)) sq0 (by positivity) (long b) σ (S.image Prod.snd)
        fun z hz => by
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
          exact ⟨(mem_filter.1 hp).2.2, (s2 p (fin.mem_toFinset.1 (mem_filter.1 hp).1)).trans (by gcongr)⟩
      have c3 : (#S : ℝ) ≤ #(S.image Prod.fst) * #(S.image Prod.snd) := by
        rw [← Nat.cast_mul, ← card_product]; exact Nat.cast_le.2 (card_le_card (by convert subset_product))
      have e8 : √8 = 2 * √2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      have e1 : 2 * (√2 * pp.B' * pp.sz) / √pp.q = √(8 / pp.q) * (pp.B' * pp.sz) := by
        rw [sqrt_div (by norm_num), e8]; ring
      have e2 : 2 * (√2 * pp.B' * (pp.q * pp.key.β)) / √pp.q = √(8 * pp.q) * pp.B' * pp.key.β := by
        rw [sqrt_mul (by norm_num), e8, div_eq_iff sq0.ne']
        linear_combination (-2 * √2 * pp.B' * pp.key.β) * mul_self_sqrt q0.le
      rw [e1, Fintype.card_fin] at c1
      rw [e2, Fintype.card_fin] at c2
      calc _ ≤ (1 + √(8 / pp.q) * (pp.B' * pp.sz)) ^ (pp.n * d) * (1 + √(8 * pp.q) * pp.B' * pp.key.β) ^ (pp.M * d) *
            (1 / √pp.q ^ (pp.M * d)) := by gcongr; exact c3.trans (by gcongr)
        _ = _ := by rw [Params.δ']; ring
    refine (sum_le_sum fun b _ => this b).trans (le_of_eq ?_)
    simp; ring

theorem coef_le (x : K) (i) : |P.b.repr x i| ≤ P.nrm x :=
  abs_le_sqrt (single_le_sum (f := fun i => P.b.repr x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

omit [NeZero d] in
/-- if A z/q + f = I + σ/q on the key's rows, then y = q f - σ lies in R and A z + y ≡ 0 -/
theorem key_eq (hv : pp.Valid) (a : pp.Vec) (z) (f σ : K) (I : P.R)
    (h : Row.lin ⟨pp.key, a, 0⟩ z + f = I + (pp.q : ℝ)⁻¹ • σ) : ∃ y : P.R, f = (pp.q : ℝ)⁻¹ • (y + σ) ∧
    ∑ k, a k * Ideal.Quotient.mk _ (z k) = - Ideal.Quotient.mk _ y := by
  have q0 : (pp.q : ℝ) ≠ 0 := by exact_mod_cast hv.prime.ne_zero
  refine ⟨pp.q * I - ∑ k, pp.lift (a k) * z k, ?_, ?_⟩
  · rw [← nsmul_eq_mul, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_add,
      smul_sub, smul_smul, inv_mul_cancel₀ q0, one_smul]
    simp only [Row.lin, Params.G, hv.plain, Bool.false_eq_true, if_false, one_mul] at h
    linear_combination h
  · have : (Ideal.Quotient.mk _ (pp.q : P.R) : Rq P pp.q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    simp only [map_sub, map_mul, this, zero_mul, zero_sub, neg_neg, map_sum, hv.lift]

/-- Lemma B8(a). A uniform matrix is sparse except with probability δ_A = δ⁰ + δ'. -/
theorem not_sparse (hv : pp.Valid) : dens {A : Fin pp.M → pp.Vec | ¬ Sparse A} ≤ pp.δA := by
  have := hv.finite
  refine le_trans (dens_mono fun A hA => ?_) ((short_hits hv 2 one_le_two le_rfl 0).trans (by simp [Params.δA]))
  obtain ⟨z, f, h1, h2, h3⟩ : ∃ z f, (∀ j, Row.lin ⟨pp.key, A j, 0⟩ z + f j ∈ P.R) ∧ pp.star z f ≤ √2 * pp.B' ∧
    ¬ (z = 0 ∧ f = 0) := by simpa [Sparse] using hA
  choose y hy using fun j => key_eq hv (A j) z (f j) 0 ⟨_, h1 j⟩ (by simp)
  refine ⟨z, y, fun z0 => h3 ⟨z0, funext fun j => ?_⟩, (funext fun j => (hy j).1 : f = _) ▸ h2, fun j => (hy j).2⟩
  subst z0
  refine small_zero P _ (by simpa [Row.lin] using h1 j) fun i => (coef_le _ i).trans_lt (lt_of_le_of_lt ?_ hv.sf_lt)
  have := hv.sf_pos; have := hv.B'_pos
  have := le_trans (le_add_of_nonneg_left (by positivity)) (sqrt_le_iff.1 h2).2
  rw [← sum_div, div_le_iff₀ (by positivity), ← mul_pow] at this
  exact abs_le_of_sq_le_sq' (le_trans (single_le_sum (f := fun k => P.nrm (f k) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)) this) (by positivity) |>.2

#print axioms separated
#print axioms theta
#print axioms not_sparse
end FieldChallenge
