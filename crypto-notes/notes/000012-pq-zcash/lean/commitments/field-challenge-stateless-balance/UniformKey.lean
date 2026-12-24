import Mathlib
import SparseMatrix
import BalanceTheorem
import Rows
/-! Lemma B11: a uniform key has no opening; and the last step of Theorem 3. -/
open Finset Module MeasureTheory Real

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ OpeningCounts
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type*} [Field F]
  {pp : Params P F}

theorem vol_eq {ι : Type*} [Fintype ι] [Nonempty ι] :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)).toReal = vol (Fintype.card ι) := by
  have : Nonempty (Fin (Fintype.card ι)) := Fin.pos_iff_nonempty.1 Fintype.card_pos
  rw [vol, EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall, Fintype.card_fin]

/-- integer points of a ball, counted by unit cubes -/
theorem cube_count {ι : Type*} [Fintype ι] [Nonempty ι] (t : ℝ) (ht : 0 < t) (S : Finset (ι → ℤ))
    (hS : ∀ x ∈ S, ∑ i, (x i : ℝ) ^ 2 ≤ t ^ 2) :
    (#S : ℝ) ≤ vol (Fintype.card ι) * (t + √(Fintype.card ι) / 2) ^ Fintype.card ι := by
  classical
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let e : (ι → ℤ) → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 fun i => x i
  have inj : Function.Injective e := fun x y h => funext fun i => by exact_mod_cast (congrArg (· i) h : (x i : ℝ) = y i)
  let C : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ => Set.Ico (-(1 / 2)) (1 / 2)
  have mp := PiLp.volume_preserving_ofLp ι
  have mC := MeasurableSet.univ_pi (δ := ι) fun _ => measurableSet_Ico (a := -(1 / 2 : ℝ)) (b := 1 / 2)
  have := packing (fun _ => t ^ 2) (fun _ => by positivity) t (√(Fintype.card ι) / 2) ht (by positivity) (by simp)
    (S.image e) (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      exact ⟨fun i => (x i : ℝ) ^ 2 / t ^ 2, fun i => ⟨by positivity, by simp [e, mul_div_cancel₀, ht.ne']⟩,
        by rw [← sum_div, div_le_one (by positivity)]; exact hS x hx⟩) C (mp.measurable mC)
    (fun y hy => by
      rw [EuclideanSpace.norm_eq, sqrt_le_iff, div_pow, sq_sqrt n0.le]
      refine ⟨by positivity, (sum_le_card_nsmul _ _ (1 / 4) fun i _ => ?_).trans (le_of_eq (by simp; ring))⟩
      obtain ⟨a, b⟩ := hy i trivial
      rw [Real.norm_eq_abs, sq_abs]; nlinarith)
    (fun p hp p' hp' y hy y' hy' h => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      obtain ⟨x', -, rfl⟩ := mem_image.1 hp'
      refine congrArg e (funext fun i => ?_)
      have h : (x i : ℝ) + y i = x' i + y' i := congrArg (· i) h
      obtain ⟨a, b⟩ := hy i trivial
      obtain ⟨a', b'⟩ := hy' i trivial
      have : |x i - x' i| < 1 := by
        have : |(x i : ℝ) - x' i| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        exact_mod_cast this
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this))
  rw [card_image_of_injective _ inj, mp.measure_preimage mC.nullMeasurableSet, Real.volume_pi_Ico] at this
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) this
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, vol_eq, ENNReal.toReal_ofReal (by positivity)] at this
  norm_num at this; linarith

/-- Lemma A2(d), second part: a nonzero c with |c| < √q is a unit modulo q -/
theorem short_unit (hv : pp.Valid) (c : P.R) (c0 : c ≠ 0) (hc : P.nrm c < √pp.q) :
    IsUnit (Ideal.Quotient.mk _ c : Rq P pp.q) := by
  have := Fact.mk hv.prime
  obtain ⟨k, hd⟩ := hv.pow2
  obtain ⟨𝔭, long, idx⟩ := ideals P pp.q hv.mod8 k hd
  have q1 : (1 : ℝ) ≤ pp.q := by exact_mod_cast hv.prime.pos
  refine (idx (Ideal.span {Ideal.Quotient.mk _ c}) fun h => ?_).2.elim Ideal.span_singleton_eq_top.1
    fun ⟨b, h⟩ => (c0 (long b c (h c (Ideal.mem_span_singleton_self _)) hc)).elim
  · obtain ⟨t, ht⟩ := mk_eq.1 ((Ideal.span_singleton_eq_bot.1 h).trans (map_zero _).symm)
    refine c0 (by
      rw [ht, show t = 0 from Subtype.ext (small_zero P _ t.2 fun l => by
        have a := (coef_le _ l).trans_lt (hc.trans_le (sqrt_le_self_iff.2 (.inr q1)))
        rw [ht, zero_add, ← nsmul_eq_mul, AddSubmonoidClass.coe_nsmul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul,
          abs_mul, Nat.abs_cast] at a
        nlinarith)]; simp)

/-- the posted value approximates t̂/q to within 1/2D in each coefficient -/
theorem frac_close (hv : pp.Valid) (D : ℕ+) (Γ : P.R) (i : Fin d) :
    |P.b.repr ((pp.q : ℝ)⁻¹ • (pp.that D Γ : K) - ((D : ℕ) : ℝ)⁻¹ • (pp.u D Γ : K)) i| ≤ 1 / (2 * (D : ℕ)) := by
  have q0 : (pp.q : ℝ) ≠ 0 := by exact_mod_cast hv.prime.ne_zero
  have D0 : (0 : ℝ) < (D : ℕ) := by exact_mod_cast D.pos
  have e := congrArg (fun x : P.R => P.b.repr (x : K) i) (md_add_dv D (pp.scale D Γ))
  have r : P.b.repr (pp.scale D Γ : K) i = ⌊(D : ℕ) * ((pp.q : ℝ)⁻¹ * P.b.repr Γ i) + 1 / 2⌋ := by
    rw [← bZ_cast, Params.scale, rnd, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp
  simp only [Params.that, Params.u, Params.ψ, ← nsmul_eq_mul, AddMemClass.coe_add, AddSubgroupClass.coe_sub,
    AddSubmonoidClass.coe_nsmul, map_add, map_sub, map_smul, map_nsmul, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.smul_apply] at e ⊢
  simp only [nsmul_eq_mul, smul_eq_mul] at e ⊢
  have a := Int.floor_le ((D : ℕ) * ((pp.q : ℝ)⁻¹ * P.b.repr Γ i) + 1 / 2)
  have b := Int.lt_floor_add_one ((D : ℕ) * ((pp.q : ℝ)⁻¹ * P.b.repr Γ i) + 1 / 2)
  rw [← r, ← e] at a b
  rw [show ∀ x y z : ℝ, (pp.q : ℝ)⁻¹ * (x - pp.q * y) - ((D : ℕ) : ℝ)⁻¹ * z =
    ((D : ℕ) * ((pp.q : ℝ)⁻¹ * x) - (z + (D : ℕ) * y)) / (D : ℕ) from fun x y z => by field_simp; ring,
    abs_div, abs_of_pos D0, ← div_div]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

noncomputable def Params.δop (pp : Params P F) : ℝ :=
  nc P pp.τ' * (√(1 / 2) ^ pp.d0 * pp.δ0 + pp.δ' + vol (pp.M * d) *
    (pp.B' * pp.key.β + d * pp.τ' * √pp.M / (2 * (pp.key.D : ℕ)) + √(pp.M * d) / (2 * pp.q)) ^ (pp.M * d))

/-- the key posted from residues b = t̂ mod q -/
noncomputable def Params.keyOf (pp : Params P F) (b : Fin pp.M → Rq P pp.q) (j : Fin pp.M) : P.R :=
  pp.u pp.key.D (pp.lift (b j))

theorem zero_slope (hv : pp.Valid) (hM : 0 < pp.M) (c : P.R) (c0 : c ≠ 0) (hc : P.nrm c ≤ pp.τ') :
    dens {b : Fin pp.M → Rq P pp.q | ∃ (f : Fin pp.M → K) (I : Fin pp.M → P.R), pp.star 0 f ≤ pp.B' ∧
      ∀ j, c * ((pp.key.D : ℕ) : ℝ)⁻¹ • (pp.keyOf b j : K) = f j - I j} ≤ vol (pp.M * d) *
      (pp.B' * pp.key.β + d * pp.τ' * √pp.M / (2 * (pp.key.D : ℕ)) + √(pp.M * d) / (2 * pp.q)) ^ (pp.M * d) := by
  classical
  have := hv.finite
  have : Nonempty (Fin pp.M) := ⟨⟨0, hM⟩⟩
  have q0 : (0 : ℝ) < pp.q := by exact_mod_cast hv.prime.pos
  have hf := hv.sf_pos; have hB := hv.B'_pos; have hτ := one_pos.trans_le hv.τ'_ge
  set ρ := pp.B' * pp.key.β + d * pp.τ' * √pp.M / (2 * (pp.key.D : ℕ)) with hρ
  let S := {b : Fin pp.M → Rq P pp.q | ∃ (f : Fin pp.M → K) (I : Fin pp.M → P.R), pp.star 0 f ≤ pp.B' ∧
      ∀ j, c * ((pp.key.D : ℕ) : ℝ)⁻¹ • (pp.keyOf b j : K) = f j - I j}
  have ex : ∀ b ∈ S, ∃ w : Fin pp.M → P.R, (∀ j, Ideal.Quotient.mk _ (w j) = Ideal.Quotient.mk _ c * b j) ∧
      ∑ p : Fin pp.M × Fin d, ((bZ P).repr (w p.1) p.2 : ℝ) ^ 2 ≤ (pp.q * ρ) ^ 2 := by
    rintro b ⟨f, I, h1, h2⟩
    let r : Fin pp.M → K := fun j =>
      (pp.q : ℝ)⁻¹ • (pp.that pp.key.D (pp.lift (b j)) : K) - ((pp.key.D : ℕ) : ℝ)⁻¹ • (pp.keyOf b j : K)
    refine ⟨fun j => c * pp.that pp.key.D (pp.lift (b j)) + pp.q * I j, fun j => ?_, ?_⟩
    · rw [mk_eq.2 ⟨_, rfl⟩, map_mul, (row_functions hv _ _ 0).2.2.2, hv.lift]
    have w : ∀ j, ((c * pp.that pp.key.D (pp.lift (b j)) + pp.q * I j : P.R) : K) = (pp.q : ℝ) • (f j + c * r j) :=
      fun j => by
        rw [mul_sub, h2, mul_smul_comm, ← nsmul_eq_mul, AddMemClass.coe_add, AddSubmonoidClass.coe_nsmul,
          ← Nat.cast_smul_eq_nsmul ℝ, add_sub_left_comm, sub_sub_cancel, smul_add, smul_smul,
          mul_inv_cancel₀ q0.ne', one_smul]; rfl
    have n1 : ‖stack P f‖ ≤ pp.B' * pp.key.β := by
      have := (sqrt_le_iff.1 h1).2
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero, Neg.nrm, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), map_zero,
        Finsupp.zero_apply, ← sum_div] at this
      rw [EuclideanSpace.norm_eq, sqrt_le_iff, Fintype.sum_prod_type]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, ← div_le_iff₀ (by positivity)]
      simpa [stack] using this
    have n2 : ‖stack P fun j => c * r j‖ ≤ d * pp.τ' * √pp.M / (2 * (pp.key.D : ℕ)) := by
      have hr : ∀ j, P.nrm (r j) ≤ √d / (2 * (pp.key.D : ℕ)) := fun j => by
        refine sqrt_le_iff.2 ⟨by positivity, (sum_le_card_nsmul _ _ ((1 / (2 * (pp.key.D : ℕ)) : ℝ) ^ 2) fun i _ =>
          sq_le_sq' (abs_le.1 (frac_close hv _ _ i)).1 (abs_le.1 (frac_close hv _ _ i)).2).trans (le_of_eq ?_)⟩
        rw [div_pow √(d : ℝ), sq_sqrt (by positivity)]; simp; ring
      rw [EuclideanSpace.norm_eq, sqrt_le_iff]
      refine ⟨by positivity, (sum_le_card_nsmul _ _ ((pp.τ' * (√d / (2 * (pp.key.D : ℕ)))) ^ 2) fun p _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((coeff_mul_le P _ _ p.2).trans
          (mul_le_mul hc (hr _) (sqrt_nonneg _) hτ.le)) 2).trans (le_of_eq ?_)⟩
      simp only [mul_pow, div_pow, sq_sqrt (Nat.cast_nonneg _)]; simp; ring
    have n3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add n1 n2)) 2
    rw [EuclideanSpace.real_norm_sq_eq] at n3
    simp only [bZ_cast]
    simp only [w, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, map_add, Finsupp.add_apply]
    exact mul_le_mul_of_nonneg_left n3 (by positivity)
  choose! w h1 h2 using ex
  have u := short_unit hv c c0 (hc.trans_lt hv.τ'_lt)
  have cnt := cube_count (pp.q * ρ) (by positivity) ((Set.toFinite S).toFinset.image fun b (p : Fin pp.M × Fin d) =>
    (bZ P).repr (w b p.1) p.2) fun x hx => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      exact h2 b ((Set.Finite.mem_toFinset _).1 hb)
  rw [card_image_of_injOn fun b hb b' hb' e => funext fun j => u.mul_left_cancel (by
      rw [← h1 b (by simpa using hb), ← h1 b' (by simpa using hb'),
        show w b j = w b' j from (bZ P).repr.injective (Finsupp.ext fun i => congrFun e (j, i))]),
    ← Set.ncard_eq_toFinset_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at cnt
  have qd : (pp.q : ℝ) ^ (pp.M * d) ≤ Nat.card (Fin pp.M → Rq P pp.q) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (card_Rq P _ hv.prime.pos).2 _
  have v0 : 0 ≤ vol (pp.M * d) := ENNReal.toReal_nonneg
  refine (div_le_div₀ (by positivity) cnt (by positivity) qd).trans (le_of_eq ?_)
  rw [mul_div_assoc, ← div_pow]; congr 2; push_cast; field_simp

/-- Lemma B11. For uniform A and uniform residues t̂ mod q, the key has an opening with probability at most δ_op. -/
theorem no_opening (hv : pp.Valid) (hM : 0 < pp.M) :
    dens {p : (Fin pp.M → Rq P pp.q) × (Fin pp.M → pp.Vec) | Nonempty (Opening (keyRows p.2 (pp.keyOf p.1)))} ≤
      pp.δop := by
  classical
  have := hv.finite
  let C := (ball_finite (P := P) pp.τ').toFinset
  let W : P.R → Set ((Fin pp.M → Rq P pp.q) × (Fin pp.M → pp.Vec)) := fun c =>
    {p | ∃ o : Opening (keyRows p.2 (pp.keyOf p.1)), o.c = c}
  refine (dens_mono (t := ⋃ c ∈ C, W c) ?_).trans ((dens_biUnion C W).trans ?_)
  · rintro p ⟨o⟩
    exact Set.mem_biUnion (x := o.c) ((Set.Finite.mem_toFinset _).2 o.hc) ⟨o, rfl⟩
  rw [Params.δop, nc, Set.ncard_eq_toFinset_card _ (ball_finite _), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun c hc => ?_
  have s := short_hits hv 1 le_rfl one_le_two
  have s0 := (dens_nonneg _).trans (s 0)
  rcases eq_or_ne c 0 with rfl | c0
  · rw [show W 0 = ∅ from Set.eq_empty_of_forall_notMem fun p ⟨o, e⟩ => o.unit (by rw [e, map_zero])]
    have v0 : 0 ≤ vol (pp.M * d) := ENNReal.toReal_nonneg
    have := hv.sf_pos; have := hv.B'_pos; have := one_pos.trans_le hv.τ'_ge
    simp only [dens, Set.ncard_empty, Nat.cast_zero, zero_div]; positivity
  refine (dens_prod _ _ _ s0 fun b hb => le_trans (dens_mono ?_)
    (s fun j => (pp.q : ℝ) • (c * ((pp.key.D : ℕ) : ℝ)⁻¹ • (pp.keyOf b j : K)))).trans
    ((add_le_add_left (zero_slope hv hM c c0 ((ball_finite pp.τ').mem_toFinset.1 hc)) _).trans (add_comm _ _).le)
  rintro A ⟨o, rfl⟩
  have q0 : (pp.q : ℝ) ≠ 0 := by exact_mod_cast hv.prime.ne_zero
  have e : ∀ j, o.c * ((pp.key.D : ℕ) : ℝ)⁻¹ • (pp.keyOf b j : K) =
    Row.lin ⟨pp.key, A j, 0⟩ o.z + o.f (.inl j) - o.I (.inl j) := fun j => o.eq (.inl j)
  choose y hy using fun j => key_eq hv (A j) o.z (o.f (.inl j))
    ((pp.q : ℝ) • (o.c * ((pp.key.D : ℕ) : ℝ)⁻¹ • (pp.keyOf b j : K))) (o.I (.inl j))
    (by rw [smul_smul, inv_mul_cancel₀ q0, one_smul, e]; ring)
  refine ⟨o.z, y, fun z0 => hb ⟨_, fun j => o.I (.inl j), z0 ▸ o.hz, fun j => by simp [e, z0, Row.lin]⟩, ?_,
    fun j => (hy j).2⟩
  simpa only [← (hy _).1, sqrt_one, one_mul] using o.hz

/-- The last step of Theorem 3: under a key with no opening, fewer than n* challenges have an answer at any input. -/
theorem few_answers (hv : pp.Valid) {ρ Y : Type*} [AddCommGroup Y] [Module F Y] (S : Stmt pp ρ Y) (W Θ)
    (h : IsEmpty (Opening (keyRows S.A S.t1))) (C : Finset F) (hC : ∀ c ∈ C, ∃ pf : Proof pp ρ, pf.Answers S W Θ c) :
    #C < pp.nstar := by
  by_contra hn
  have : Nonempty (Proof pp ρ) := ⟨⟨0, 0, 0⟩⟩
  choose! pf hπ using hC
  obtain ⟨-, -, -, -, -, o, -⟩ := extraction hv S W Θ C pf hπ (not_lt.1 hn)
  exact h.false o.key

#print axioms short_unit
#print axioms frac_close
#print axioms no_opening
#print axioms few_answers
end FieldChallenge
