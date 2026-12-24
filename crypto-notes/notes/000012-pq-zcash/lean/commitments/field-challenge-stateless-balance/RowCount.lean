import Mathlib
import OpeningNorms
import RankinCount
/-! The one-row count for two openings, glued in ℝ[X]/(X^d+1). -/

open Finset Module

open Finset Module MeasureTheory

namespace SlopeRowCount
open OneWordPerRow OpeningCounts
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K)
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- coefficient vector -/
noncomputable def co : K ≃ₗ[ℝ] E d := P.b.equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
omit [NeZero d] in
theorem co_apply (x : K) (i : Fin d) : co P x i = P.b.repr x i := rfl
omit [NeZero d] in
theorem co_norm (x : K) : ‖co P x‖ = P.nrm x := by
  rw [EuclideanSpace.norm_eq, Neg.nrm]; simp [co_apply]

theorem conj_rev (ω : ℂ) (hω : IsPrimitiveRoot ω (2 * d)) (v : Fin d → K →ₐ[ℝ] ℂ)
    (hv : ∀ j, v j P.X = ω ^ (2 * (j : ℕ) + 1)) (x : K) (j : Fin d) :
    v j.rev x = (starRingEnd ℂ) (v j x) := by
  have d0 := NeZero.pos d
  have n1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  let pb : PowerBasis ℝ K := ⟨P.X, d, P.b, P.hb⟩
  have : v j.rev = (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp (v j) := by
    apply pb.algHom_ext
    show v j.rev P.X = (starRingEnd ℂ) (v j P.X)
    rw [hv, hv, ← Complex.inv_eq_conj (by simp [n1])]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Fin.val_rev, show 2 * (d - (j + 1)) + 1 + (2 * j + 1) = 2 * d by
      have := j.2; omega, hω.pow_eq_one]
  rw [this]; rfl

omit [NeZero d] in
theorem hartley (y : Fin d → ℂ) (hy : ∀ j, y j.rev = (starRingEnd ℂ) (y j)) (g : Fin d → ℝ)
    (hg : ∀ j, g j.rev = g j) :
    ∑ j, ((y j).re + (y j).im) ^ 2 * g j = ∑ j, ‖y j‖ ^ 2 * g j := by
  have h := Equiv.sum_comp Fin.revPerm (fun j => (y j).re * (y j).im * g j)
  simp only [Fin.revPerm_apply, hy, hg, Complex.conj_re, Complex.conj_im, mul_neg, neg_mul,
    sum_neg_distrib] at h
  have e : ∀ j, ((y j).re + (y j).im) ^ 2 * g j = ‖y j‖ ^ 2 * g j + 2 * ((y j).re * (y j).im * g j) := by
    intro j; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [e, sum_add_distrib, ← mul_sum]
  linarith

theorem row_count (c c' : K) (τ β r : ℝ) (hτ : 0 < τ) (hβ : 0 < β) (hr : 0 < r)
    (h1 : P.nrm c ≤ τ) (h2 : P.nrm c' ≤ τ) (Λ : AddSubgroup (E d)) [Countable Λ]
    (cov : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ r) (F0 : Set (E d)) (m0 : MeasurableSet F0)
    (u0 : ∀ x ∈ F0, ∀ x' ∈ F0, x - x' ∈ Λ → x = x') (S : Finset (E d))
    (hS : ∀ p ∈ S, p ∈ Λ ∧ ∃ f f', P.nrm f ≤ 2 * β ∧ P.nrm f' ≤ 2 * β ∧
      p = co P (c' * f - c * f')) :
    S.card * volume F0 ≤ ENNReal.ofReal ((4 * τ * β + r) ^ d) *
      volume (Metric.closedBall (0 : E d) 1) := by
  classical
  obtain ⟨ω, v, hω, hv⟩ := places P
  have d0 : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have cr := conj_rev P ω hω v hv
  have par : ∀ x t, P.nrm x ≤ t → ∑ j, ‖v j x‖ ^ 2 ≤ d * t ^ 2 := fun x t h => by
    rw [parseval P ω hω v hv]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    exact mul_le_mul_of_nonneg_left this d0.le
  let H : K →ₗ[ℝ] E d :=
    { toFun := fun x => WithLp.toLp 2 fun j => ((v j x).re + (v j x).im) / Real.sqrt d
      map_add' := fun x y => by ext j; simp; ring
      map_smul' := fun t x => by ext j; simp; ring }
  have Hsq : ∀ x j, H x j ^ 2 = ((v j x).re + (v j x).im) ^ 2 / d := fun x j => by
    show (_ / Real.sqrt d) ^ 2 = _
    rw [div_pow, Real.sq_sqrt d0.le]
  let U0 : E d →ₗᵢ[ℝ] E d := ⟨H.comp (co P).symm.toLinearMap, fun x => by
    obtain ⟨y, rfl⟩ := (co P).surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [co_norm, ← pow_left_inj₀ (norm_nonneg _) (show 0 ≤ P.nrm y from Real.sqrt_nonneg _) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq]
    have := hartley (fun j => v j y) (cr y) (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, parseval P ω hω v hv] at this
    simp only [Hsq, ← sum_div, this]
    rw [mul_div_cancel_left₀ _ d0.ne']⟩
  let U := U0.toLinearIsometryEquiv rfl
  have hU : ∀ x, U (co P x) = H x := fun x => by
    show H ((co P).symm (co P x)) = _
    simp
  let Λ' : AddSubgroup (E d) := Λ.comap U.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom
  have mem : ∀ x, x ∈ Λ' ↔ U.symm x ∈ Λ := fun x => Iff.rfl
  have : Countable Λ' := Function.Injective.countable
    (f := fun x : Λ' => (⟨U.symm x, x.2⟩ : Λ)) fun x y h =>
      Subtype.ext (U.symm.injective (congrArg Subtype.val h))
  have key := lattice_count (fun j => 8 * β ^ 2 * (‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2)) (fun j => by positivity)
    (4 * τ * β) r (by positivity) hr
    (ellipsoid (fun j => v j c) (fun j => v j c') τ β 1 1 hβ one_pos one_pos
      (by simpa using par c τ h1) (by simpa using par c' τ h2)).1 Λ'
    (fun x => by
      obtain ⟨l, hl, h⟩ := cov (U.symm x)
      refine ⟨U l, by simpa [mem] using hl, ?_⟩
      rw [← U.symm.norm_map]; simpa using h)
    (U.symm ⁻¹' F0) (U.symm.continuous.measurable m0)
    (fun x hx x' hx' h => U.symm.injective (u0 _ hx _ hx' (by rwa [mem, map_sub] at h)))
    (S.image U) ?_
  · rwa [card_image_of_injective _ U.injective, U.symm.measurePreserving.measure_preimage
      m0.nullMeasurableSet, Fintype.card_fin] at key
  intro p0 hp0
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hp0
  obtain ⟨hl, f, f', k1, k2, rfl⟩ := hS p hp
  refine ⟨by simpa [mem] using hl, ?_⟩
  rw [hU]
  set x := c' * f - c * f' with hx
  have pl : ∀ j, ‖v j x‖ ^ 2 ≤ (‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2) * (‖v j f‖ ^ 2 + ‖v j f'‖ ^ 2) := fun j => by
    rw [hx, map_sub, map_mul, map_mul]; exact place _ _ _ _
  refine ⟨fun j => H x j ^ 2 / (8 * β ^ 2 * (‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2)), fun j => ⟨by positivity, ?_⟩, ?_⟩
  · by_cases z : ‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2 = 0
    · have := pl j
      rw [z, zero_mul] at this
      have : v j x = 0 := by simpa using le_antisymm this (sq_nonneg _)
      simp [Hsq, this]
    · rw [mul_div_cancel₀ _ (mul_ne_zero (by positivity) z)]
  · have := hartley (fun j => v j x) (cr x) (fun j => (d * (8 * β ^ 2 * (‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2)))⁻¹)
      (fun j => by simp [cr])
    simp only [Hsq, div_div]
    simp only [div_eq_mul_inv, this]
    have st : ∀ j, ‖v j x‖ ^ 2 * (d * (8 * β ^ 2 * (‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2)))⁻¹
        ≤ (‖v j f‖ ^ 2 + ‖v j f'‖ ^ 2) / (d * (8 * β ^ 2)) := fun j => by
      by_cases z : ‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2 = 0
      · rw [z]; simp; positivity
      · have z' : 0 < ‖v j c‖ ^ 2 + ‖v j c'‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm z)
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right (pl j) (show 0 ≤ d * (8 * β ^ 2) by positivity)
        linarith
    refine (sum_le_sum fun j _ => st j).trans ?_
    rw [← sum_div, sum_add_distrib, div_le_one (by positivity)]
    have := par f _ k1; have := par f' _ k2
    linarith

def XR : P.R := ⟨P.X, Algebra.self_mem_adjoin_singleton ℤ _⟩
abbrev Rq (q : ℕ) := P.R ⧸ Ideal.span {(q : P.R)}
noncomputable def mq (q : ℕ) : P.R →+ E d where
  toFun j := co P ((q : ℝ)⁻¹ • (j : K))
  map_zero' := by simp
  map_add' a b := by simp
omit [NeZero d] in
theorem mq_apply (q : ℕ) (j : P.R) (i : Fin d) : mq P q j i = P.b.repr j i / q := by
  show P.b.repr ((q : ℝ)⁻¹ • (j : K)) i = _
  simp [div_eq_inv_mul]
instance : Countable P.R := by
  choose n hn using fun (x : P.R) => int_coeff P x x.2
  exact Function.Injective.countable (f := n) fun x y h =>
    Subtype.ext (P.b.repr.injective (Finsupp.ext fun i => by rw [hn, hn, h]))
omit [NeZero d] in
theorem coe_sum (n : Fin d → ℤ) : ((∑ i, (n i : P.R) * XR P ^ (i:ℕ) : P.R) : K) = ∑ i, (n i : ℝ) • P.b i := by
  simp [XR, P.hb, Algebra.smul_def]

theorem card_Rq (q : ℕ) (hq : 0 < q) : Finite (Rq P q) ∧ q ^ d ≤ Nat.card (Rq P q) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  let e : (Fin d → Fin q) → Rq P q := fun t =>
    Ideal.Quotient.mk _ (∑ i, (((t i : ℕ) : ℤ) : P.R) * XR P ^ (i:ℕ))
  have sj : Function.Surjective e := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    choose n hn using int_coeff P x x.2
    have hx : x = ∑ i, (n i : P.R) * XR P ^ (i:ℕ) := Subtype.ext (by
      rw [coe_sum]; simp only [← hn, Basis.sum_repr])
    have a := fun i => Int.emod_nonneg (n i) (show (q:ℤ) ≠ 0 by omega)
    have b := fun i => Int.emod_lt_of_pos (n i) (show (0:ℤ) < q by omega)
    refine ⟨fun i => ⟨(n i % q).toNat, by have := a i; have := b i; omega⟩, ?_⟩
    rw [hx]
    refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)
    rw [← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [← sub_mul, Int.toNat_of_nonneg (a i), Int.emod_def]
    exact Dvd.dvd.mul_right ⟨-((n i / q : ℤ) : P.R), by push_cast; ring⟩ _
  have := Finite.of_surjective e sj
  refine ⟨this, ?_⟩
  have inj : Function.Injective e := by
    intro t t' h
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
    have h2 : ∀ i, ((t i : ℕ) : ℝ) - (t' i : ℕ) = q * P.b.repr y i := fun i => by
      have := congrArg (fun z : P.R => P.b.repr (z : K) i) hy
      simp only [AddSubgroupClass.coe_sub, coe_sum, ← nsmul_eq_mul, map_sub, Finsupp.sub_apply,
        Basis.repr_sum_self] at this
      rw [AddSubmonoidClass.coe_nsmul, map_nsmul] at this
      simpa using this
    have y0 : (y : K) = 0 := small_zero P _ y.2 fun i => by
      have a : ((t i : ℕ) : ℝ) < q := by exact_mod_cast (t i).2
      have b : ((t' i : ℕ) : ℝ) < q := by exact_mod_cast (t' i).2
      have := h2 i
      have a0 : (0:ℝ) ≤ (t i : ℕ) := by positivity
      have b0 : (0:ℝ) ≤ (t' i : ℕ) := by positivity
      rw [abs_lt]; constructor <;> nlinarith
    funext i
    have := h2 i
    rw [y0] at this
    simp only [map_zero, Finsupp.zero_apply, mul_zero, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this)
  simpa using Nat.card_le_card_of_injective e inj

/-- covering radius of J/q from one invertible x0 ∈ J. -/
theorem cov_ideal (q : ℕ) (hq : 0 < q) (J : Ideal P.R) (x0 : P.R) (hx : x0 ∈ J) (hu : IsUnit (x0 : K))
    (s : ℝ) (hs : P.nrm x0 ≤ s) (x : E d) :
    ∃ j ∈ J, ‖x - mq P q j‖ ≤ Real.sqrt d * s / (2 * q) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨k, rfl⟩ := (co P).surjective x
  obtain ⟨y, hy⟩ := hu.exists_left_inv
  obtain ⟨n, hn⟩ := covering univ (fun i : Fin d => co P ((q:ℝ)⁻¹ • (P.b i * x0)))
    (P.b.repr ((q:ℝ) • (k * y)))
  refine ⟨(∑ i, (n i : P.R) * XR P ^ (i:ℕ)) * x0, J.mul_mem_left _ hx, ?_⟩
  have lin : ∀ t : Fin d → ℝ, ∑ i, t i • co P ((q:ℝ)⁻¹ • (P.b i * x0))
      = co P ((q:ℝ)⁻¹ • ((∑ i, t i • P.b i) * x0)) := fun t => by
    simp only [sum_mul, smul_sum, map_sum, smul_mul_assoc, map_smul]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  simp only [sub_smul, sum_sub_distrib, lin, Basis.sum_repr] at hn
  rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ q0.ne', one_smul, mul_assoc, hy, mul_one,
    ← coe_sum] at hn
  have s0 : 0 ≤ P.nrm x0 := Real.sqrt_nonneg _
  have s1 : 0 ≤ s := s0.trans hs
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  refine hn.trans ?_
  simp only [map_smul, norm_smul, co_norm, P.hb, nrm_X_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, norm_inv, Real.norm_natCast]
  rw [div_pow, mul_pow (Real.sqrt d), Real.sq_sqrt (by positivity)]
  calc _ ≤ (d:ℝ) * ((q:ℝ)⁻¹ * s) ^ 2 / 4 := by gcongr
    _ = _ := by field_simp; norm_num

/-- a measurable set of volume |R/J|/q^d with no two points congruent mod J/q. -/
theorem boxes (q : ℕ) (hq : 0 < q) {U : Type*} [CommRing U] [Fintype U] (ψ : P.R →+* U)
    (sj : Function.Surjective ψ) : ∃ F0 : Set (E d), MeasurableSet F0 ∧
    (∀ x ∈ F0, ∀ x' ∈ F0, ∀ j, ψ j = 0 → mq P q j = x - x' → x = x') ∧
    volume F0 = Fintype.card U * ENNReal.ofReal (1 / q) ^ d := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  choose σ hσ using sj
  let B : U → Set (E d) := fun u => WithLp.ofLp ⁻¹' Set.pi Set.univ fun i =>
    Set.Ico (P.b.repr (σ u) i / q) (P.b.repr (σ u) i / q + 1 / q)
  have mp := PiLp.volume_preserving_ofLp (Fin d)
  have mB : ∀ u, MeasurableSet (B u) := fun u =>
    mp.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have key : ∀ u u' x x', x ∈ B u → x' ∈ B u' → ∀ j, ψ j = 0 → mq P q j = x - x' → u = u' ∧ x = x' := by
    intro u u' x x' h h' j hj e
    have z : ((σ u - σ u' - j : P.R) : K) = 0 := small_zero P _ (σ u - σ u' - j).2 fun i => by
      have e1 : P.b.repr j i / q = x i - x' i := by rw [← mq_apply, e]; rfl
      obtain ⟨a1, a2⟩ := h i trivial
      obtain ⟨b1, b2⟩ := h' i trivial
      simp only [AddSubgroupClass.coe_sub, map_sub, Finsupp.sub_apply]
      rw [← add_div, lt_div_iff₀ q0] at a2 b2
      rw [div_le_iff₀ q0] at a1 b1
      rw [div_eq_iff q0.ne'] at e1
      rw [abs_lt]; constructor <;> linarith
    have z : σ u - σ u' - j = 0 := Subtype.ext z
    have := congrArg ψ z
    rw [map_sub, map_sub, hσ, hσ, hj, map_zero, sub_zero, sub_eq_zero] at this
    subst this
    have : j = 0 := by simpa using z
    rw [this, map_zero] at e
    exact ⟨rfl, sub_eq_zero.mp e.symm⟩
  refine ⟨⋃ u, B u, MeasurableSet.iUnion mB, ?_, ?_⟩
  · intro x hx x' hx' j hj e
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hx
    obtain ⟨u', hu'⟩ := Set.mem_iUnion.mp hx'
    exact (key u u' x x' hu hu' j hj e).2
  · rw [measure_iUnion (fun u u' hne => Set.disjoint_left.mpr fun x h h' =>
      hne (key u u' x x h h' 0 (map_zero _) (by simp)).1) mB]
    have : ∀ u, volume (B u) = ENNReal.ofReal (1 / q) ^ d := fun u => by
      rw [mp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
        Real.volume_pi_Ico]
      simp
    simp [this]

theorem row_core {N Q : Type*} [Fintype N] [CommRing Q] [Finite Q] (π : P.R →+* Q) (q : ℕ) (hq : 0 < q)
    (cq : q ^ d ≤ Nat.card Q) (πq : π q = 0) (G : P.R)
    (hG : IsUnit (π G : Q)) (w : N → P.R)
    (lift : Q → P.R) (hl : ∀ a, π (lift a) = a)
    (c c' : K) (τ β s : ℝ) (hτ : 0 < τ) (hβ : 0 < β) (s0 : 0 < s)
    (h1 : P.nrm c ≤ τ) (h2 : P.nrm c' ≤ τ) (x0 : P.R) (hu : IsUnit (x0 : K)) (hs : P.nrm x0 ≤ s)
    (hx : (π x0 : Q) ∈
      Ideal.span (Set.range fun k => (π (w k) : Q)))
    (Bad : Finset (N → Q))
    (hB : ∀ a ∈ Bad, ∃ f f', P.nrm f ≤ 2 * β ∧ P.nrm f' ≤ 2 * β ∧
      (q : ℝ)⁻¹ • ((G * ∑ k, lift (a k) * w k : P.R) : K) + (c' * f - c * f') ∈ P.R) :
    (Bad.card : ENNReal) ≤ Nat.card (N → Q) *
      (ENNReal.ofReal ((4 * τ * β + Real.sqrt d * s / (2 * q)) ^ d) *
        volume (Metric.closedBall (0 : E d) 1)) := by
  classical
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have d0 : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  obtain ⟨g, hg⟩ := hG
  obtain ⟨u1, u2⟩ := uniform_ideal g (fun k => π (w k))
  set J := Ideal.span (Set.range fun k => π (w k)) with hJ
  let φ : (N → Q) → Q := fun a => g * ∑ k, a k * π (w k)
  let ψ := (Ideal.Quotient.mk J).comp π
  have : Finite (Q ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have := Fintype.ofFinite (Q ⧸ J)
  obtain ⟨F0, m0, u0, v0⟩ := boxes P q hq ψ
    (Ideal.Quotient.mk_surjective.comp fun a => ⟨_, hl a⟩)
  let Λ := (RingHom.ker ψ).toAddSubgroup.map (mq P q)
  have : Countable Λ := ((Set.countable_range (mq P q)).mono (Set.image_subset_range _ _)).to_subtype
  have ex : ∀ y ∈ Bad.image φ, ∃ j : P.R, π j = -y ∧ ψ j = 0 ∧ ∃ f f', P.nrm f ≤ 2 * β ∧
      P.nrm f' ≤ 2 * β ∧ mq P q j = co P (c' * f - c * f') := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    obtain ⟨f, f', k1, k2, hI⟩ := hB a ha
    have e : π (q * ⟨_, hI⟩ - G * ∑ k, lift (a k) * w k) = -φ a := by
      rw [map_sub, map_mul, πq, zero_mul, zero_sub, map_mul, map_sum]
      simp only [φ, map_mul, hl, hg]
    refine ⟨_, e, ?_, f, f', k1, k2, ?_⟩
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (e ▸ J.neg_mem (u1 a))
    · show co P _ = _
      congr 1
      rw [← nsmul_eq_mul, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_nsmul,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ q0.ne', one_smul]
      simp
  choose! j hj using ex
  have key := row_count P c c' τ β (Real.sqrt d * s / (2 * q)) hτ hβ (by positivity) h1 h2 Λ
    (fun x => by
      obtain ⟨i, hi, h⟩ := cov_ideal P q hq (RingHom.ker ψ) x0
        (Ideal.Quotient.eq_zero_iff_mem.mpr hx) hu s hs x
      exact ⟨_, ⟨i, hi, rfl⟩, h⟩) F0 m0
    (fun x hx x' hx' ⟨i, hi, h⟩ => u0 x hx x' hx' i hi h)
    ((Bad.image φ).image fun y => mq P q (j y))
    (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      exact ⟨⟨_, (hj y hy).2.1, rfl⟩, (hj y hy).2.2⟩)
  rw [card_image_of_injOn (fun y hy y' hy' h => by
    have h' : (j y : K) = j y' := smul_right_injective K (inv_ne_zero q0.ne') ((co P).injective h)
    have := (hj y hy).1
    rw [Subtype.ext h', (hj y' hy').1] at this
    exact (neg_injective this).symm), v0] at key
  have n1 : Bad.card * Nat.card J ≤ (Bad.image φ).card * Nat.card (N → Q) := by
    rw [card_eq_sum_card_image φ Bad, sum_mul, ← smul_eq_mul (Bad.image φ).card]
    refine sum_le_card_nsmul _ _ _ fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.mp hy
    rw [← u2 _ (u1 a), ← Nat.card_eq_finsetCard]
    refine Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
      (fun b => ⟨b.1, (mem_filter.mp b.2).2⟩) fun b b' h => Subtype.ext (Subtype.mk.inj h))
  have n2 := Submodule.card_eq_card_quotient_mul_card J
  rw [Nat.card_eq_fintype_card (α := Q ⧸ J)] at n2
  have n3 : Bad.card * q ^ d ≤ Nat.card (N → Q) * ((Bad.image φ).card * Fintype.card (Q ⧸ J)) := by
    have := Nat.mul_le_mul_right (Fintype.card (Q ⧸ J)) n1
    have := Nat.mul_le_mul_left Bad.card (cq.trans n2.le)
    nlinarith
  have one : (q : ENNReal) ^ d * ENNReal.ofReal (1 / q) ^ d = 1 := by
    rw [← mul_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul q0.le, mul_one_div_cancel q0.ne']; simp
  have n4 : (Bad.card : ENNReal) * q ^ d ≤ Nat.card (N → Q) *
      ((Bad.image φ).card * Fintype.card (Q ⧸ J)) := by exact_mod_cast n3
  calc (Bad.card : ENNReal) = Bad.card * q ^ d * ENNReal.ofReal (1 / q) ^ d := by rw [mul_assoc, one, mul_one]
    _ ≤ _ := mul_le_mul_left n4 _
    _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_right key _

/-- One row. c, c', w fixed before a; G a unit mod q; x0 an invertible element of norm
≤ s in J = (w's entries, q); lift any fixed lift. The fraction of a ∈ R_q^N for which some f, f' of
norm ≤ 2β have G<a,w>/q + c'f - cf' ∈ R is ≤ kap_d (4τβ + √d s/(2q))^d. -/
theorem row_fraction {N : Type*} [Fintype N] (q : ℕ) (hq : 0 < q) (G : P.R)
    (hG : IsUnit (Ideal.Quotient.mk _ G : Rq P q)) (w : N → P.R)
    (lift : Rq P q → P.R) (hl : ∀ a, Ideal.Quotient.mk _ (lift a) = a)
    (c c' : K) (τ β s : ℝ) (hτ : 0 < τ) (hβ : 0 < β) (s0 : 0 < s)
    (h1 : P.nrm c ≤ τ) (h2 : P.nrm c' ≤ τ) (x0 : P.R) (hu : IsUnit (x0 : K)) (hs : P.nrm x0 ≤ s)
    (hx : (Ideal.Quotient.mk _ x0 : Rq P q) ∈
      Ideal.span (Set.range fun k => (Ideal.Quotient.mk _ (w k) : Rq P q)))
    (Bad : Finset (N → Rq P q))
    (hB : ∀ a ∈ Bad, ∃ f f', P.nrm f ≤ 2 * β ∧ P.nrm f' ≤ 2 * β ∧
      (q : ℝ)⁻¹ • ((G * ∑ k, lift (a k) * w k : P.R) : K) + (c' * f - c * f') ∈ P.R) :
    (Bad.card : ENNReal) ≤ Nat.card (N → Rq P q) *
      (ENNReal.ofReal ((4 * τ * β + Real.sqrt d * s / (2 * q)) ^ d) *
        volume (Metric.closedBall (0 : E d) 1)) := by
  have := (card_Rq P q hq).1
  exact row_core P (Ideal.Quotient.mk _) q hq (card_Rq P q hq).2
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) G hG w lift hl c c' τ β s
    hτ hβ s0 h1 h2 x0 hu hs hx Bad hB

/-- s = √(dq) gives the radius d/(2√q). -/
theorem r_val (d q : ℝ) (hd : 0 ≤ d) (hq : 0 < q) :
    Real.sqrt d * Real.sqrt (d * q) / (2 * q) = d / (2 * Real.sqrt q) := by
  have := Real.sqrt_pos.mpr hq
  rw [Real.sqrt_mul hd, ← mul_assoc, Real.mul_self_sqrt hd]
  conv_lhs => rw [← Real.mul_self_sqrt hq.le, Real.sqrt_mul_self this.le]
  field_simp
/-- lam1(J) ≤ √(dq) when |R/J|² ≤ q^d (pigeonhole). -/
theorem short {U : Type*} [CommRing U] [Finite U] (ψ : P.R →+* U) (q : ℕ)
    (h : Nat.card U ^ 2 ≤ q ^ d) : ∃ x : P.R, x ≠ 0 ∧ ψ x = 0 ∧ P.nrm x ≤ Real.sqrt (d * q) := by
  have := Fintype.ofFinite U
  let e : (Fin d → Fin (q.sqrt + 1)) → P.R := fun t => ∑ i, (((t i : ℕ) : ℤ) : P.R) * XR P ^ (i:ℕ)
  obtain ⟨t, t', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t => ψ (e t)) (by
    rw [← Nat.card_eq_fintype_card]
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
    refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (h.trans_lt ?_)
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_sqrt' q) (NeZero.ne d))
  have co : ∀ i, P.b.repr ((e t - e t' : P.R) : K) i = ((t i : ℕ) : ℝ) - (t' i : ℕ) := fun i => by
    simp only [e, AddSubgroupClass.coe_sub, coe_sum, map_sub, Finsupp.sub_apply, Basis.repr_sum_self]
    simp
  refine ⟨e t - e t', fun z => hne (funext fun i => ?_), by rw [map_sub, sub_eq_zero]; exact he, ?_⟩
  · have := co i
    rw [z] at this
    simp only [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply] at this
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp this.symm)
  · apply Real.sqrt_le_sqrt
    have := sum_le_card_nsmul univ (fun i => P.b.repr ((e t - e t' : P.R) : K) i ^ 2) (q : ℝ) fun i _ => by
      rw [co]
      have a : ((t i : ℕ) : ℝ) ≤ q.sqrt := by exact_mod_cast Nat.le_of_lt_succ (t i).2
      have b : ((t' i : ℕ) : ℝ) ≤ q.sqrt := by exact_mod_cast Nat.le_of_lt_succ (t' i).2
      have c : (q.sqrt : ℝ) ^ 2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
      have a0 : (0:ℝ) ≤ (t i : ℕ) := by positivity
      have b0 : (0:ℝ) ≤ (t' i : ℕ) := by positivity
      exact (sq_le_sq' (by linarith) (by linarith)).trans c
    simpa using this

/-- d a power of two: nonzero elements of R are invertible in K. -/
theorem unit_of_ne (k : ℕ) (hd : d = 2 ^ k) (x : P.R) (hx : x ≠ 0) : IsUnit (x : K) := by
  obtain ⟨ω, v, hω, hv⟩ := places P
  have d0 := NeZero.pos d
  have deg : (minpoly ℚ ω).natDegree = d := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hω (by omega), Polynomial.natDegree_cyclotomic, hd,
      ← pow_succ', Nat.totient_prime_pow_succ Nat.prime_two]; simp
  have li := linearIndependent_pow (K := ℚ) ω
  rw [deg] at li
  let φ : P.R →+* ℂ := (v 0).toRingHom.comp P.R.val.toRingHom
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    choose n hn using int_coeff P y y.2
    have e : v 0 (∑ i, P.b.repr y i • P.b i) = 0 := by rw [Basis.sum_repr]; exact hy
    have := Fintype.linearIndependent_iff.mp li (fun i => (n i : ℚ)) (by
      simpa [hn, P.hb, hv, Algebra.smul_def] using e)
    refine Subtype.ext (P.b.repr.injective (Finsupp.ext fun i => ?_))
    have : n i = 0 := by exact_mod_cast this i
    simp [hn, this]
  have := inj.isDomain φ
  have hi : IsIntegral ℤ P.X := ⟨Polynomial.X ^ d + Polynomial.C 1,
    Polynomial.monic_X_pow_add_C 1 (NeZero.ne d), by simp [P.hX]⟩
  have : Module.Finite ℤ P.R := Algebra.finite_adjoin_simple_of_isIntegral hi
  obtain ⟨n, hn, n0⟩ := (Submodule.ne_bot_iff _).mp (Ideal.comap_ne_bot_of_integral_mem (R := ℤ) hx
    (Ideal.mem_span_singleton_self x) (IsIntegral.of_finite ℤ x))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hn)
  have e : algebraMap ℝ K n = (x : K) * y := by simpa using congrArg Subtype.val hy
  exact isUnit_of_mul_isUnit_left (e ▸ (IsUnit.mk0 (n:ℝ) (by exact_mod_cast n0)).map _)

/-- one row, for d = 2^k and |R_q/J|² ≤ q^d, J the ideal of R_q generated by the entries of w. -/
theorem row_fraction_pow2 {N : Type*} [Fintype N] (k : ℕ) (hd : d = 2 ^ k) (q : ℕ) (hq : 0 < q) (G : P.R)
    (hG : IsUnit (Ideal.Quotient.mk _ G : Rq P q)) (w : N → P.R)
    (hJ : Nat.card (Rq P q ⧸ Ideal.span
      (Set.range fun k => (Ideal.Quotient.mk _ (w k) : Rq P q))) ^ 2 ≤ q ^ d)
    (lift : Rq P q → P.R) (hl : ∀ a, Ideal.Quotient.mk _ (lift a) = a)
    (c c' : K) (τ β : ℝ) (hτ : 0 < τ) (hβ : 0 < β) (h1 : P.nrm c ≤ τ) (h2 : P.nrm c' ≤ τ)
    (Bad : Finset (N → Rq P q))
    (hB : ∀ a ∈ Bad, ∃ f f', P.nrm f ≤ 2 * β ∧ P.nrm f' ≤ 2 * β ∧
      (q : ℝ)⁻¹ • ((G * ∑ k, lift (a k) * w k : P.R) : K) + (c' * f - c * f') ∈ P.R) :
    (Bad.card : ENNReal) ≤ Nat.card (N → Rq P q) *
      (ENNReal.ofReal ((4 * τ * β + d / (2 * Real.sqrt q)) ^ d) *
        volume (Metric.closedBall (0 : E d) 1)) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have d0 : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have := (card_Rq P q hq).1
  have ex : ∀ {Q : Type _} [CommRing Q] [Finite Q] (π : P.R →+* Q) (J : Ideal Q),
      Nat.card (Q ⧸ J) ^ 2 ≤ q ^ d → ∃ x : P.R, x ≠ 0 ∧ π x ∈ J ∧ P.nrm x ≤ Real.sqrt (d * q) := by
    intro Q _ _ π J h
    have : Finite (Q ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨x, a, b, c⟩ := short P ((Ideal.Quotient.mk J).comp π) q h
    exact ⟨x, a, Ideal.Quotient.eq_zero_iff_mem.mp b, c⟩
  obtain ⟨x, a, b, e⟩ := ex (Q := Rq P q) (Ideal.Quotient.mk _) _ hJ
  rw [← r_val d q d0.le q0]
  exact row_fraction P q hq G hG w lift hl c c' τ β _ hτ hβ (by positivity) h1 h2 x
    (unit_of_ne P k hd x a) e b Bad hB
/-- union over ≤ L² pairs fixed before a, product over rows: the bad fraction is ≤ L² times the product of the per-row fractions. -/
theorem union_prod {ρ A O : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype A] (Ops : Finset O)
    (Bad : O → O → ρ → Finset A) (p : ρ → ENNReal)
    (hp : ∀ o ∈ Ops, ∀ o' ∈ Ops, ∀ r, ((Bad o o' r).card : ENNReal) ≤ Fintype.card A * p r)
    (S : Finset (ρ → A)) (hS : ∀ a ∈ S, ∃ o ∈ Ops, ∃ o' ∈ Ops, ∀ r, a r ∈ Bad o o' r) :
    (S.card : ENNReal) ≤ Fintype.card (ρ → A) * (Ops.card ^ 2 * ∏ r, p r) := by
  classical
  have h1 : S.card ≤ ∑ x ∈ Ops ×ˢ Ops, ∏ r, (Bad x.1 x.2 r).card := by
    simp only [← Fintype.card_piFinset]
    refine (card_le_card fun a ha => ?_).trans card_biUnion_le
    obtain ⟨o, ho, o', ho', h⟩ := hS a ha
    exact mem_biUnion.mpr ⟨(o, o'), mem_product.mpr ⟨ho, ho'⟩, Fintype.mem_piFinset.mpr h⟩
  have h2 : (S.card : ENNReal) ≤ ∑ x ∈ Ops ×ˢ Ops, ∏ r, ((Bad x.1 x.2 r).card : ENNReal) := by
    exact_mod_cast h1
  refine h2.trans ((sum_le_card_nsmul _ _ (∏ r, (Fintype.card A * p r)) fun x hx =>
    prod_le_prod' fun r _ => hp _ (mem_product.mp hx).1 _ (mem_product.mp hx).2 r).trans (le_of_eq ?_))
  simp [prod_mul_distrib]; ring
/-- non-vacuity: G = w = x0 = 1 meets the ring hypotheses and a = 0 is bad (lift 0 = 0). -/
example (q : ℕ) (c c' : K) : IsUnit (Ideal.Quotient.mk _ 1 : Rq P q) ∧ IsUnit ((1 : P.R) : K) ∧
    (Ideal.Quotient.mk _ 1 : Rq P q) ∈ Ideal.span (Set.range fun _ : Unit => (Ideal.Quotient.mk _ 1 : Rq P q)) ∧
    (q : ℝ)⁻¹ • ((1 * ∑ _k : Unit, 0 * 1 : P.R) : K) + (c' * 0 - c * 0) ∈ P.R :=
  ⟨by simp, by simp, Ideal.subset_span ⟨(), rfl⟩, by simp⟩
#print axioms row_count
#print axioms cov_ideal
#print axioms boxes
#print axioms row_fraction
#print axioms short
#print axioms unit_of_ne
#print axioms row_fraction_pow2
#print axioms union_prod
end SlopeRowCount
