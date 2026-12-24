import Mathlib
import ProofSystem
/-! Lemma B8(b) and (c): under a sparse matrix, an unproved key has one slope for almost every hash output. -/
open Finset Module MeasureTheory

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ OpeningCounts
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type*} [Field F]
  {pp : Params P F} {ρ ρ' : Type*} {S : Rows pp ρ}

/-- the same opening on some of the rows -/
def Opening.restrict (o : Opening S) (e : ρ' → ρ) (row : ρ' → Row pp) (h : ∀ r, row r = S.row (e r)) :
    Opening ⟨S.A, S.t1, row⟩ where
  c := o.c
  z := o.z
  f r := o.f (r.map id e)
  I r := o.I (r.map id e)
  eq := by
    rintro (r | r)
    · exact o.eq (.inl r)
    · simpa [Rows.all, h] using o.eq (.inr (e r))
  unit := o.unit
  hc := o.hc
  hz := o.hz
  hf r := by simpa [h] using o.hf (e r)

/-- the key alone -/
def keyRows (A : Fin pp.M → pp.Vec) (t1 : Fin pp.M → P.R) : Rows pp Empty := ⟨A, t1, Empty.elim⟩
def Opening.key (o : Opening S) : Opening (keyRows S.A S.t1) := o.restrict Empty.elim _ fun r => r.elim

theorem phi_X (φ : P.R →+* F) (j : ℕ) : φ (XR P ^ j) ≠ 0 := by
  rw [map_pow]
  refine pow_ne_zero _ fun h => ?_
  have := congrArg φ (X_pow_d P)
  rw [map_pow, h, zero_pow (NeZero.ne d)] at this
  simp at this

theorem nrm_X (j : ℕ) (x : K) : P.nrm (((XR P ^ j : P.R) : K) * x) = P.nrm x := nrm_X_pow P j x

/-- an opening of the key, multiplied by the unit X^j; the units ±X^i are the powers of X -/
noncomputable def Opening.mulX {A : Fin pp.M → pp.Vec} {t1} (o : Opening (keyRows A t1)) (j : ℕ) :
    Opening (keyRows A t1) where
  c := XR P ^ j * o.c
  z := XR P ^ j • o.z
  f r := (XR P ^ j : P.R) * o.f r
  I r := XR P ^ j * o.I r
  eq r := by
    rw [Row.lin_smul, MulMemClass.coe_mul, MulMemClass.coe_mul, mul_assoc, o.eq]; ring
  unit := by rw [map_mul]; exact mul_ne_zero (phi_X _ j) o.unit
  hc := by rw [MulMemClass.coe_mul, nrm_X]; exact o.hc
  hz := by
    simpa only [Params.star, Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, nrm_X] using o.hz
  hf r := r.elim

/-- n_c, the number of c in R with |c| ≤ τ' -/
noncomputable def nc (P : Neg d K) (t : ℝ) : ℕ := {c : P.R | P.nrm c ≤ t}.ncard

theorem ball_finite (t : ℝ) : {c : P.R | P.nrm c ≤ t}.Finite := by
  refine Set.Finite.of_finite_image (f := (bZ P).equivFun) ?_ (bZ P).equivFun.injective.injOn
  refine (Set.Finite.pi' fun _ => Set.finite_Icc (-⌈t⌉) ⌈t⌉).subset ?_
  rintro _ ⟨c, hc, rfl⟩ i
  have h : |P.b.repr c i| ≤ ⌈t⌉ := (Real.abs_le_sqrt
    (single_le_sum (f := fun i => P.b.repr c i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))).trans
    (le_trans hc (Int.le_ceil t))
  rw [← bZ_cast] at h
  exact abs_le.1 (by exact_mod_cast h)

theorem X_pow_inj {a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d) (e : XR P ^ a = XR P ^ b) : a = b := by
  obtain ⟨ω, v, hω, hv⟩ := places P
  have e1 : P.X ^ a = P.X ^ b := congrArg Subtype.val e
  have e2 := congrArg (v 0) e1
  rw [map_pow, map_pow, hv] at e2
  exact hω.pow_inj ha hb (by simpa using e2)

theorem cancel (k : ℕ) (hd : d = 2 ^ k) {c x y : P.R} (hc : c ≠ 0) (e : c * x = c * y) : x = y :=
  Subtype.ext ((unit_of_ne P k hd c hc).mul_left_cancel (congrArg Subtype.val e))

/-- the 2d units act freely on the nonzero c -/
theorem reps (k : ℕ) (hd : d = 2 ^ k) (t : ℝ) : ∃ T : Finset P.R, #T * (2 * d) ≤ nc P t ∧
    ∀ c : P.R, c ≠ 0 → P.nrm c ≤ t → ∃ j, XR P ^ j * c ∈ T := by
  classical
  have d0 := NeZero.pos d
  have one : XR P ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, X_pow_d]; simp
  have inv : ∀ j, XR P ^ ((2 * d - 1) * j) * XR P ^ j = 1 := fun j => by
    rw [← pow_add, ← Nat.succ_mul, show (2 * d - 1).succ = 2 * d by omega, pow_mul, one, one_pow]
  let s : Setoid P.R := ⟨fun a b => ∃ j, a = XR P ^ j * b, fun a => ⟨0, by simp⟩,
    fun ⟨j, h⟩ => ⟨(2 * d - 1) * j, by rw [h, ← mul_assoc, inv j, one_mul]⟩,
    fun ⟨i, h⟩ ⟨j, h'⟩ => ⟨i + j, by rw [h, h', pow_add, mul_assoc]⟩⟩
  let C := (ball_finite (P := P) t).toFinset
  let rp : P.R → P.R := fun c => (Quotient.mk s c).out
  have hrp : ∀ c, ∃ j, rp c = XR P ^ j * c := fun c => Quotient.mk_out (s := s) c
  refine ⟨(C.filter (· ≠ 0)).image rp, ?_, fun c c0 hc => (hrp c).imp fun j e =>
    mem_image.2 ⟨c, by simp [C, c0, hc], e⟩⟩
  rw [nc, Set.ncard_eq_toFinset_card _ (ball_finite t), ← card_range (2 * d), ← card_product]
  refine card_le_card_of_injOn (fun p => XR P ^ p.2 * p.1) ?_ ?_
  · rintro ⟨_, i⟩ hp
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_product.1 hp).1
    obtain ⟨j, e⟩ := hrp c
    simp only [e, Set.Finite.coe_toFinset, Set.mem_setOf_eq, MulMemClass.coe_mul, nrm_X]
    simpa [C] using (mem_filter.1 hc).1
  · rintro ⟨_, i⟩ hp ⟨_, i'⟩ hp' e
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_product.1 hp).1
    obtain ⟨c', hc', rfl⟩ := mem_image.1 (mem_product.1 hp').1
    simp only at e
    have : rp c = rp c' := by
      have a : s.r (rp c) (rp c') := ⟨(2 * d - 1) * i + i', by rw [pow_add, mul_assoc, ← e, ← mul_assoc, inv, one_mul]⟩
      have := Quotient.sound (s := s) a
      simp only [rp, Quotient.out_eq] at this ⊢
      rw [this]
    rw [← this, mul_comm, mul_comm _ (rp c)] at e
    have n0 : rp c ≠ 0 := fun z => by
      obtain ⟨j, e⟩ := hrp c
      exact (mem_filter.1 hc).2 (by rw [← one_mul c, ← inv j, mul_assoc, ← e, z, mul_zero])
    exact Prod.ext this
      (X_pow_inj (mem_range.1 (mem_product.1 hp).2) (mem_range.1 (mem_product.1 hp').2) (cancel k hd n0 e))

/-- A is sparse: every nonzero point (z, f) of Λ has norm above √2 B' -/
def Sparse (A : Fin pp.M → pp.Vec) : Prop :=
  ∀ (z : Fin pp.n → P.R) (f : Fin pp.M → K), (∀ j, Row.lin ⟨pp.key, A j, 0⟩ z + f j ∈ P.R) →
    pp.star z f ≤ √2 * pp.B' → z = 0 ∧ f = 0

/-- n₁ = n_c (d₀ + 1)/2d, with d₀ = (n + M) d -/
noncomputable def Params.n1 (pp : Params P F) : ℝ := nc P pp.τ' * ((pp.n + pp.M) * d + 1) / (2 * d)

/-- Lemma B8(b). If A is sparse, every string t₁ has at most n₁ openings, up to the units. -/
theorem few_openings (hv : pp.Valid) {A : Fin pp.M → pp.Vec} (hA : Sparse A) (t1 : Fin pp.M → P.R) :
    ∃ T : Finset (Opening (keyRows A t1)), (#T : ℝ) ≤ pp.n1 ∧ ∀ o : Opening (keyRows A t1), ∃ j, o.mulX j ∈ T := by
  classical
  obtain ⟨k, hd⟩ := hv.pow2
  obtain ⟨Tc, h1, h2⟩ := reps (P := P) _ hd pp.τ'
  have key : ∀ O : Finset (Opening (keyRows A t1)), (∀ o ∈ O, o.c ∈ Tc) → #O ≤ ((pp.n + pp.M) * d + 1) * #Tc := by
    intro O hO
    refine card_le_mul_card_image_of_maps_to (f := Opening.c) hO _ fun c _ => ?_
    have := rankin {o ∈ O | o.c = c} (fun o => emb pp o.z fun j => o.f (.inl j)) pp.B'
      (fun o _ => by rw [norm_emb]; exact o.hz) fun o ho o' ho' hne => by
        have ec : o.c = o'.c := (mem_filter.1 ho).2.trans (mem_filter.1 ho').2.symm
        have e : ∀ j, Row.lin ⟨pp.key, A j, 0⟩ (o.z - o'.z) + (o.f (.inl j) - o'.f (.inl j))
            = (o.I (.inl j) - o'.I (.inl j) : P.R) := fun j => by
          have a := o.eq (.inl j); have b := o'.eq (.inl j)
          rw [ec, b] at a
          rw [Row.lin_sub]; push_cast
          change _ = Row.lin ⟨pp.key, A j, 0⟩ o.z + _ - _ at a
          change Row.lin ⟨pp.key, A j, 0⟩ o'.z + _ - _ = _ at a
          linear_combination -a
        rw [emb_sub, norm_emb]
        by_contra hc
        obtain ⟨z0, f0⟩ := hA _ _ (fun j => by rw [Pi.sub_apply, e]; exact Subtype.prop _) (not_lt.1 hc)
        have ef : o.f = o'.f := funext fun r => r.rec (fun j => sub_eq_zero.1 (congrFun f0 j)) (·.elim)
        have eI : o.I = o'.I := funext fun r => r.rec (fun j => by
          have := e j
          rw [z0, ef, sub_self] at this
          exact sub_eq_zero.1 (Subtype.ext (by simpa [Row.lin] using this.symm))) (·.elim)
        have ez := sub_eq_zero.1 z0
        cases o; cases o'; simp_all
    simpa using this
  have fin : {o : Opening (keyRows A t1) | o.c ∈ Tc}.Finite := by
    by_contra hc
    obtain ⟨O, a, b⟩ := Set.Infinite.exists_subset_card_eq hc (((pp.n + pp.M) * d + 1) * #Tc + 1)
    have := key O fun o ho => a ho
    omega
  refine ⟨fin.toFinset, ?_, fun o => ?_⟩
  · have d0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
    have := (Nat.mul_le_mul_right (2 * d) (key fin.toFinset (by simp))).trans
      ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ h1))
    rw [Params.n1, le_div_iff₀ (by positivity), mul_comm (nc P pp.τ' : ℝ)]
    exact_mod_cast this
  · simpa [Opening.mulX] using h2 o.c (fun z => o.unit (by rw [z, map_zero])) o.hc

/-- the block t₂ on top of the key: types ty, vectors a, posted values u -/
def block (A : Fin pp.M → pp.Vec) (t1 : Fin pp.M → P.R) (ty : ρ → RowType) (a : ρ → pp.Vec) (u : ρ → P.R) :
    Rows pp ρ := ⟨A, t1, fun r => ⟨ty r, a r, u r⟩⟩

/-- straight: for every t₂, all openings of (t₁, t₂) have one slope -/
def Straight (A : Fin pp.M → pp.Vec) (t1 : Fin pp.M → P.R) (ty : ρ → RowType) (a : ρ → pp.Vec) : Prop :=
  ∀ (u : ρ → P.R) (o o' : Opening (block A t1 ty a u)), o.OneSlope o'

/-- the volume of the unit ball -/
noncomputable def vol (d : ℕ) : ℝ := (volume (Metric.closedBall (0 : E d) 1)).toReal

noncomputable def Params.δ2 (pp : Params P F) [Fintype ρ] (ty : ρ → RowType) : ℝ :=
  pp.n1 ^ 2 * ∏ r, vol d * (4 * pp.τ' * (ty r).β + d / (2 * √pp.q)) ^ d

omit [NeZero d] in
theorem nrm_z_le (hv : pp.Valid) {z f} {t : ℝ} (h : pp.star z f ≤ t) (k) : P.nrm (z k) ≤ t * pp.sz := by
  have s0 := hv.sz_pos
  rw [← div_le_iff₀ s0]
  refine le_trans (Real.le_sqrt_of_sq_le ?_) h
  rw [div_pow]
  exact le_add_of_le_of_nonneg (single_le_sum (f := fun k => P.nrm (z k) ^ 2 / pp.sz ^ 2)
    (fun _ _ => by positivity) (mem_univ k)) (by positivity)

theorem G_unit (hv : pp.Valid) (t : RowType) : IsUnit (Ideal.Quotient.mk _ (pp.G t) : Rq P pp.q) := by
  unfold Params.G; split_ifs
  · exact hv.quot.unit P _ hv.q_ne
  · simp

theorem Params.Valid.finite (hv : pp.Valid) : Finite (Rq P pp.q) := (card_Rq P _ hv.prime.pos).1

/-- Lemma B8(c). If A is sparse, the vectors of t₂ for which the key is not straight have density at most δ₂. -/
theorem not_straight (hv : pp.Valid) {A : Fin pp.M → pp.Vec} (hA : Sparse A) (t1 : Fin pp.M → P.R) [Fintype ρ]
    (ty : ρ → RowType) (hty : ∀ r, (ty r).list = false ∧ 0 < (ty r).β) :
    dens {a | ¬ Straight A t1 ty a} ≤ pp.δ2 ty := by
  classical
  have := hv.finite
  have := Fintype.ofFinite pp.Vec
  have := Fact.mk hv.prime
  obtain ⟨k, hd⟩ := hv.pow2
  obtain ⟨T, h1, h2⟩ := few_openings hv hA t1
  obtain ⟨_, -, idx⟩ := ideals P pp.q hv.mod8 k hd
  let Bad : Opening (keyRows A t1) → Opening (keyRows A t1) → ρ → Finset pp.Vec := fun o o' r =>
    {a | ¬ o.OneSlope o' ∧ ∃ f f', P.nrm f ≤ 2 * (ty r).β ∧ P.nrm f' ≤ 2 * (ty r).β ∧
      Row.lin ⟨ty r, a, 0⟩ (o'.c • o.z - o.c • o'.z) + (o'.c * f - o.c * f') ∈ P.R}
  have τ0 : 0 < pp.τ' := one_pos.trans_le hv.τ'_ge
  have key := union_prod T Bad (fun r => ENNReal.ofReal ((4 * pp.τ' * (ty r).β + d / (2 * √pp.q)) ^ d) *
      volume (Metric.closedBall (0 : E d) 1)) (fun o _ o' _ r => by
    by_cases hs : o.OneSlope o'
    · simp [Bad, hs]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [← Nat.card_eq_fintype_card]
    refine row_fraction_pow2 P _ hd _ hv.prime.pos _ (G_unit hv (ty r)) (o'.c • o.z - o.c • o'.z)
      (idx _ fun hJ => ?_).1 pp.lift hv.lift _ _ _ _ τ0 (hty r).2 o.hc o'.hc _ fun a ha => (mem_filter.1 ha).2.2
    refine w_ne_mod P pp.q _ _ hv.Bz_lt _ _ _ _ o.hc o'.hc (nrm_z_le hv o.hz i) (nrm_z_le hv o'.hz i) hi ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← hJ]
    exact Ideal.subset_span ⟨i, rfl⟩) {a | ¬ Straight A t1 ty a} (fun a ha => by
    obtain ⟨u, o, o', hs⟩ : ∃ u, ∃ o o' : Opening (block A t1 ty a u), ¬ o.OneSlope o' := by
      simpa [Straight] using ha
    obtain ⟨j, hj⟩ := h2 o.key
    obtain ⟨j', hj'⟩ := h2 o'.key
    refine ⟨_, hj, _, hj', fun r => mem_filter.2 ⟨mem_univ _, fun h => hs (funext fun i => ?_),
      (XR P ^ j : P.R) * o.f (.inr r), (XR P ^ j' : P.R) * o'.f (.inr r), ?_, ?_, ?_⟩⟩
    · refine cancel _ hd (c := XR P ^ j * XR P ^ j') (fun z => ?_) ?_
      · exact mul_ne_zero (phi_X pp.φ j) (phi_X pp.φ j') (by rw [← map_mul, z, map_zero])
      · have : XR P ^ j' * o'.c * (XR P ^ j * o.z i) = XR P ^ j * o.c * (XR P ^ j' * o'.z i) := congrFun h i
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination this
    · simpa [nrm_X, Row.Bd, block, (hty r).1, -SubmonoidClass.coe_pow] using o.hf r
    · simpa [nrm_X, Row.Bd, block, (hty r).1, -SubmonoidClass.coe_pow] using o'.hf r
    · have e := o.eq (.inr r); have e' := o'.eq (.inr r)
      change _ = Row.lin ⟨ty r, a r, 0⟩ o.z + _ - _ at e
      change _ = Row.lin ⟨ty r, a r, 0⟩ o'.z + _ - _ at e'
      convert (XR P ^ j * XR P ^ j' * (o'.c * o.I (.inr r) - o.c * o'.I (.inr r))).2 using 1
      simp only [Opening.mulX, Opening.key, Opening.restrict, Row.lin_sub, Row.lin_smul]
      push_cast
      linear_combination ((XR P : K) ^ j * (XR P : K) ^ j') * ((o.c : K) * e' - (o'.c : K) * e))
  have vt : volume (Metric.closedBall (0 : E d) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
    (ENNReal.prod_ne_top fun r _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top vt))) key
  have c0 : (0 : ℝ) < Fintype.card (ρ → pp.Vec) := by exact_mod_cast Fintype.card_pos
  rw [dens, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Nat.card_eq_fintype_card, div_le_iff₀' c0]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_prod] at this
  refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul (by gcongr) (le_of_eq ?_) (by positivity)
    (by positivity)) c0.le)
  refine prod_congr rfl fun r _ => ?_
  rw [ENNReal.toReal_ofReal (by have := (hty r).2; positivity), mul_comm, vol]

#print axioms few_openings
#print axioms not_straight
end FieldChallenge
