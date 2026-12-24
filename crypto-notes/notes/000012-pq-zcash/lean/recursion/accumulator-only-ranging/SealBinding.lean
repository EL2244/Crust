import Mathlib
import RelaxedOpeningBinding
import NegacyclicUnits
/-! Lemma 8(a) and (b) in the seal's ring R = Z[X]/(X^64+1), with its challenges, Euclidean norms and the
reduction rd modulo X^2 - 332. -/
namespace SealBinding
open Polynomial NegacyclicUnits RelaxedBinding Matrix

abbrev R := AdjoinRoot (X ^ 64 + 1 : ℤ[X])
noncomputable def x : R := AdjoinRoot.root _

lemma monic : (X ^ 64 + 1 : ℤ[X]).Monic := by monicity!

lemma x_pow : x ^ 64 = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ 64 + 1 : ℤ[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this

lemma dim : (AdjoinRoot.powerBasis' monic).dim = 64 := by
  rw [AdjoinRoot.powerBasis'_dim]; compute_degree!

/-- the basis 1, x, ..., x^63 -/
noncomputable def basis : Module.Basis (Fin 64) ℤ R :=
  (AdjoinRoot.powerBasis' monic).basis.reindex (finCongr dim)

theorem basis_eq (i : Fin 64) : basis i = x ^ (i : ℕ) := by
  simp [basis, x]

/-- the coefficients of a ring element -/
noncomputable def co (a : R) : Fin 64 → ℤ := basis.equivFun a

lemma ev_eq (v : Fin 64 → ℤ) : ev x v = basis.equivFun.symm v := by
  simp [ev, basis_eq, Module.Basis.equivFun_symm_apply]

theorem ev_co (a : R) : ev x (co a) = a := by rw [ev_eq, co, LinearEquiv.symm_apply_apply]
theorem co_ev (v : Fin 64 → ℤ) : co (ev x v) = v := by rw [ev_eq, co, LinearEquiv.apply_symm_apply]

lemma co_mul (c y : R) : co (c * y) = neg (co c) *ᵥ co y := by
  conv_lhs => rw [← ev_co c, ← ev_co y, ← ev_mulVec x x_pow, co_ev]

lemma co_sub (a b : R) : co (a - b) = co a - co b := map_sub _ _ _

/-- the Euclidean norm of all the coefficients -/
noncomputable def norm {ι : Type*} [Fintype ι] (z : ι → R) : ℝ := √(∑ k, ∑ i, (co (z k) i : ℝ) ^ 2)

noncomputable def emb {ι : Type*} (z : ι → R) : EuclideanSpace ℝ (ι × Fin 64) :=
  WithLp.toLp 2 fun p => (co (z p.1) p.2 : ℝ)

lemma norm_eq {ι : Type*} [Fintype ι] (z : ι → R) : norm z = ‖emb z‖ := by
  simp [norm, emb, EuclideanSpace.norm_eq, Fintype.sum_prod_type]

noncomputable def size (ι : Type*) [Fintype ι] : Size (ι → R) where
  nm := norm
  nonneg _ := Real.sqrt_nonneg _
  sub_le a b := by
    have : emb (a - b) = emb a - emb b := by ext p; simp [emb, co_sub]
    rw [norm_eq, norm_eq, norm_eq, this]; exact norm_sub_le _ _

/-- |c z| ≤ |c|_1 |z| -/
theorem op_le {ι : Type*} [Fintype ι] (c : R) : OpLe (size ι) c (∑ i, |co c i| : ℤ) := fun z => by
  have h0 : (0 : ℝ) ≤ (∑ i, |co c i| : ℤ) := by exact_mod_cast Finset.sum_nonneg fun i _ => abs_nonneg _
  show norm _ ≤ _ * norm z
  rw [norm, norm, ← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  have := op_l2 (co c) (co (z k))
  rw [← co_mul] at this
  exact_mod_cast this

/-- a challenge: 30 coefficients ±1, 13 coefficients ±2, the rest 0 -/
def IsChallenge (c : R) : Prop :=
  (∀ i, |co c i| ≤ 2) ∧ (Finset.univ.filter fun i => |co c i| = 1).card = 30 ∧
    (Finset.univ.filter fun i => |co c i| = 2).card = 13

lemma chal_sums {c : R} (h : IsChallenge c) : ∑ i, |co c i| = 56 ∧ ∑ i, co c i ^ 2 = 82 := by
  obtain ⟨h0, h1, h2⟩ := h
  have key : ∀ w : ℤ, ∀ f : Fin 64 → ℤ,
      (∀ i, f i = (if |co c i| = 1 then 1 else 0) + w * if |co c i| = 2 then 1 else 0) →
      ∑ i, f i = 30 + w * 13 := fun w f hf => by
    simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, h1, h2]; norm_num
  have cases : ∀ i, |co c i| = 0 ∨ |co c i| = 1 ∨ |co c i| = 2 := fun i => by
    have := h0 i; have := abs_nonneg (co c i); omega
  constructor
  · exact key 2 _ fun i => by rcases cases i with h | h | h <;> simp [h]
  · exact key 4 _ fun i => by rw [← sq_abs]; rcases cases i with h | h | h <;> simp [h]

/-- the denominators of openings: 1, or a nonzero difference of two challenges -/
def IsDenom (d : R) : Prop := d = 1 ∨ ∃ c c', IsChallenge c ∧ IsChallenge c' ∧ c ≠ c' ∧ d = c - c'

abbrev S := R ⧸ Ideal.span {x ^ 2 - 332}
/-- reduction modulo X^2 - 332 -/
noncomputable def rd : R →+* S := Ideal.Quotient.mk _

lemma rd_ev (a : R) : rd a = ev (rd x) (co a) := by
  conv_lhs => rw [← ev_co a]
  simp [ev]

/-- Lemma 8(a) -/
theorem denom_unit {d : R} (h : IsDenom d) : IsUnit (rd d) := by
  rcases h with rfl | ⟨c, c', hc, hc', hne, rfl⟩
  · simp
  · have h2 : rd x ^ 2 = 332 := by
      have : rd (x ^ 2 - 332) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_sub, map_pow, map_ofNat] at this
      exact sub_eq_zero.mp this
    rw [map_sub, rd_ev c, rd_ev c']
    exact challenge_diff_unit _ h2 (by rw [← map_pow, x_pow]; simp) _ _
      (fun e => hne (basis.equivFun.injective e)) (chal_sums hc).2.le (chal_sums hc').2.le

lemma denom_op {ι : Type*} [Fintype ι] {d : R} (h : IsDenom d) : OpLe (size ι) d (2 * 56) := by
  rcases h with rfl | ⟨c, c', hc, hc', -, rfl⟩
  · intro z; rw [one_smul]; nlinarith [(size ι).nonneg z]
  · have e : ∀ c, IsChallenge c → OpLe (size ι) c 56 := fun c hc => by
      have := op_le (ι := ι) c
      rwa [(chal_sums hc).1] at this
    exact opLe_sub _ (e c hc) (e c' hc')

section
variable {ι κ N N' : Type*} [Fintype ι] [Fintype κ] [AddCommGroup N] [Module R N] [AddCommGroup N']
  [Module R N'] (A : (ι → R) →ₗ[R] N) (Γ : (κ → R) →ₗ[R] N) (A' : (κ → R) →ₗ[R] N') (B B' : ℝ)

/-- an opening (t, z, c) of C'. N and N' are the targets of the two commitments, such as R_q^k. -/
def Opening (C' : N') (t : κ → R) (z : ι → R) (c : R) : Prop :=
  IsDenom c ∧ A' t = c • C' ∧ A z = Γ t ∧ norm t ≤ 2 * B' ∧ norm z ≤ 2 * B

/-- Lemma 8(b), with T = 56: one of the two cross products is a nonzero kernel vector of the stated norm. -/
theorem seal_bind {C' : N'} {t t' : κ → R} {z z' : ι → R} {c c' : R} {v v' : ι → S}
    (o : Opening A Γ A' B B' C' t z c) (o' : Opening A Γ A' B B' C' t' z' c')
    (hv : IsView rd z c v) (hv' : IsView rd z' c' v') (hne : v ≠ v') :
    IsSol A' (size κ) (8 * 56 * B') (c' • t - c • t') ∨ IsSol A (size ι) (8 * 56 * B) (c' • z - c • z') :=
  two_level_bind rd A Γ A' (size ι) (size κ) 56 B B' (by norm_num) C' t t' z z' c c' v v'
    o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 o'.2.1 o'.2.2.1 o'.2.2.2.1 o'.2.2.2.2
    (denom_op o.1) (denom_op o'.1) (denom_op o.1) (denom_op o'.1) (denom_unit o.1) (denom_unit o'.1)
    hv hv' hne
end

/-! The statements are not empty: R/I is not the zero ring, and there are distinct challenges. -/

lemma nontrivial_of {T : Type} [CommRing T] [Nontrivial T] (β : T) (h2 : β ^ 2 = 332)
    (hp : ((332 ^ 32 + 1 : ℕ) : T) = 0) : Nontrivial S := by
  have h64 : β ^ 64 + 1 = 0 := by
    rw [show β ^ 64 = (β ^ 2) ^ 32 by ring, h2]; exact_mod_cast hp
  let φ : R →+* T := AdjoinRoot.lift (Int.castRingHom T) β (by simpa using h64)
  refine (Ideal.Quotient.lift (Ideal.span {x ^ 2 - 332}) φ fun a ha => ?_).domain_nontrivial
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have : φ x = β := AdjoinRoot.lift_root _
  rw [map_mul, map_sub, map_pow, map_ofNat, this, h2, sub_self, mul_zero]

theorem nontrivial_S : Nontrivial S := by
  haveI : Fact p.Prime := ⟨p_prime⟩
  haveI : Nontrivial (AdjoinRoot (X ^ 2 - C 332 : (ZMod p)[X])) :=
    AdjoinRoot.nontrivial _ (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  refine nontrivial_of (AdjoinRoot.root (X ^ 2 - C 332 : (ZMod p)[X])) ?_ ?_
  · have := AdjoinRoot.eval₂_root (X ^ 2 - C 332 : (ZMod p)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at this
    exact (sub_eq_zero.mp this).trans (map_ofNat _ 332)
  · rw [← p_eq, ← map_natCast (algebraMap (ZMod p) _), ZMod.natCast_self, map_zero]

theorem exists_challenges : ∃ c c', IsChallenge c ∧ IsChallenge c' ∧ c ≠ c' := by
  let v : Fin 64 → ℤ := fun i => if i.val < 30 then 1 else if i.val < 43 then 2 else 0
  refine ⟨ev x v, ev x (-v), ?_, ?_, fun h => ?_⟩
  · simp only [IsChallenge, co_ev]; decide
  · simp only [IsChallenge, co_ev]; decide
  · have := congrFun (congrArg co h) 0
    simp [co_ev, v] at this

/-- The hypotheses of subtract hold together in this ring, for any maps A and L: two honest runs on the two unit
columns, with challenges of the seal that differ only in the first place. -/
theorem runs_meet {N V : Type*} [AddCommGroup N] [Module R N] [AddCommGroup V] [Module S V]
    (A : (Fin 2 → R) →ₗ[R] N) (L : (Fin 2 → S) →ₗ[S] V) :
    let Range := {z : Fin 2 → R | norm z ≤ 13}
    let s : Fin 2 → Fin 2 → R := fun j => Pi.single j 1
    (∀ z ∈ Range, ∀ z' ∈ Range, (size _).nm (z - z') ≤ 26) ∧ (∀ d ∈ {d | IsDenom d}, IsUnit (rd d)) ∧
    ∃ r r' : Run rd A L Range 0 0 (fun j => A (s j)) (fun j => L fun k => rd (s j k)),
      (∀ j, IsChallenge (r.c j) ∧ IsChallenge (r'.c j)) ∧ r.c 0 ≠ r'.c 0 ∧ r.c 0 - r'.c 0 ∈ {d | IsDenom d} ∧
      ∀ j, j ≠ 0 → r.c j = r'.c j := by
  intro Range s
  obtain ⟨c, c', hc, hc', ne⟩ := exists_challenges
  have short : ∀ a : Fin 2 → R, (∀ j, IsChallenge (a j)) → ∑ j, a j • s j ∈ Range := fun a ha => by
    have e : ∑ j, a j • s j = a := by funext k; fin_cases k <;> simp [s]
    have n : ∀ k, ∑ i, (co (a k) i : ℝ) ^ 2 = 82 := fun k => by exact_mod_cast (chal_sums (ha k)).2
    rw [e]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by simp only [n]; norm_num⟩
  have h : ∀ j, IsChallenge (![c, c] j) := fun j => by fin_cases j <;> exact hc
  have h' : ∀ j, IsChallenge (![c', c] j) := fun j => by fin_cases j; exacts [hc', hc]
  refine ⟨fun z hz z' hz' => ((size _).sub_le z z').trans ?_, fun d => denom_unit,
    honestRun rd A L Range s _ (short _ h), honestRun rd A L Range s _ (short _ h'), fun j => ⟨h j, h' j⟩, ne,
    Or.inr ⟨c, c', hc, hc', ne, rfl⟩, fun j hj => ?_⟩
  · exact (add_le_add hz hz').trans (by norm_num)
  · fin_cases j; exacts [absurd rfl hj, rfl]

end SealBinding
#print axioms SealBinding.denom_unit
#print axioms SealBinding.op_le
#print axioms SealBinding.seal_bind
#print axioms SealBinding.nontrivial_S
#print axioms SealBinding.exists_challenges
#print axioms SealBinding.runs_meet
