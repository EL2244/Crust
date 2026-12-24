import NistP.Formulas.LowerBound.CurveDouble
import NistP.Formulas.LowerBound.Places
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The places of an elliptic curve

The points over the algebraic closure, with the orders of vanishing, are `Places` for doubling.
-/
namespace NistP.LowerBound

open Polynomial WeierstrassCurve.Affine Function

universe u

section Closed
variable {K : Type*} [Field K] {a b : K} {ν : Pt a b → RatFn a b → ℤ}

/-- Finitely many zeros and poles, and as many zeros as poles. -/
def Balanced (ν : Pt a b → RatFn a b → ℤ) (z : RatFn a b) : Prop :=
  (support fun Q => ν Q z).Finite ∧ ∑ᶠ Q, ν Q z = 0

variable (hν : ∀ Q, IsPlaceAt Q (ν Q))
include hν

theorem Balanced.mul {z w : RatFn a b} (z0 : z ≠ 0) (w0 : w ≠ 0) (hz : Balanced ν z) (hw : Balanced ν w) :
    Balanced ν (z * w) := by
  simp only [Balanced, fun Q => (hν Q).ord.mul z0 w0]
  exact ⟨(hz.1.union hw.1).subset (support_add _ _), by rw [finsum_add_distrib hz.1 hw.1, hz.2, hw.2, add_zero]⟩

theorem Balanced.div {z w : RatFn a b} (z0 : z ≠ 0) (w0 : w ≠ 0) (hz : Balanced ν z) (hw : Balanced ν w) :
    Balanced ν (z / w) := by
  simp only [Balanced, fun Q => (hν Q).ord.div z0 w0]
  exact ⟨(hz.1.union hw.1).subset (support_sub _ _), by rw [finsum_sub_distrib hz.1 hw.1, hz.2, hw.2, sub_zero]⟩

theorem balanced_const {c : K} (hc : c ≠ 0) : Balanced ν (algebraMap K _ c) := by
  simp [Balanced, fun Q => (hν Q).ord.const hc]

variable (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) [IsAlgClosed K]
include h2 hD

theorem balanced_x_sub (c : K) : Balanced ν (ratX a b - algebraMap K _ c) := by
  classical
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 3 + a * c + b) two_pos
  obtain ⟨P, hP⟩ := exists_pt h2 hD hy
  have sub : (support fun Q => ν Q (ratX a b - algebraMap K _ c)) ⊆ ({0, P, -P} : Finset (Pt a b)) := by
    intro Q hQ
    by_cases h0 : Q = 0
    · simp [h0]
    obtain ⟨x₁, y₁, h₁⟩ := exists_isAff h0
    have : x₁ = c := by
      by_contra r
      exact hQ ((hν Q).ord.val_ne ((hν Q).ord.val_sub ((hν Q).valX h₁) (IsOrd.val_const c)) (sub_ne_zero.2 r)).2
    rcases (h₁.x_eq_iff hP).1 this with r | r <;> simp [r]
  refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
  have e₀ : ν 0 (ratX a b - algebraMap K _ c) = -2 := by
    simpa using ord_aeval_inf (hν 0).ord ((hν 0).inf rfl) (X_sub_C_ne_zero c)
  rw [finsum_eq_sum_of_support_subset _ sub]
  by_cases y0 : y = 0
  · have : -P = P := hP.neg.point_eq (by rw [y0, neg_zero, ← y0]; exact hP)
    rw [this, Finset.pair_eq_singleton, Finset.sum_pair hP.ne_zero.symm, e₀, ((hν P).aff _ _ hP).1 y0]; rfl
  · have ne : P ≠ -P := fun r => mul_ne_zero h2 y0 (by
      have h' := hP.neg
      rw [← r] at h'
      linear_combination (hP.unique h').2)
    rw [Finset.sum_insert (by simp [hP.ne_zero.symm, hP.neg.ne_zero.symm]), Finset.sum_pair ne, e₀,
      ((hν P).aff _ _ hP).2.1 y0, ((hν (-P)).aff _ _ hP.neg).2.1 (neg_ne_zero.2 y0)]
    rfl

theorem balanced_aeval {p : K[X]} (hp : p ≠ 0) : Balanced ν (aeval (ratX a b) p) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hd : p.degree = 0
  · rw [eq_C_of_degree_eq_zero hd] at hp ⊢
    rw [aeval_C]
    exact balanced_const hν (by simpa using hp)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hd
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hr
  have q0 := right_ne_zero_of_mul hp
  rw [natDegree_mul (X_sub_C_ne_zero r) q0, natDegree_X_sub_C] at hn
  rw [map_mul, map_sub, aeval_X, aeval_C]
  exact (balanced_x_sub hν h2 hD r).mul hν (x_sub_ne r) (aevalX_ne q0) (ih _ (by omega) q0 rfl)

theorem balanced_fn {f : Fn a b} (hf : f ≠ 0) : Balanced ν (toRat a b f) := by
  classical
  obtain ⟨φ, hx, hy⟩ := exists_conj (a := a) (b := b)
  have f0 := (map_ne_zero_iff _ (toRat_injective (a := a) (b := b))).2 hf
  have N := balanced_aeval hν h2 hD (norm_ne_zero hf)
  have e : aeval (ratX a b) (Algebra.norm K[X] f) = toRat a b f * φ (toRat a b f) := by
    obtain ⟨p, q, rfl⟩ := exists_parts_fn f
    have fix : ∀ r : K[X], φ (aeval (ratX a b) r) = aeval (ratX a b) r := fun r => by
      rw [← aeval_algHom_apply, hx]
    rw [norm_rep, toRat_rep, map_add, map_mul φ, fix, fix, hy, map_sub, map_mul, map_pow, map_pow, ← ratY_sq']
    ring
  have s : ∀ Q, ν Q (aeval (ratX a b) (Algebra.norm K[X] f)) = ν Q (toRat a b f) + ν (-Q) (toRat a b f) := fun Q => by
    rw [e, (hν Q).ord.mul f0 ((map_ne_zero_iff φ (RingHom.injective φ.toRingHom)).2 f0),
      ← ((hν Q).neg hx hy).unique h2 (hν (-Q)) f0]
  have nn : ∀ Q : Pt a b, Q ≠ 0 → 0 ≤ ν Q (toRat a b f) := fun Q hQ => by
    obtain ⟨x, y, h⟩ := exists_isAff hQ
    exact ((hν Q).ord.val_nonneg ((hν Q).val h f)).resolve_left f0
  have fin : (support fun Q => ν Q (toRat a b f)).Finite := by
    refine (N.1.insert 0).subset fun Q hQ => ?_
    by_cases h0 : Q = 0
    · exact .inl h0
    have h₁ := nn Q h0
    have h₂ := nn (-Q) (neg_ne_zero.2 h0)
    have h₃ : ν Q (toRat a b f) ≠ 0 := hQ
    exact .inr (by rw [mem_support, s]; omega)
  have fin' : (support fun Q => ν (-Q) (toRat a b f)).Finite :=
    fin.preimage (f := fun Q : Pt a b => -Q) neg_injective.injOn
  have t := N.2
  simp only [s] at t
  have t' : ∑ᶠ Q, ν (-Q) (toRat a b f) = ∑ᶠ Q, ν Q (toRat a b f) :=
    finsum_comp (g := fun Q => ν Q (toRat a b f)) (fun Q : Pt a b => -Q) (Equiv.neg (Pt a b)).bijective
  rw [finsum_add_distrib fin fin', t'] at t
  exact ⟨fin, by omega⟩

theorem balanced {z : RatFn a b} (hz : z ≠ 0) : Balanced ν z := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Fn a b) z
  have g0 := nonZeroDivisors.ne_zero hg
  have f0 : f ≠ 0 := by rintro rfl; simp at hz
  exact (balanced_fn hν h2 hD f0).div hν ((map_ne_zero_iff _ toRat_injective).2 f0)
    ((map_ne_zero_iff _ toRat_injective).2 g0) (balanced_fn hν h2 hD g0)

omit hν hD [IsAlgClosed K] in
theorem IsPlaceAt.exists_val {Q : Pt a b} {x₀ y₀ : K} (hQ : IsAff Q x₀ y₀) {μ : RatFn a b → ℤ} (h : IsPlaceAt Q μ)
    {z : RatFn a b} (hz : z ≠ 0) (h0 : μ z = 0) : ∃ c : K, HasVal μ z c := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Fn a b) z
  have g0 := nonZeroDivisors.ne_zero hg
  have f0 : f ≠ 0 := by rintro rfl; simp at hz
  have inj := toRat_injective (a := a) (b := b)
  obtain ⟨n, f', k, hf', hk, e⟩ := exists_dec hQ h2 f f0
  obtain ⟨m, g', k', hg', hk', e'⟩ := exists_dec hQ h2 g g0
  have g1 := (map_ne_zero_iff _ inj).2 g0
  rw [h.ord.div ((map_ne_zero_iff _ inj).2 f0) g1, h.ord_dec hQ hf' hk e, h.ord_dec hQ hg' hk' e'] at h0
  obtain rfl : n = m := by omega
  have v : valueAt hQ (g' * k) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hg' hk
  have q : toRat a b f / toRat a b g = toRat a b (f' * k') / toRat a b (g' * k) := by
    rw [div_eq_div_iff g1 (h.ord.val_ne (h.val hQ _) v).1, ← map_mul, ← map_mul]
    congr 1
    linear_combination g' * e - f' * e'
  exact ⟨_, q ▸ h.ord.val_div (h.val hQ _) (h.val hQ _) v⟩

/-- A function without zeros and poles is a constant. -/
theorem eq_const {z : RatFn a b} (hz : z ≠ 0) (h0 : ∀ Q, ν Q z = 0) : ∃ c : K, z = algebraMap K _ c := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((0 : K) ^ 3 + a * 0 + b) two_pos
  obtain ⟨P, hP⟩ := exists_pt h2 hD hy
  obtain ⟨c, hc⟩ := (hν P).exists_val h2 hP hz (h0 P)
  refine ⟨c, sub_eq_zero.1 (by_contra fun w0 => ?_)⟩
  have pos := hc.resolve_left w0
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h0] at pos
    omega
  have c1 : algebraMap K (RatFn a b) c ≠ 0 := (_root_.map_ne_zero _).2 c0
  obtain ⟨fin, sum⟩ := balanced hν h2 hD w0
  refine (finsum_pos (fun Q => ?_) ⟨P, pos⟩ fin).ne' sum
  have := (hν Q).ord.add hz (neg_ne_zero.2 c1) (by rwa [← sub_eq_add_neg])
  rwa [h0, (hν Q).ord.neg c1, (hν Q).ord.const c0, min_self, ← sub_eq_add_neg] at this

end Closed

theorem IsPlaceAt.ord_x_sub {K : Type*} [Field K] {a b : K} {Q : Pt a b} {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν)
    (c : K) : ν (ratX a b - algebraMap K _ c) = -2 ∨ ν (ratX a b - algebraMap K _ c) = 0 ∨
      ν (ratX a b - algebraMap K _ c) = 1 ∨ ν (ratX a b - algebraMap K _ c) = 2 := by
  by_cases h0 : Q = 0
  · exact .inl (by simpa using ord_aeval_inf h.ord (h.inf h0) (X_sub_C_ne_zero c))
  obtain ⟨x, y, hQ⟩ := exists_isAff h0
  by_cases r : x = c
  · subst r
    by_cases y0 : y = 0
    · exact .inr (.inr (.inr ((h.aff _ _ hQ).1 y0)))
    · exact .inr (.inr (.inl ((h.aff _ _ hQ).2.1 y0)))
  · exact .inr (.inl (h.ord.val_ne (h.ord.val_sub (h.valX hQ) (IsOrd.val_const c)) (sub_ne_zero.2 r)).2)

/-- The points of the curve over the algebraic closure are places for doubling. A function that is not algebraic over
the constants has a zero or a pole; and if `a b ≠ 0`, then `x` has a simple zero at a point whose double is no zero or pole
of `x`. The orders of `x - c` are no multiples of three but zero. -/
theorem exists_places {k : Type u} [Field k] {a b : k} (h2 : (2 : k) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    [DecidableEq (RatFn a b)] {σ : RatFn a b →ₐ[k] RatFn a b} (hσ : IsDoubling σ) :
    ∃ E : Places.{u} σ, (∀ f, Transcendental k f → ∃ Q, E.ord Q f ≠ 0) ∧
      (a ≠ 0 → b ≠ 0 → ∃ Q, E.ord Q (ratX a b) = 1 ∧ E.ord (E.dbl Q) (ratX a b) = 0) ∧
      (∀ Q (c : k), (3 : ℤ) ∣ E.ord Q (ratX a b - algebraMap k _ c) → E.ord Q (ratX a b - algebraMap k _ c) = 0) ∧
      ∃ neg : E.P ≃ E.P, ∀ ω : RatFn a b →ₐ[k] RatFn a b, ω (ratX a b) = ratX a b → ω (ratY a b) = -ratY a b →
        ∀ Q f, f ≠ 0 → E.ord Q (ω f) = E.ord (neg Q) f := by
  classical
  let Ω := AlgebraicClosure k
  let ι : k →+* Ω := algebraMap k Ω
  have h2' : (2 : Ω) ≠ 0 := by simpa only [map_ofNat] using (_root_.map_ne_zero ι).2 h2
  have hD' : 4 * ι a ^ 3 + 27 * ι b ^ 2 ≠ 0 := by
    simpa only [map_add, map_mul, map_pow, map_ofNat] using (_root_.map_ne_zero ι).2 hD
  obtain ⟨j, jp, jy⟩ := exists_lift (a := a) (b := b) ((algebraMap Ω (RatFn (ι a) (ι b))).comp ι)
    (ratX (ι a) (ι b)) (ratY (ι a) (ι b)) (by simpa only [RingHom.comp_apply, algebraMap_ratFn] using ratY_sq)
    fun p hp => by
      rw [← eval₂_map]
      exact aevalX_ne (Polynomial.map_ne_zero hp)
  have jc : ∀ c, j (cst a b c) = cst (ι a) (ι b) (ι c) := fun c => by
    rw [cst, jp, eval₂_C, RingHom.comp_apply, algebraMap_ratFn]
  have jx : j (ratX a b) = ratX (ι a) (ι b) := by simpa [ratX, fnX] using jp X
  have jl : j (lam a b) = lam (ι a) (ι b) := by
    simp only [lam, map_div₀, map_add, map_mul, map_pow, map_ofNat, jx, jy, jc]
  have j0 : ∀ {f}, f ≠ 0 → j f ≠ 0 := fun hf => (_root_.map_ne_zero j).2 hf
  obtain ⟨τ, hτ⟩ := exists_isDoubling (a := ι a) (b := ι b) h2'
  obtain ⟨sx, sy⟩ := hσ.formulas h2
  obtain ⟨tx, ty⟩ := hτ.formulas h2'
  have comm : ∀ f, j (σ f) = τ (j f) := fun f => by
    refine RingHom.congr_fun (ringHom_ext' (φ := j.comp σ.toRingHom) (ψ := τ.toRingHom.comp j) (fun c => ?_) ?_ ?_) f
    · change j (σ (cst a b c)) = τ (j (cst a b c))
      rw [jc, ← algebraMap_ratFn, ← algebraMap_ratFn, σ.commutes, τ.commutes, algebraMap_ratFn, algebraMap_ratFn, jc]
    · change j (σ (ratX a b)) = τ (j (ratX a b))
      rw [jx, sx, tx]
      simp only [map_sub, map_mul, map_pow, map_ofNat, jx, jl]
    · change j (σ (ratY a b)) = τ (j (ratY a b))
      rw [jy, sy, ty]
      simp only [map_sub, map_mul, map_pow, map_ofNat, jx, jy, jl]
  choose ν hν using exists_place (a := ι a) (b := ι b) h2'
  refine ⟨{
    P := Pt (ι a) (ι b)
    ord := fun Q f => ν Q (j f)
    ord_mul := fun Q f g hf hg => by rw [map_mul, (hν Q).ord.mul (j0 hf) (j0 hg)]
    ord_add := fun Q f g hf hg hs => by
      rw [map_add]; exact (hν Q).ord.add (j0 hf) (j0 hg) (by rw [← map_add]; exact j0 hs)
    ord_const := fun Q c hc => by
      rw [algebraMap_ratFn, jc, ← algebraMap_ratFn, (hν Q).ord.const ((_root_.map_ne_zero ι).2 hc)]
    finite := fun hf => (balanced hν h2' hD' (j0 hf)).1
    sum_ord := fun hf => (balanced hν h2' hD' (j0 hf)).2
    dbl := fun Q => Q + Q
    card_fiber := ncard_fibre h2' hD'
    ord_map := fun Q f hf => by
      rw [comm]; exact ((hν Q).double h2' tx ty).unique h2' (hν (Q + Q)) (j0 hf) }, fun f hf => ?_, fun ha hb => ?_,
    fun Q c => ?_, Equiv.neg _, fun ω ωx ωy Q f hf => ?_⟩
  · by_contra hn
    push Not at hn
    have f0 : f ≠ 0 := by rintro rfl; exact hf isAlgebraic_zero
    obtain ⟨c, hc⟩ := eq_const hν h2' hD' (j0 f0) hn
    obtain ⟨p, p0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) c
    refine hf ⟨p, p0, j.injective ?_⟩
    have e : j.comp (algebraMap k (RatFn a b)) = (algebraMap Ω (RatFn (ι a) (ι b))).comp ι :=
      RingHom.ext fun s => by simp only [RingHom.comp_apply, algebraMap_ratFn, jc]
    rw [aeval_def, hom_eval₂, e, hc, ← hom_eval₂, ← aeval_def, hp, map_zero, map_zero]
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((0 : Ω) ^ 3 + ι a * 0 + ι b) two_pos
    obtain ⟨P, hP⟩ := exists_pt h2' hD' hy
    have y0 : y ≠ 0 := by
      rintro rfl
      exact (_root_.map_ne_zero ι).2 hb (by linear_combination -hy)
    have hy2 := mul_ne_zero h2' y0
    obtain ⟨l, hl⟩ : ∃ l : Ω, l * (2 * y) = 3 * 0 ^ 2 + ι a := ⟨_, div_mul_cancel₀ _ hy2⟩
    have l0 : l ^ 2 - 2 * 0 ≠ 0 := by
      rw [mul_zero, sub_zero]
      refine pow_ne_zero 2 ?_
      rintro rfl
      exact (_root_.map_ne_zero ι).2 ha (by linear_combination -hl)
    refine ⟨P, ?_, ?_⟩
    · simpa only [jx, map_zero, sub_zero] using ((hν P).aff _ _ hP).2.1 y0
    · simpa only [jx] using ((hν (P + P)).ord.val_ne ((hν (P + P)).valX (hP.double hy2 hl)) l0).2
  · have e : j (ratX a b - algebraMap k _ c) = ratX (ι a) (ι b) - algebraMap Ω _ (ι c) := by
      rw [map_sub, jx, algebraMap_ratFn, jc, algebraMap_ratFn]
    have := (hν Q).ord_x_sub (ι c)
    simp only [e]
    omega
  · obtain ⟨φ, φx, φy⟩ := exists_conj (a := ι a) (b := ι b)
    have comm' : j (ω f) = φ (j f) := by
      refine RingHom.congr_fun (ringHom_ext' (φ := j.comp ω.toRingHom) (ψ := φ.toRingHom.comp j) (fun c => ?_) ?_ ?_) f
      · change j (ω (cst a b c)) = φ (j (cst a b c))
        rw [jc, ← algebraMap_ratFn, ← algebraMap_ratFn, ω.commutes, φ.commutes, algebraMap_ratFn, algebraMap_ratFn, jc]
      · change j (ω (ratX a b)) = φ (j (ratX a b))
        rw [ωx, jx, φx]
      · change j (ω (ratY a b)) = φ (j (ratY a b))
        rw [ωy, map_neg, jy, φy]
    change ν Q (j (ω f)) = ν (-Q) (j f)
    rw [comm']
    exact ((hν Q).neg φx φy).unique h2' (hν (-Q)) (j0 hf)

end NistP.LowerBound
