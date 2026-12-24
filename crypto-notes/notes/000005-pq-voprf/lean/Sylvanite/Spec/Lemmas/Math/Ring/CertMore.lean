import Sylvanite.Spec.Math.Ring.Cert
/-!
`ofList` in `Neg ℤ d`: Horner form, evaluation, sum of squares. If `ringCheck` passes, t·t' = p, and for p ≠ 0
evaluation at y mod p vanishes exactly on multiples of t.
-/
open PrimeCert
namespace Sylvanite.Neg
variable {d : ℕ}

theorem ofList_eq {a : List ℤ} (h : a.length ≤ d) : ofList d a = horner (x ℤ d) a := by
  rw [horner_eq_sum _ a h, ofList, ofCoeff_apply]; simp

theorem evalAt_ofList {B : Type} [CommRing B] (y : B) (hy : y ^ d = -1) {a : List ℤ}
    (h : a.length ≤ d) : evalAt (Int.castRingHom B) y hy (ofList d a) = horner y a := by
  rw [horner_eq_sum _ a h, ofList, evalAt_ofCoeff]; rfl

theorem nsq_ofList [NeZero d] {a : List ℤ} (h : a.length = d) :
    nsq (ofList d a) = (a.map (· ^ 2)).sum := by
  subst h
  simp [nsq, ofList, ← List.sum_ofFn, List.ofFn_getElem_eq_map a (· ^ 2)]

variable [NeZero d] {p : ℕ} {y : ℤ} {t t' : List ℤ} (h : ringCheck d p y t t' = true)
include h

theorem cert_mul : ofList d t * ofList d t' = p := by
  simp only [ringCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩ := h
  rw [ofList_eq h1.le, ofList_eq h2.le, ← horner_ringMul _ (x_pow ℤ d) (NeZero.ne d) t h2, h3,
    horner, horner_zero]
  simp

/-- The kernel of evaluation at `y` modulo `p` is the ideal of `t`. -/
theorem cert_ker (hp : p ≠ 0) (a : Neg ℤ d) :
    evalAt (Int.castRingHom (ZMod p)) y (cert_root h) a = 0 ↔ ofList d t ∣ a := by
  have hm := cert_mul h
  have hr := cert_root h
  simp only [ringCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩ := h
  constructor
  · intro ha
    obtain ⟨c, hc⟩ := horner_dvd (x ℤ d) fun c hc => Int.dvd_of_emod_eq_zero (h6 c hc)
    rw [horner_ringMul _ (x_pow ℤ d) (NeZero.ne d) _ h2, ← ofList_eq h2.le] at hc
    have hxy : ofList d t ∣ x ℤ d - y := by
      refine ⟨c, ?_⟩
      have e : (p : Neg ℤ d) * (x ℤ d - y) = p * (ofList d t * c) := by
        simp only [horner] at hc
        push_cast at hc
        linear_combination ofList d t * hc - (x ℤ d - y) * hm
      ext i
      have := congrArg (coeff · i) e
      simp only [coeff_natCast_mul] at this
      exact mul_left_cancel₀ (by exact_mod_cast hp) this
    have hn : (p : ℤ) ∣ ∑ i, coeff a i * y ^ (i : ℕ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ha, evalAt_eq]; simp
    have h1 : ofList d t ∣ ((∑ i, coeff a i * y ^ (i : ℕ) : ℤ) : Neg ℤ d) :=
      (Dvd.intro _ hm).trans (by exact_mod_cast map_dvd (Int.castRingHom (Neg ℤ d)) hn)
    have h2 : ofList d t ∣ a - ((∑ i, coeff a i * y ^ (i : ℕ) : ℤ) : Neg ℤ d) := by
      nth_rw 1 [eq_sum a]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [zsmul_eq_mul, ← mul_sub]
      exact (hxy.trans (sub_dvd_pow_sub_pow _ _ _)).mul_left _
    simpa using h2.add h1
  · rintro ⟨c, rfl⟩
    rw [map_mul, evalAt_ofList _ _ h1.le, ← evalMod_cast, h4]; simp

end Sylvanite.Neg
