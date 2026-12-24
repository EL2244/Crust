import NistP.Protocol.Ecdsa
import NistP.Formulas.PublicInput.XOnly

/-!
# Half-size scalars for ECDSA

An ECDSA signature fixes the point `R = u₁ G + u₂ Q` only up to sign (and `x(R)` only up to `n`).
Half-size scalars (Antipa et al., SAC 2005; `NistP.Protocol.HalfSize`) can be used all the same, in two
ways.

* Guess the sign. Acceptance is sound for any guess; a refusal is final only after the ordinary check.
  A signer can make the first guess right (SEC 1, version 2.0, B.3.1).
* Compare x-coordinates: `x(v u₁ G + v u₂ Q) = x(v R)`, where `v R` is computed from `x(R)` alone on a scaled
  curve. This takes two chains of doublings, and neither a sign nor a square root. Struik, Brown,
  Vanstone, Gallant, Antipa and Lambert described this test in 2006, with a ladder for `x(v R)`. Karati, Das and
  Roychowdhury (ePrint 2012/582) compute `v R` from `x(R)`, with `y` as a symbol or by a ladder, for batches.

The multiples are written with scalars modulo `n`; code uses short representatives of `v` and `v u₂`.
-/
namespace NistP.Curve
open PublicInput
variable {C : Curve}

/-- The point that verification computes. -/
noncomputable def ecdsaPoint (Q : C.Point) (e r s : C.S) : C.Point :=
  (e * s⁻¹) • C.G + (r * s⁻¹) • Q

theorem ecdsaValid_iff_point {Q : C.Point} {e r s : C.S} :
    C.EcdsaValid Q e r s ↔ r ≠ 0 ∧ s ≠ 0 ∧ C.XModN (ecdsaPoint Q e r s) r := Iff.rfl

theorem smul_ecdsaPoint (Q : C.Point) (e r s v : C.S) :
    v • ecdsaPoint Q e r s = (v * (e * s⁻¹)) • C.G + (v * (r * s⁻¹)) • Q := by
  rw [ecdsaPoint, smul_add, smul_smul, smul_smul]

/-- STATUS: An inverse that is computed in any way and checked by one product is as good as the
inverse. -/
theorem ecdsaPoint_of_checked_inverse (Q : C.Point) (e r : C.S) {s w : C.S} (h : s * w = 1) :
    s ≠ 0 ∧ ecdsaPoint Q e r s = (e * w) • C.G + (r * w) • Q := by
  refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
  rw [ecdsaPoint, ← eq_inv_of_mul_eq_one_right h]

/-- STATUS: A signature with `r`, `s` in `[1, n-1]` is valid exactly if the x-coordinate of `u₁ G + u₂ Q` is
one of the two candidates `r` and `r + n`. -/
theorem ecdsaValid_iff_candidates {Q : C.Point} {e s : C.S} {r : ℕ} (hr0 : 0 < r) (hr : r < C.n)
    (hs : s ≠ 0) : C.EcdsaValid Q e r s ↔
      ∃ x y : C.F, (x.val = r ∨ x.val = r + C.n) ∧ IsAff (ecdsaPoint Q e r s) x y := by
  rw [ecdsaValid_iff_point]
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨x, y, h'⟩ := exists_isAff h.ne_zero
    exact ⟨x, y, (mod_n_eq_iff (ZMod.val_lt x) hr).1 ((xModN_iff_of_isAff h' hr).1 h), h'⟩
  · rintro ⟨x, y, hx, h⟩
    exact ⟨(natCast_S_ne_zero_iff hr).2 hr0, hs,
      (xModN_iff_of_isAff h hr).2 ((mod_n_eq_iff (ZMod.val_lt x) hr).2 hx)⟩

/-! ## Guessing the sign -/

/-- The half-size equation for a guess `R`, in the form whose expected result is a finite point. -/
def HalfCheck (Q R : C.Point) (e r s v : C.S) : Prop :=
  (v * (e * s⁻¹)) • C.G + (v * (r * s⁻¹)) • Q - (v - 1) • R = R

theorem halfCheck_iff {Q R : C.Point} {e r s v : C.S} (hv : v ≠ 0) :
    HalfCheck Q R e r s v ↔ ecdsaPoint Q e r s = R := by
  rw [HalfCheck, ← smul_ecdsaPoint, sub_smul, one_smul]
  constructor
  · intro h
    exact (smul_right_inj hv).1 (by linear_combination (norm := module) h)
  · rintro rfl; module

/-- STATUS: For non-zero `v`, `r` and `s`: if the half-size equation holds for any point `R` with `x(R) mod n = r`, the
signature is valid. -/
theorem HalfCheck.valid {Q R : C.Point} {e r s v : C.S} (hv : v ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hR : C.XModN R r) (h : HalfCheck Q R e r s v) : C.EcdsaValid Q e r s :=
  ⟨hr, hs, by rw [← (halfCheck_iff hv).1 h] at hR; exact hR⟩

/-- STATUS: Of the signatures `(r, s)` by the nonce `k` and `(r, -s)` by `-k`, one has a point with even
`y`; and the half-size equation holds for the guess `R = k G`. -/
theorem EcdsaSigns.halfCheck {d k e r s : C.S} (h : C.EcdsaSigns d k e r s) :
    (∃ k' s' x y, (k' = k ∧ s' = s ∨ k' = -k ∧ s' = -s) ∧ C.EcdsaSigns d k' e r s' ∧
      IsAff (k' • C.G) x y ∧ y.val % 2 = 0) ∧
    ∀ v, HalfCheck (d • C.G) (k • C.G) e r s v := by
  constructor
  · obtain ⟨x, y, hk⟩ := exists_isAff h.1.ne_zero
    by_cases hy : y.val % 2 = 0
    · exact ⟨k, s, x, y, .inl ⟨rfl, rfl⟩, h, hk, hy⟩
    · have := val_neg_parity (y_ne_zero hk)
      exact ⟨-k, -s, x, -y, .inr ⟨rfl, rfl⟩, h.neg, by rw [neg_smul]; exact hk.neg, by omega⟩
  · intro v
    obtain ⟨hx, hs, -, hs0⟩ := h
    have hk : k ≠ 0 := fun h0 => hx.ne_zero ((smul_eq_zero_iff _ _).2 (.inl h0))
    have : e + r * d = k * s := by rw [hs]; field_simp
    have h2 : v * (e * s⁻¹) + v * (r * s⁻¹) * d - (v - 1) * k = k := by
      field_simp; linear_combination v * this
    rw [HalfCheck, smul_smul, smul_smul, ← add_smul, ← sub_smul, h2]

/-- STATUS: If the nonce point has even `y` and an x-coordinate below `n`, the verifier's first guess, the
point with x-coordinate `r` and even `y`, passes the half-size equation. -/
theorem EcdsaSigns.halfCheck_even {d k e s : C.S} {r : ℕ} (hr : r < C.n)
    (h : C.EcdsaSigns d k e r s) {x y y' : C.F} (hk : IsAff (k • C.G) x y) (hy : y.val % 2 = 0)
    (hx : x.val < C.n) {R : C.Point} (hR : IsAff R (r : C.F) y') (hy' : y'.val % 2 = 0) (v : C.S) :
    HalfCheck (d • C.G) R e r s v := by
  have h1 := (xModN_iff_of_isAff hk hr).1 h.1
  rw [Nat.mod_eq_of_lt hx] at h1
  rw [← h1, ZMod.natCast_zmod_val] at hR
  rw [← eq_of_x_of_parity hk hR (hy.trans hy'.symm)]
  exact h.halfCheck.2 v

/-! ## Comparing x-coordinates -/

/-- STATUS: Let `X` be any point, `v` not a multiple of `n`, `x` any field element, `f = x^3 - 3x + b`
and `T = (f x, f^2)` on the curve scaled by `f` (which is the twist if `x` belongs to no point).
Then `x` is the x-coordinate of `X` exactly if `v X` and `v T` are finite with `f · x(v X) = x(v T)`.
In particular no `x` of the twist can pass: the equation itself makes `f` a square. -/
theorem abscissa_iff_scaled {X : C.Point} {v : ℤ} (hv : ¬ (C.n : ℤ) ∣ v) {x f : C.F}
    (hf : f = PublicInput.rhs (-3 : C.F) C.b x) {T : PtF (-3 : C.F) C.b f}
    (hT : IsAff T (f * x) (f ^ 2)) :
    (∃ y, IsAff X x y) ↔
      ∃ x₁ y₁ y₂, IsAff (v • X) x₁ y₁ ∧ IsAff (v • T) (f * x₁) y₂ := by
  have h0 : f ≠ 0 := hf ▸ rhs_ne_zero C x
  constructor
  · rintro ⟨y, h⟩
    have hy : y ^ 2 = f := hf ▸ h.sq_eq_rhs
    have hne : v • X ≠ 0 := fun e => hv ((C.zsmul_eq_zero_iff h.ne_zero v).1 e)
    obtain ⟨x₁, y₁, h₁⟩ := exists_isAff hne
    refine ⟨x₁, y₁, f * y * y₁, h₁, ?_⟩
    rw [← toF_eq_lift hy h0 h hT, ← map_zsmul]
    exact toF_isAff hy h0 h₁
  · rintro ⟨x₁, y₁, y₂, h₁, h₂⟩
    have hy₁ := y_ne_zero h₁
    have hw : (y₂ / (f * y₁)) ^ 2 = f := by
      field_simp
      linear_combination h₂.eqn - f ^ 3 * h₁.eqn
    obtain ⟨R, hR⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := y₂ / (f * y₁)) (hw.trans hf)
    have h₃ := (xonly_mul hw h0 hR hT v).2 _ _ h₂
    rw [mul_div_cancel_left₀ _ h0] at h₃
    have hv' : (v : C.S) ≠ 0 := fun e => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    rcases (h₁.x_eq_iff h₃).1 rfl with e | e
    · rw [← intCast_smul, ← intCast_smul, smul_right_inj hv'] at e
      exact ⟨_, e ▸ hR⟩
    · rw [← smul_neg, ← intCast_smul, ← intCast_smul, smul_right_inj hv'] at e
      exact ⟨_, e ▸ hR.neg⟩

/-- The test for one candidate `x`, on Jacobian coordinates `(X₁, _, Z₁)` of `S = v u₁ G + v u₂ Q` and
`(X₂, _, Z₂)` of `v T`. -/
def TwoChains (f X₁ Z₁ X₂ Z₂ : C.F) : Prop := f * X₁ * Z₂ ^ 2 = X₂ * Z₁ ^ 2

/-- STATUS: ECDSA by two chains, without a square root, for one candidate. If both chains end with
`Z ≠ 0` on the right points, the product test `f X₁ Z₂^2 = X₂ Z₁^2` holds exactly if the candidate `x`
is the x-coordinate of `u₁ G + u₂ Q`. -/
theorem twoChains_iff {Q : C.Point} {e r s : C.S} {v : ℤ} (hv : ¬ (C.n : ℤ) ∣ v) {x f : C.F}
    (hf : f = PublicInput.rhs (-3 : C.F) C.b x) {T : PtF (-3 : C.F) C.b f}
    (hT : IsAff T (f * x) (f ^ 2)) {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.F} (hZ₁ : Z₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (h₁ : IsAff ((v * (e * s⁻¹)) • C.G + (v * (r * s⁻¹)) • Q) (X₁ / Z₁ ^ 2) Y₁)
    (h₂ : IsAff (v • T) (X₂ / Z₂ ^ 2) Y₂) :
    TwoChains f X₁ Z₁ X₂ Z₂ ↔ ∃ y, IsAff (ecdsaPoint Q e r s) x y := by
  rw [← smul_ecdsaPoint, intCast_smul] at h₁
  have e₁ : TwoChains f X₁ Z₁ X₂ Z₂ ↔ X₂ / Z₂ ^ 2 = f * (X₁ / Z₁ ^ 2) := by
    rw [TwoChains]; field_simp
    constructor <;> intro h <;> linear_combination -h
  rw [abscissa_iff_scaled hv hf hT, e₁]
  constructor
  · intro h; exact ⟨_, _, _, h₁, h ▸ h₂⟩
  · rintro ⟨x₁, y₁, y₂, a, b⟩
    rw [(h₂.unique b).1, (h₁.unique a).1]

/-- STATUS: For `r ≥ p - n`, `r` is the only candidate, and the product test decides the signature. -/
theorem twoChains_iff_valid {Q : C.Point} {e s : C.S} {r : ℕ} (hr0 : 0 < r) (hr : r < C.n)
    (hrp : C.p ≤ r + C.n) (hs : s ≠ 0) {v : ℤ} (hv : ¬ (C.n : ℤ) ∣ v) {f : C.F}
    (hf : f = PublicInput.rhs (-3 : C.F) C.b r) {T : PtF (-3 : C.F) C.b f}
    (hT : IsAff T (f * r) (f ^ 2)) {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.F} (hZ₁ : Z₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (h₁ : IsAff ((v * (e * s⁻¹)) • C.G + (v * (r * s⁻¹)) • Q) (X₁ / Z₁ ^ 2) Y₁)
    (h₂ : IsAff (v • T) (X₂ / Z₂ ^ 2) Y₂) :
    TwoChains f X₁ Z₁ X₂ Z₂ ↔ C.EcdsaValid Q e r s := by
  rw [twoChains_iff hv hf hT hZ₁ hZ₂ h₁ h₂, ecdsaValid_iff_candidates hr0 hr hs]
  constructor
  · rintro ⟨y, h⟩
    exact ⟨_, y, .inl (ZMod.val_cast_of_lt (hr.trans C.n_lt_p)), h⟩
  · rintro ⟨x, y, hx | hx, h⟩
    · have : (r : C.F) = x := by rw [← hx, ZMod.natCast_zmod_val]
      exact ⟨y, this ▸ h⟩
    · have := ZMod.val_lt x
      omega

/-- STATUS: If `v T` is the point at infinity, the candidate is not the x-coordinate of any point. (A chain
of incomplete formulas that ends with `Z = 0` does not show this: it stays inconclusive.) -/
theorem not_abscissa_of_smul_eq_zero {v : ℤ} (hv : ¬ (C.n : ℤ) ∣ v) {x f : C.F}
    (hf : f = PublicInput.rhs (-3 : C.F) C.b x) {T : PtF (-3 : C.F) C.b f}
    (hT : IsAff T (f * x) (f ^ 2)) (h : v • T = 0) (X : C.Point) : ¬ ∃ y, IsAff X x y := by
  rw [abscissa_iff_scaled hv hf hT]
  rintro ⟨_, _, _, -, h₂⟩
  exact h₂.ne_zero h

end NistP.Curve
