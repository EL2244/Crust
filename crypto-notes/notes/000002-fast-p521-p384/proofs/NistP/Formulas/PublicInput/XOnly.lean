import NistP.Formulas.Frame
import NistP.Formulas.PublicInput.Root
import NistP.Spec.Curve

/-!
# The `x` of a multiple from `x` alone, without a square root

For any `x` let `f = x^3 + a x + b`. The point `(f x, f^2)` lies on
`E_f : v^2 = u^3 + a f^2 u + b f^3`. If `f = y^2`, then `(X, Y) ↦ (f X, f y Y)` is an isomorphism from the
curve to `E_f` that takes `(x, y)` to this point; otherwise `E_f` is the quadratic twist. So any scalar
multiplication that works for arbitrary `a` runs on `E_f` without `y`, and its result `(X : Y : Z)` gives
`x(k P) = X / (f Z^2)`. Whether `x` belongs to a point is the quadratic character of `f Z^2`, the number
that is inverted anyway.

The set-up is Dettman's (CFRG mailing list, 1 January 2015); libsecp256k1 uses it for `a = 0`.
Hamburg, "Faster Montgomery and double-add ladders for short Weierstrass curves" (ePrint 2020/437),
starts ladders from `y^2` in the same way and tests that the unknown denominator is a square. There the
test may be left to the final division "if power analysis is not a concern, or if the twist has no small
subgroups", and the same condition holds here. For an `x` that is not on the curve the multiplication
runs on the twist, whose order need not be prime (that of P-384's twist is, that of P-521's is divisible
by 5 and 7). Nothing but the refusal may depend on that run: `d = f Z^2 = 0` and a non-square `d` are
refused alike. The theorems below say nothing else about it.
-/
namespace NistP.PublicInput

section AnyField
variable {F : Type*} [Field F] {a b : F}

/-- The right side of the curve's equation. -/
def rhs (a b x : F) : F := x ^ 3 + a * x + b

/-- The points of `E_f : v^2 = u^3 + a f^2 u + b f^3`. -/
abbrev PtF (a b f : F) := Pt (a * f ^ 2) (b * f ^ 3)

theorem _root_.NistP.IsAff.sq_eq_rhs {P : Pt a b} {x y : F} (h : IsAff P x y) :
    y ^ 2 = rhs a b x := h.eqn

/-- STATUS: For every `x` with `f = x^3 + a x + b ≠ 0`, the pair `(f x, f^2)` is a point of
`v^2 = u^3 + a f^2 u + b f^3`. -/
theorem exists_lift (h2 : (2 : F) ≠ 0) {x f : F} (hf : f = rhs a b x) (h0 : f ≠ 0) :
    ∃ Q : PtF a b f, IsAff Q (f * x) (f ^ 2) :=
  exists_point (by rw [hf, rhs]; ring) (mul_ne_zero h2 (pow_ne_zero 2 h0))

/-- `x` belongs to a point exactly if `f` is a square. -/
theorem exists_point_iff_isSquare (h2 : (2 : F) ≠ 0) {x : F} (h0 : rhs a b x ≠ 0) :
    (∃ (P : Pt a b) (y : F), IsAff P x y) ↔ IsSquare (rhs a b x) := by
  constructor
  · rintro ⟨P, y, h⟩
    exact ⟨y, by rw [← h.sq_eq_rhs, sq]⟩
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; exact h0 (by simpa using hy)
    obtain ⟨P, h⟩ := exists_point (a := a) (b := b) (x := x) (y := y) (by rw [sq, ← hy, rhs])
      (mul_ne_zero h2 hy0)
    exact ⟨P, y, h⟩

variable [DecidableEq F]

/-- For `f = w^2 ≠ 0` the isomorphism `(X, Y) ↦ (f X, f w Y)` of the curve with `E_f`. -/
def toF {f w : F} (hw : w ^ 2 = f) (h0 : f ≠ 0) : Pt a b ≃+ PtF a b f :=
  scaleEquiv (c := w) (by rintro rfl; exact h0 (by simpa using hw.symm)) (by rw [← hw]; ring)
    (by rw [← hw]; ring)

theorem toF_isAff {f w : F} (hw : w ^ 2 = f) (h0 : f ≠ 0) {P : Pt a b} {x y : F}
    (h : IsAff P x y) : IsAff (toF hw h0 P) (f * x) (f * w * y) := by
  have := scaleEquiv_isAff (c := w) (by rintro rfl; exact h0 (by simpa using hw.symm))
    (a' := a * f ^ 2) (b' := b * f ^ 3) (by rw [← hw]; ring) (by rw [← hw]; ring) h
  rwa [show w ^ 2 * x = f * x by rw [hw], show w ^ 3 * y = f * w * y by rw [← hw]; ring] at this

theorem isAff_of_toF {f w : F} (hw : w ^ 2 = f) (h0 : f ≠ 0) {P : Pt a b} {u v : F}
    (h : IsAff (toF hw h0 P) u v) : IsAff P (u / f) (v / (f * w)) := by
  have := isAff_of_scaleEquiv _ _ _ h
  convert this using 2
  · rw [hw]
  · rw [← hw]; ring

/-- The isomorphism takes `(x, w)` to `(f x, f^2)`. -/
theorem toF_eq_lift {f x w : F} (hw : w ^ 2 = f) (h0 : f ≠ 0) {P : Pt a b} (hP : IsAff P x w)
    {Q : PtF a b f} (hQ : IsAff Q (f * x) (f ^ 2)) : toF hw h0 P = Q := by
  refine (toF_isAff hw h0 hP).point_eq ?_
  convert hQ using 1
  rw [← hw]; ring

/-- STATUS: Let `P = (x, y)`, `f = y^2 ≠ 0` and `Q = (f x, f^2)` on `E_f`. Then `k Q = O` exactly if
`k P = O`, and if `k Q = (u, v)` then `k P = (u / f, v / (f y))`. -/
theorem xonly_mul {f x y : F} (hy : y ^ 2 = f) (h0 : f ≠ 0) {P : Pt a b} (hP : IsAff P x y)
    {Q : PtF a b f} (hQ : IsAff Q (f * x) (f ^ 2)) (k : ℤ) :
    (k • Q = 0 ↔ k • P = 0) ∧
      ∀ u v, IsAff (k • Q) u v → IsAff (k • P) (u / f) (v / (f * y)) := by
  rw [← toF_eq_lift hy h0 hP hQ, ← map_zsmul]
  exact ⟨map_eq_zero_iff _ (toF hy h0).injective, fun u v h => isAff_of_toF hy h0 h⟩

/-- STATUS: For `q ≡ 3 (mod 4)` and a non-square `f`, the curve `E_f` is isomorphic to the quadratic
twist `y^2 = x^3 + a x - b`. -/
theorem twist_of_not_isSquare [Fintype F] (hq : Fintype.card F % 4 = 3) {f : F}
    (h : ¬ IsSquare f) : Nonempty (Pt a (-b) ≃+ PtF a b f) := by
  have hf : f ≠ 0 := by rintro rfl; exact h IsSquare.zero
  obtain ⟨s, hs⟩ := (isSquare_neg_iff hq hf).2 h
  have e : f = -(s * s) := by linear_combination -hs
  have hs0 : s ≠ 0 := by rintro rfl; exact hf (by simpa using e)
  exact ⟨scaleEquiv hs0 (by rw [e]; ring) (by rw [e]; ring)⟩

end AnyField

/-! ## On the two curves -/

variable (C : Curve)

theorem two_ne_zero : (2 : C.F) ≠ 0 := two_ne_zero_of_card (card_mod_four C.p_mod_four)

theorem small_lt_n {m : ℕ} (hm : m ≤ 2 ^ 255) : m < C.n :=
  lt_of_le_of_lt (hm.trans (Nat.pow_le_pow_right (by norm_num)
    (by have := C.bits_large; omega))) C.n_lower

/-- No small multiple of a finite point is the point at infinity. -/
theorem zsmul_ne_zero_of_small {P : C.Point} (h : P ≠ 0) {k : ℤ} (h0 : k ≠ 0)
    (hk : k.natAbs ≤ 2 ^ 255) : k • P ≠ 0 := by
  rw [ne_eq, C.zsmul_eq_zero_iff h, Int.natCast_dvd]
  intro hd
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 h0) hd) (not_le.2 (small_lt_n C hk))

/-- STATUS: `x^3 - 3 x + b` has no root in the base field, since the group's order is odd. -/
theorem rhs_ne_zero (x : C.F) : rhs (-3 : C.F) C.b x ≠ 0 := by
  intro h
  obtain ⟨P, hP⟩ := IsAff.of_eqn (a := (-3 : C.F)) (b := C.b) C.disc_ne (two_ne_zero C)
    (x := x) (y := 0) (by rw [rhs] at h; linear_combination -h)
  have := zsmul_ne_zero_of_small C hP.ne_zero (k := 2) (by norm_num) (by norm_num)
  exact this (by rw [two_zsmul]; exact hP.add_self_eq_zero rfl)

/-- STATUS: ECDH from `x` alone. Let `f = x^3 - 3 x + b`, `Q = (f x, f^2)` on `E_f`, and `d = f Z^2`.
(1) Whatever `Z` is, if `d` is a non-zero square then `x` belongs to a point of the curve.
(2) If `x` belongs to the point `P`, then `E_f` is isomorphic to the curve by a map that takes `P` to `Q`;
and if `Z ≠ 0` and `k Q` has the first coordinate `X / Z^2`, then `d` is a non-zero square and `k P` has
the first coordinate `X / d`. For an `x` off the curve the run is on the twist, and (1) says only that `d`
is zero or no square, so that it is refused. -/
theorem xonly_ecdh {x f : C.F} (hf : f = rhs (-3 : C.F) C.b x) {Q : PtF (-3 : C.F) C.b f}
    (hQ : IsAff Q (f * x) (f ^ 2)) (X Z : C.F) (k : ℤ) :
    (f * Z ^ 2 ≠ 0 → IsSquare (f * Z ^ 2) → ∃ (P : C.Point) (y : C.F), IsAff P x y) ∧
      ∀ (P : C.Point) (y : C.F), IsAff P x y →
        (∃ e : C.Point ≃+ PtF (-3 : C.F) C.b f, e P = Q) ∧
        (Z ≠ 0 → (∃ v, IsAff (k • Q) (X / Z ^ 2) v) →
          f * Z ^ 2 ≠ 0 ∧ IsSquare (f * Z ^ 2) ∧ ∃ y', IsAff (k • P) (X / (f * Z ^ 2)) y') := by
  have h0 : f ≠ 0 := hf ▸ rhs_ne_zero C x
  constructor
  · intro hd hs
    have hZ : Z ≠ 0 := by rintro rfl; simp at hd
    exact (exists_point_iff_isSquare (two_ne_zero C) (rhs_ne_zero C x)).2
      (hf ▸ (isSquare_mul_sq_iff hZ).1 hs)
  · intro P y hP
    have hy : y ^ 2 = f := hf ▸ hP.sq_eq_rhs
    refine ⟨⟨toF hy h0, toF_eq_lift hy h0 hP hQ⟩, fun hZ ⟨v, hv⟩ => ?_⟩
    refine ⟨mul_ne_zero h0 (pow_ne_zero 2 hZ), (isSquare_mul_sq_iff hZ).2 ⟨y, by rw [← hy, sq]⟩,
      v / (f * y), ?_⟩
    convert (xonly_mul hy h0 hP hQ k).2 _ _ hv using 1
    rw [div_div, mul_comm]

/-- The lifted point exists for every `x`. -/
theorem exists_lift_curve (x : C.F) :
    ∃ Q : PtF (-3 : C.F) C.b (rhs (-3 : C.F) C.b x),
      IsAff Q (rhs (-3 : C.F) C.b x * x) (rhs (-3 : C.F) C.b x ^ 2) :=
  exists_lift (two_ne_zero C) rfl (rhs_ne_zero C x)

/-- STATUS: Decompression. For `y = f^((p+1)/4)`, `f = x^3 - 3 x + b`: `y^2 = f` exactly if `x` belongs to a
point, and then for each parity exactly one point has this `x` and a `y` of that parity, namely
`(x, y)` or `(x, -y)`. -/
theorem decompress (x : C.F) :
    let f := rhs (-3 : C.F) C.b x
    let y := f ^ ((C.p + 1) / 4)
    (y ^ 2 = f ↔ ∃ (P : C.Point) (w : C.F), IsAff P x w) ∧
      (y ^ 2 = f → ∀ s : ℕ, s < 2 →
        let w := if y.val % 2 = s then y else -y
        w.val % 2 = s ∧ (∃ P : C.Point, IsAff P x w) ∧
          ∀ (P : C.Point) (w' : C.F), IsAff P x w' → w'.val % 2 = s → w' = w) := by
  intro f y
  have hq := card_mod_four C.p_mod_four
  refine ⟨?_, fun hy s hs => ?_⟩
  · rw [exists_point_iff_isSquare (two_ne_zero C) (rhs_ne_zero C x), ← rootPow_sq_eq_iff hq,
      rootPow_zmod]
  · intro w
    have hy0 : y ≠ 0 := by
      intro h; exact rhs_ne_zero C x (by rw [h] at hy; simpa using hy.symm)
    have hw2 : w ^ 2 = f := by
      simp only [w]; split_ifs
      · exact hy
      · rw [neg_sq]; exact hy
    have hpar : w.val % 2 = s := by
      simp only [w]; split_ifs with h
      · exact h
      · rw [val_neg_mod_two C.p_mod_four hy0]; omega
    refine ⟨hpar, IsAff.of_eqn C.disc_ne (two_ne_zero C) hw2, fun P w' hP hs' => ?_⟩
    exact eq_of_sq_eq_of_parity C.p_mod_four (hP.sq_eq_rhs.trans hw2.symm) (hs'.trans hpar.symm)

end NistP.PublicInput
