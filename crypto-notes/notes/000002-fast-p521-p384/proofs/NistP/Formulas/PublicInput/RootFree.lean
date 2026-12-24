import NistP.Formulas.PublicInput.XOnly

/-!
# Checking `S - c A = R` without a square root

The key `A` and the point `R` are given by `x` and the parity of `y`. Let `f = x_A^3 + a x_A + b` and
compute `c (f x_A, f^2)` on `E_f` (`XOnly.lean`). The condition that `x_R` is the `x` of `S - c A` is
linear in the unknown `w = y_A` once `w^2 = f` is used. So `w` is found by a division, and the check is
`w^2 = f` and two parities. The check decides provided that the number `d` that is inverted is not zero and
`S` and `c (f x_A, f^2)` are finite. Otherwise it decides nothing and the ordinary check must run: `d = 0` happens
for true equations too (`S = -c A`, `R = 2 S`; see the last example).

This pays only if `c` is short: the usual way of halving the length of the scalars (Antipa, Brown, Gallant,
Lambert, Struik, Vanstone, SAC 2005; Pornin, ePrint 2020/454) multiplies `R` by a scalar too, so
that `R` needs its root or a chain of doublings of its own (last section).

Hamburg, "Fast and compact elliptic-curve cryptography" (ePrint 2012/309), appendix A, checks
`t P = ± c Q ± R` from the x-coordinates on a Montgomery curve, recovers the y-coordinates from that of `t P`, and notes
that this pays for a short hash. qDSA (Renes and Smith, ePrint 2017/518) verifies up to signs in the same way.
Here `c A` is computed on the scaled curve by any method, and one division gives both ordinates. Unknown
ordinates are kept as symbols in Karati, Das and Roychowdhury (ePrint 2012/582).
-/
namespace NistP.PublicInput

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- The argument on points, for any way to compute the candidates `w` for `y_A` and `yR` for `y_R`. -/
theorem rootFree_core (h2 : (2 : F) ≠ 0) {xA f xR x y x' y' w yR : F} (hf : f = rhs a b xA)
    (h0 : f ≠ 0) {Q : PtF a b f} (hQ : IsAff Q (f * xA) (f ^ 2)) {c : ℤ} (hc : IsAff (c • Q) x' y')
    {S : Pt a b} (hS : IsAff S x y) (hx : x' ≠ f * x)
    (alg : ∀ w' u v l : F, w' ^ 2 = f → x' = f * u → y' = f * w' * v → l * (x - u) = y + v →
      (w = w' ↔ xR = l ^ 2 - x - u) ∧ (w = w' → yR = l * (x - xR) - y)) :
    (w ^ 2 = f → ∃ A : Pt a b, IsAff A xA w ∧ IsAff (S - c • A) xR yR) ∧
      ∀ (A : Pt a b) (w' y₃ : F), IsAff A xA w' → IsAff (S - c • A) xR y₃ → w = w' ∧ yR = y₃ := by
  have key (A : Pt a b) (w' : F) (hA : IsAff A xA w') : ∃ l u : F,
      IsAff (S - c • A) (l ^ 2 - x - u) (l * (x - (l ^ 2 - x - u)) - y) ∧
      (w = w' ↔ xR = l ^ 2 - x - u) ∧ (w = w' → yR = l * (x - xR) - y) := by
    have hw : w' ^ 2 = f := hf ▸ hA.sq_eq_rhs
    have hw0 : w' ≠ 0 := by rintro rfl; exact h0 (by simpa using hw.symm)
    have hcA := (xonly_mul hw h0 hA hQ c).2 _ _ hc
    have eu : x' = f * (x' / f) := by field_simp
    have ev : y' = f * w' * (y' / (f * w')) := by field_simp
    generalize x' / f = u at hcA eu
    generalize y' / (f * w') = v at hcA ev
    have hxu : x ≠ u := fun h => hx (by rw [eu, h])
    have hl : (y + v) / (x - u) * (x - u) = y + v := div_mul_cancel₀ _ (sub_ne_zero.2 hxu)
    generalize (y + v) / (x - u) = l at hl
    refine ⟨l, u, ?_, alg w' u v l hw eu ev hl⟩
    rw [sub_eq_add_neg S]
    exact hS.add hcA.neg hxu (by linear_combination hl)
  constructor
  · intro hw
    have hw0 : w ≠ 0 := by rintro rfl; exact h0 (by simpa using hw.symm)
    obtain ⟨A, hA⟩ := exists_point (a := a) (b := b) (hw.trans hf) (mul_ne_zero h2 hw0)
    obtain ⟨l, u, h, e1, e2⟩ := key A w hA
    rw [← e1.1 rfl, ← e2 rfl] at h
    exact ⟨A, hA, h⟩
  · intro A w' y₃ hA hR
    obtain ⟨l, u, h, e1, e2⟩ := key A w' hA
    obtain ⟨ex, ey⟩ := hR.unique h
    exact ⟨e1.2 ex, by rw [e2 (e1.2 ex), ey, ← ex]⟩

/-! ## With `Z^2` and `Z^3` of both points, `N = 2 Y` -/

/-- The number `d` that is inverted and, from its inverse `i`, the candidates `(w, y_R)`. -/
structure RootFree (F : Type*) where
  d : F
  w : F → F
  yR : F → F

/-- `S = (X, N, ZZ, ZZZ)` on the curve and `c (f x_A, f^2) = (X', N', ZZ', ZZZ')` on `E_f`. -/
def rootFreeZZ (f xR X N ZZ ZZZ X' N' ZZ' ZZZ' : F) : RootFree F :=
  let fz := f * ZZ'; let fzz := f * ZZZ'
  let a₀ := N * fzz; let b₀ := N' * ZZZ; let t := ZZZ * fzz
  let a₁ := X * fz; let b₁ := X' * ZZ; let c := ZZ * fz
  let h := a₁ - b₁
  let p := 2 * (a₀ * b₀); let th := 2 * (t * h)
  let fa := f * a₀
  let num := (xR * c + a₁ + b₁) * (4 * h ^ 2) - (fa * a₀ + b₀ ^ 2)
  let dx := (X - xR * ZZ) * ZZ'
  let w := fun i => num * (i * th)
  { d := p * th, w, yR := fun i => ((b₀ * w i + fa) * dx - a₀ * h) * (i * p) }

omit [DecidableEq F] in
theorem exists_root_of_cube_eq_sq {ZZ ZZZ : F} (h : ZZ ^ 3 = ZZZ ^ 2) :
    ∃ z, ZZ = z ^ 2 ∧ ZZZ = z ^ 3 := by
  by_cases h0 : ZZ = 0
  · refine ⟨0, by simpa using h0, ?_⟩
    rw [h0] at h
    simpa using h.symm
  · refine ⟨ZZZ / ZZ, ?_, ?_⟩
    · field_simp; linear_combination h
    · field_simp; linear_combination ZZZ * h

/-- STATUS: Root-free check, with `Z^2` and `Z^3`. If `i d = 1`, then `w^2 = f` implies that
`A = (x_A, w)` is a point and `S - c A = (x_R, y_R)`; and for every point `A = (x_A, w')` with
`S - c A = (x_R, y₃)` the candidates are `w = w'` and `y_R = y₃`. -/
theorem rootFreeZZ_spec (h2 : (2 : F) ≠ 0) {xA f xR x y x' y' X N ZZ ZZZ X' N' ZZ' ZZZ' i : F}
    (hf : f = rhs a b xA) {Q : PtF a b f} (hQ : IsAff Q (f * xA) (f ^ 2)) {c : ℤ}
    (hc : IsAff (c • Q) x' y') {S : Pt a b} (hS : IsAff S x y)
    (hZ : ZZ ^ 3 = ZZZ ^ 2) (hX : X = x * ZZ) (hN : N = 2 * y * ZZZ)
    (hZ' : ZZ' ^ 3 = ZZZ' ^ 2) (hX' : X' = x' * ZZ') (hN' : N' = 2 * y' * ZZZ') :
    let o := rootFreeZZ f xR X N ZZ ZZZ X' N' ZZ' ZZZ'
    i * o.d = 1 →
    (o.w i ^ 2 = f → ∃ A : Pt a b, IsAff A xA (o.w i) ∧ IsAff (S - c • A) xR (o.yR i)) ∧
      ∀ (A : Pt a b) (w' y₃ : F), IsAff A xA w' → IsAff (S - c • A) xR y₃ →
        o.w i = w' ∧ o.yR i = y₃ := by
  obtain ⟨z, rfl, rfl⟩ := exists_root_of_cube_eq_sq hZ
  obtain ⟨q, rfl, rfl⟩ := exists_root_of_cube_eq_sq hZ'
  subst hX hN hX' hN'
  intro o hi
  have ed : o.d = 16 * f ^ 2 * (z * q) ^ 11 * y * y' * (f * x - x') := by
    simp only [o, rootFreeZZ]; ring
  have hd : o.d ≠ 0 := right_ne_zero_of_mul_eq_one hi
  have h0 : f ≠ 0 := fun h => hd (by rw [ed, h]; ring)
  have hx : x' ≠ f * x := fun h => hd (by rw [ed, h]; ring)
  refine rootFree_core h2 hf h0 hQ hc hS hx fun w' u v l hw eu ev hl => ?_
  have hv : v = l * (x - u) - y := by linear_combination -hl
  subst hw eu ev hv
  have e : (o.w i - w') * (2 * y * (l * (x - u) - y)) = w' * (x - u) ^ 2 * (xR - (l ^ 2 - x - u)) := by
    rw [ed] at hi
    simp only [o, rootFreeZZ]
    linear_combination (w' * (x - u) ^ 2 * (xR - (l ^ 2 - x - u))
      + w' * (2 * y * (l * (x - u) - y))) * hi
  have n1 : 2 * y * (l * (x - u) - y) ≠ 0 := fun h => hd (by
    rw [ed]; linear_combination 8 * w' ^ 9 * (z * q) ^ 11 * (x - u) * h)
  have n2 : w' * (x - u) ^ 2 ≠ 0 := mul_ne_zero (fun h => h0 (by rw [h]; ring))
    (pow_ne_zero 2 fun h => hx (by linear_combination -w' ^ 2 * h))
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, or_iff_right n2, sub_eq_zero] at e
    exact e
  · rwa [sub_eq_zero.2 h, mul_zero, mul_eq_zero, or_iff_left n1, sub_eq_zero] at e
  · rw [ed] at hi
    simp only [o, rootFreeZZ] at h ⊢
    rw [h]
    linear_combination (l * (x - xR) - y) * hi

omit [DecidableEq F] in
/-- STATUS: The number that is inverted is zero exactly if one of the two points has the
denominator `0` or order two, or `f = 0`, or the two points have the same `x` on `E_f`. -/
theorem rootFreeZZ_d_eq_zero (h2 : (2 : F) ≠ 0) (f xR x y x' y' z q : F) :
    (rootFreeZZ f xR (x * z ^ 2) (2 * y * z ^ 3) (z ^ 2) (z ^ 3) (x' * q ^ 2) (2 * y' * q ^ 3)
      (q ^ 2) (q ^ 3)).d = 0 ↔ f = 0 ∨ z = 0 ∨ q = 0 ∨ y = 0 ∨ y' = 0 ∨ f * x = x' := by
  have e : (rootFreeZZ f xR (x * z ^ 2) (2 * y * z ^ 3) (z ^ 2) (z ^ 3) (x' * q ^ 2) (2 * y' * q ^ 3)
      (q ^ 2) (q ^ 3)).d = 2 ^ 4 * (f ^ 2 * (z ^ 11 * (q ^ 11 * (y * (y' * (f * x - x')))))) := by
    simp only [rootFreeZZ]; ring
  simp [e, h2, sub_eq_zero]

/-! ## In Jacobian coordinates -/

/-- `S = (X, Y, z)` on the curve and `c (f x_A, f^2) = (X', Y', q)` on `E_f`. -/
def rootFreeJac (f xR X Y z X' Y' q : F) : RootFree F :=
  let u := f * X * q ^ 2; let v := X' * z ^ 2; let H := u - v
  let M := xR * f * z ^ 2 * q ^ 2 + u + v
  let A₀ := Y * q ^ 3; let B₀ := Y' * z ^ 3; let T := f * q * H
  let w := fun i => (M * H ^ 2 - f ^ 3 * A₀ ^ 2 - B₀ ^ 2) * i * z ^ 3 * q * H
  { d := 2 * A₀ * B₀ * T * z ^ 3, w
    yR := fun i => i * (2 * A₀ * B₀) * ((f ^ 2 * A₀ + B₀ * w i) * (X - xR * z ^ 2) - Y * T) }

/-- STATUS: Root-free check in Jacobian coordinates: the same statement as `rootFreeZZ_spec`. -/
theorem rootFreeJac_spec (h2 : (2 : F) ≠ 0) {xA f xR x y x' y' X Y z X' Y' q i : F}
    (hf : f = rhs a b xA) {Q : PtF a b f} (hQ : IsAff Q (f * xA) (f ^ 2)) {c : ℤ}
    (hc : IsAff (c • Q) x' y') {S : Pt a b} (hS : IsAff S x y)
    (hX : X = x * z ^ 2) (hY : Y = y * z ^ 3) (hX' : X' = x' * q ^ 2) (hY' : Y' = y' * q ^ 3) :
    let o := rootFreeJac f xR X Y z X' Y' q
    i * o.d = 1 →
    (o.w i ^ 2 = f → ∃ A : Pt a b, IsAff A xA (o.w i) ∧ IsAff (S - c • A) xR (o.yR i)) ∧
      ∀ (A : Pt a b) (w' y₃ : F), IsAff A xA w' → IsAff (S - c • A) xR y₃ →
        o.w i = w' ∧ o.yR i = y₃ := by
  subst hX hY hX' hY'
  intro o hi
  have ed : o.d = 2 * f * z ^ 11 * q ^ 9 * y * y' * (f * x - x') := by
    simp only [o, rootFreeJac]; ring
  have hd : o.d ≠ 0 := right_ne_zero_of_mul_eq_one hi
  have h0 : f ≠ 0 := fun h => hd (by rw [ed, h]; ring)
  have hx : x' ≠ f * x := fun h => hd (by rw [ed, h]; ring)
  refine rootFree_core h2 hf h0 hQ hc hS hx fun w' u v l hw eu ev hl => ?_
  have hv : v = l * (x - u) - y := by linear_combination -hl
  subst hw eu ev hv
  have e : (o.w i - w') * (2 * y * (l * (x - u) - y)) = w' * (x - u) ^ 2 * (xR - (l ^ 2 - x - u)) := by
    rw [ed] at hi
    simp only [o, rootFreeJac]
    linear_combination (w' * (x - u) ^ 2 * (xR - (l ^ 2 - x - u))
      + w' * (2 * y * (l * (x - u) - y))) * hi
  have n1 : 2 * y * (l * (x - u) - y) ≠ 0 := fun h => hd (by
    rw [ed]; linear_combination w' ^ 7 * z ^ 11 * q ^ 9 * (x - u) * h)
  have n2 : w' * (x - u) ^ 2 ≠ 0 := mul_ne_zero (fun h => h0 (by rw [h]; ring))
    (pow_ne_zero 2 fun h => hx (by linear_combination -w' ^ 2 * h))
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, or_iff_right n2, sub_eq_zero] at e
    exact e
  · rwa [sub_eq_zero.2 h, mul_zero, mul_eq_zero, or_iff_left n1, sub_eq_zero] at e
  · rw [ed] at hi
    simp only [o, rootFreeJac] at h ⊢
    rw [h]
    linear_combination (l * (x - xR) - y) * hi

omit [DecidableEq F] in
/-- STATUS: In Jacobian coordinates too, the number that is inverted is zero exactly if one of the two points
has the denominator `0` or order two, or `f = 0`, or the two points have the same `x` on `E_f`. -/
theorem rootFreeJac_d_eq_zero (h2 : (2 : F) ≠ 0) (f xR x y x' y' z q : F) :
    (rootFreeJac f xR (x * z ^ 2) (y * z ^ 3) z (x' * q ^ 2) (y' * q ^ 3) q).d = 0 ↔
      f = 0 ∨ z = 0 ∨ q = 0 ∨ y = 0 ∨ y' = 0 ∨ f * x = x' := by
  have e : (rootFreeJac f xR (x * z ^ 2) (y * z ^ 3) z (x' * q ^ 2) (y' * q ^ 3) q).d =
      2 * (f * (z ^ 11 * (q ^ 9 * (y * (y' * (f * x - x')))))) := by
    simp only [rootFreeJac]; ring
  simp [e, h2, sub_eq_zero]

/-! ## The decision, with parities -/

/-- `P` is the point that the pair `(x, s)` encodes: it has this `x`, and `y` has the parity `s`. -/
def Encodes {p : ℕ} [Fact p.Prime] {a b : ZMod p} (x : ZMod p) (s : ℕ) (P : Pt a b) : Prop :=
  ∃ y, IsAff P x y ∧ y.val % 2 = s

/-- From the conclusion `h` of either form, which holds if `d` is invertible and `S` and `c Q` are finite: the
test "`w^2 = f` and both parities are the given ones" passes exactly if `(x_A, s_A)` encodes a point `A` and
`(x_R, s_R)` encodes `S - c A`. -/
theorem rootFree_accept_iff {p : ℕ} [Fact p.Prime] {a b xA xR f w yR : ZMod p} {S : Pt a b} {c : ℤ}
    (sA sR : ℕ)
    (h : (w ^ 2 = f → ∃ A : Pt a b, IsAff A xA w ∧ IsAff (S - c • A) xR yR) ∧
      ∀ (A : Pt a b) (w' y₃ : ZMod p), IsAff A xA w' → IsAff (S - c • A) xR y₃ → w = w' ∧ yR = y₃)
    (hf : f = rhs a b xA) :
    (w ^ 2 = f ∧ w.val % 2 = sA ∧ yR.val % 2 = sR) ↔
      ∃ A : Pt a b, Encodes xA sA A ∧ Encodes xR sR (S - c • A) := by
  constructor
  · rintro ⟨hw, p1, p2⟩
    obtain ⟨A, hA, hR⟩ := h.1 hw
    exact ⟨A, ⟨w, hA, p1⟩, ⟨yR, hR, p2⟩⟩
  · rintro ⟨A, ⟨w', hA, p1⟩, ⟨y₃, hR, p2⟩⟩
    obtain ⟨rfl, rfl⟩ := h.2 A w' y₃ hA hR
    exact ⟨hf ▸ hA.sq_eq_rhs, p1, p2⟩

/-- STATUS: If only the `x` of the result is compared, the test is "`w^2 = f` and `w` has the key's parity",
provided that `d` is invertible and `S` and `c Q` are finite (the hypothesis is the conclusion of either form);
otherwise it decides nothing. (ECDSA compares `x` modulo `n`: the test would run for `x_R = r`, and for `r + n`
if `r + n < p`; its multiplier of the key has full length.) -/
theorem rootFree_x_iff {p : ℕ} [Fact p.Prime] {a b xA xR f w yR : ZMod p} {S : Pt a b} {c : ℤ} (sA : ℕ)
    (h : (w ^ 2 = f → ∃ A : Pt a b, IsAff A xA w ∧ IsAff (S - c • A) xR yR) ∧
      ∀ (A : Pt a b) (w' y₃ : ZMod p), IsAff A xA w' → IsAff (S - c • A) xR y₃ → w = w' ∧ yR = y₃)
    (hf : f = rhs a b xA) :
    (w ^ 2 = f ∧ w.val % 2 = sA) ↔
      ∃ A : Pt a b, Encodes xA sA A ∧ ∃ y₃, IsAff (S - c • A) xR y₃ := by
  constructor
  · rintro ⟨hw, p1⟩
    obtain ⟨A, hA, hR⟩ := h.1 hw
    exact ⟨A, ⟨w, hA, p1⟩, yR, hR⟩
  · rintro ⟨A, ⟨w', hA, p1⟩, y₃, hR⟩
    obtain ⟨rfl, rfl⟩ := h.2 A w' y₃ hA hR
    exact ⟨hf ▸ hA.sq_eq_rhs, p1⟩

/-- STATUS: The root-free check with `Z^2` and `Z^3`, whole. Let `S` and `c (f x_A, f^2)` be finite and `i d = 1`.
Then the test "`w^2 = f` and both parities are the given ones" passes exactly if `(x_A, s_A)` encodes a point `A`
and `(x_R, s_R)` encodes `S - c A`. For `d = 0` nothing is decided. -/
theorem rootFreeZZ_accept_iff {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {a b xA f xR x y x' y' X N ZZ ZZZ X' N' ZZ' ZZZ' i : ZMod p}
    (hf : f = rhs a b xA) {Q : PtF a b f} (hQ : IsAff Q (f * xA) (f ^ 2)) {c : ℤ}
    (hc : IsAff (c • Q) x' y') {S : Pt a b} (hS : IsAff S x y)
    (hZ : ZZ ^ 3 = ZZZ ^ 2) (hX : X = x * ZZ) (hN : N = 2 * y * ZZZ)
    (hZ' : ZZ' ^ 3 = ZZZ' ^ 2) (hX' : X' = x' * ZZ') (hN' : N' = 2 * y' * ZZZ') (sA sR : ℕ) :
    let o := rootFreeZZ f xR X N ZZ ZZZ X' N' ZZ' ZZZ'
    i * o.d = 1 →
    ((o.w i ^ 2 = f ∧ (o.w i).val % 2 = sA ∧ (o.yR i).val % 2 = sR) ↔
      ∃ A : Pt a b, Encodes xA sA A ∧ Encodes xR sR (S - c • A)) :=
  fun hi => rootFree_accept_iff sA sR (rootFreeZZ_spec h2 hf hQ hc hS hZ hX hN hZ' hX' hN' hi) hf

/-- STATUS: The same for the check in Jacobian coordinates. -/
theorem rootFreeJac_accept_iff {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {a b xA f xR x y x' y' X Y z X' Y' q i : ZMod p}
    (hf : f = rhs a b xA) {Q : PtF a b f} (hQ : IsAff Q (f * xA) (f ^ 2)) {c : ℤ}
    (hc : IsAff (c • Q) x' y') {S : Pt a b} (hS : IsAff S x y)
    (hX : X = x * z ^ 2) (hY : Y = y * z ^ 3) (hX' : X' = x' * q ^ 2) (hY' : Y' = y' * q ^ 3)
    (sA sR : ℕ) :
    let o := rootFreeJac f xR X Y z X' Y' q
    i * o.d = 1 →
    ((o.w i ^ 2 = f ∧ (o.w i).val % 2 = sA ∧ (o.yR i).val % 2 = sR) ↔
      ∃ A : Pt a b, Encodes xA sA A ∧ Encodes xR sR (S - c • A)) :=
  fun hi => rootFree_accept_iff sA sR (rootFreeJac_spec h2 hf hQ hc hS hX hY hX' hY' hi) hf

/-! ## Two unknown roots (not faster: each unknown root needs a chain of doublings of its own) -/

/-- Two points with different `x` and a third with another `x` than these add up to `O` exactly if they
are on a line. -/
theorem sum_eq_zero_iff_collinear {P₁ P₂ P₃ : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h₁ : IsAff P₁ x₁ y₁)
    (h₂ : IsAff P₂ x₂ y₂) (h₃ : IsAff P₃ x₃ y₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    P₁ + P₂ + P₃ = 0 ↔ y₁ * (x₂ - x₃) + y₂ * (x₃ - x₁) + y₃ * (x₁ - x₂) = 0 := by
  have d := sub_ne_zero.2 h12
  obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x₂) = y₁ - y₂ := ⟨_, div_mul_cancel₀ _ d⟩
  have s := h₁.add h₂ h12 hl
  have hy : y₂ = y₁ - l * (x₁ - x₂) := by linear_combination hl
  rw [add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    obtain ⟨ex, ey⟩ := (h ▸ s).unique h₃.neg
    rw [ex] at ey
    rw [hy]; linear_combination (x₁ - x₂) * ey
  · intro h
    have e3 : y₃ = y₁ - l * (x₁ - x₃) := by
      apply mul_right_cancel₀ d; rw [hy] at h; linear_combination h
    have q₁ := h₁.eqn
    have q₂ := h₂.eqn
    have q₃ := h₃.eqn
    rw [hy] at q₂
    rw [e3] at q₃
    have ex : l ^ 2 - x₁ - x₂ = x₃ := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero d (sub_ne_zero.2 h13)) (sub_ne_zero.2 h23))
      linear_combination (x₂ - x₃) * q₁ - (x₁ - x₃) * q₂ + (x₁ - x₂) * q₃
    rw [ex] at s
    refine s.point_eq ?_
    convert h₃.neg using 1
    rw [e3]; ring

omit [DecidableEq F] in
/-- STATUS: A relation `α y_R + β y_A + γ = 0` between unknown roots `y_R` of `f_R` and `y_A` of `f_A`
determines them: with `n = α^2 f_R - β^2 f_A - γ^2` and `d = 2 β γ`, `α d ≠ 0`, it holds exactly if
`n^2 = f_A d^2`, `y_A = n / d` and `y_R = -(β y_A + γ) / α`. -/
theorem two_roots_iff {α β γ fA fR yA yR : F} (hα : α ≠ 0) (hd : 2 * β * γ ≠ 0) :
    (yA ^ 2 = fA ∧ yR ^ 2 = fR ∧ α * yR + β * yA + γ = 0) ↔
      ((α ^ 2 * fR - β ^ 2 * fA - γ ^ 2) ^ 2 = fA * (2 * β * γ) ^ 2 ∧
        yA = (α ^ 2 * fR - β ^ 2 * fA - γ ^ 2) / (2 * β * γ) ∧ yR = -(β * yA + γ) / α) := by
  rw [eq_div_iff hd, eq_div_iff hα]
  constructor
  · rintro ⟨rfl, rfl, h⟩
    have e : yA * (2 * β * γ) = α ^ 2 * yR ^ 2 - β ^ 2 * yA ^ 2 - γ ^ 2 := by
      linear_combination -(α * yR - β * yA - γ) * h
    exact ⟨by rw [← e]; ring, e, by linear_combination h⟩
  · rintro ⟨h1, h2, h3⟩
    have eA : yA ^ 2 = fA := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hd)
      rw [← h1, ← h2]; ring
    refine ⟨eA, ?_, by linear_combination h3⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hα)
    linear_combination (yR * α - β * yA - γ) * h3 + h2 + β ^ 2 * eA

/-- STATUS: The check `P₁ + P₂ + P₃ = O` for `P₁ = (x₁, y_R r₁)`, `P₂ = (x₂, y_A r₂)`, `P₃ = (x₃, y₃)`
with different `x` is the relation `α y_R + β y_A + γ = 0` with `α = r₁ (x₂ - x₃)`, `β = r₂ (x₃ - x₁)`,
`γ = y₃ (x₁ - x₂)`. -/
theorem three_points_two_roots {P₁ P₂ P₃ : Pt a b} {x₁ r₁ yR x₂ r₂ yA x₃ y₃ : F}
    (h₁ : IsAff P₁ x₁ (yR * r₁)) (h₂ : IsAff P₂ x₂ (yA * r₂)) (h₃ : IsAff P₃ x₃ y₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    P₁ + P₂ + P₃ = 0 ↔ r₁ * (x₂ - x₃) * yR + r₂ * (x₃ - x₁) * yA + y₃ * (x₁ - x₂) = 0 := by
  rw [sum_eq_zero_iff_collinear h₁ h₂ h₃ h12 h13 h23]
  constructor <;> intro h <;> linear_combination h

/-- STATUS: One root for two points, up to a sign. On `E_f` with `f = y_A^2`, a second point
`R = (x_R, y_R)` is `(f x_R, f ρ)` with `ρ = y_A y_R`, a root of `f f_R`; the other root gives `-R`. -/
theorem one_root_for_two (h2 : (2 : F) ≠ 0) {f yA xR yR ρ : F} (hA : yA ^ 2 = f) (h0 : f ≠ 0)
    {R : Pt a b} (hR : IsAff R xR yR) (hρ : ρ ^ 2 = f * rhs a b xR) (hy : yR ≠ 0) :
    (IsAff (toF hA h0 R) (f * xR) (f * ρ) ↔ ρ = yA * yR) ∧
      (IsAff (toF hA h0 (-R)) (f * xR) (f * ρ) ↔ ρ = -(yA * yR)) ∧
      (ρ = yA * yR ↔ ρ ≠ -(yA * yR)) := by
  have t₁ := toF_isAff hA h0 hR
  have t₂ := toF_isAff hA h0 hR.neg
  have hy0 : yA * yR ≠ 0 := mul_ne_zero (by rintro rfl; exact h0 (by simpa using hA.symm)) hy
  refine ⟨⟨fun h => mul_left_cancel₀ h0 ?_, fun h => ?_⟩, ⟨fun h => mul_left_cancel₀ h0 ?_, fun h => ?_⟩,
    fun h h' => ?_, fun h => ?_⟩
  · linear_combination (h.unique t₁).2
  · rwa [h, ← mul_assoc]
  · linear_combination (h.unique t₂).2
  · rwa [h, show f * -(yA * yR) = f * yA * -yR by ring]
  · exact mul_ne_zero h2 hy0 (by linear_combination h' - h)
  · refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_right h
    rw [hρ, ← hR.sq_eq_rhs, ← hA]; ring

/-! Sanity, on `y^2 = x^3 - 3 x + 1` over `F_23`: `A = (9, 17)`, `f = 13`, `S = 7A = (20, 12)`, `c = 3`,
`3 (f x_A, f^2) = (1, 14)`, `R = 4A = (22, 16)`; another `x_R` is refused. For `S = -3A = (16, 22)` the true
equation with `R = -6A` has `d = 0`, whatever `x_R` is. -/
section
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
example : let o := rootFreeJac (13 : ZMod 23) 22 20 12 1 1 14 1
    21 * o.d = 1 ∧ o.w 21 = 17 ∧ o.yR 21 = 16 := by decide +kernel
example : (rootFreeJac (13 : ZMod 23) 21 20 12 1 1 14 1).w 21 ^ 2 ≠ 13 := by decide +kernel
example : ∀ xR, (rootFreeJac (13 : ZMod 23) xR 16 22 1 1 14 1).d = 0 := by decide +kernel
end

end NistP.PublicInput
