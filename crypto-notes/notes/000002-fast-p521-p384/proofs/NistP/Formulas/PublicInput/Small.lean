import NistP.Formulas.PublicInput.XOnly

/-!
# `x(2P)` and `x(3P)` from `x` alone, and joint tables `i A ± j R`

With `f = x^3 + a x + b`, `m = 3 x^2 + a`, `ψ = 12 x f - m^2` (the third division polynomial) and
`h = 4 f ((4 f)^2 - 2 m ψ)`:  `x(2P) = x - ψ / 4f` and `x(3P) = x + h / ψ^2`.
So the differences `x(i A) - x(j R)`, `i, j ≤ 3`, are known before `A` and `R` are decompressed, and
their inverses can come out of the power that makes a square root (`Root.lean`).
-/
namespace NistP.PublicInput

variable {F : Type*} [Field F] {a b : F}

/-- The numerator of the tangent's slope. -/
def tanNum (a x : F) : F := 3 * x ^ 2 + a

/-- `ψ = 12 x f - m^2`. -/
def psi (a b x : F) : F := 12 * x * rhs a b x - tanNum a x ^ 2

/-- `h = 4 f ((4 f)^2 - 2 m ψ)`. -/
def tripleNum (a b x : F) : F :=
  4 * rhs a b x * ((4 * rhs a b x) ^ 2 - 2 * tanNum a x * psi a b x)

/-- `ψ` is the third division polynomial. -/
theorem psi_eq (x : F) : psi a b x = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 := by
  unfold psi rhs tanNum; ring

/-- Another way to the numerator of `x(3P)`, from `x(2P + P) + x(2P - P)`: with `g = 4 f` and
`u = g x - ψ`, the numerator of `x(2P)`, it is `2 (x g + u) (x u + a g) - x ψ^2 + 4 b g^2`. -/
theorem tripleNum_eq (x g u : F) (hg : g = 4 * rhs a b x) (hu : u = g * x - psi a b x) :
    psi a b x ^ 2 * x + tripleNum a b x =
      2 * (x * g + u) * (x * u + a * g) - x * psi a b x ^ 2 + 4 * b * g ^ 2 := by
  subst hu hg
  unfold tripleNum psi rhs tanNum; ring

variable [DecidableEq F]

theorem exists_slope {P : Pt a b} {x y : F} (h : IsAff P x y) (hy : 2 * y ≠ 0) :
    ∃ l, l * (2 * y) = tanNum a x ∧ 4 * rhs a b x * (x - (l ^ 2 - 2 * x)) = psi a b x ∧
      IsAff (P + P) (l ^ 2 - 2 * x) (l * (x - (l ^ 2 - 2 * x)) - y) := by
  have hl : tanNum a x / (2 * y) * (2 * y) = tanNum a x := div_mul_cancel₀ _ hy
  generalize tanNum a x / (2 * y) = l at hl
  refine ⟨l, hl, ?_, h.double hy hl⟩
  rw [psi, ← hl, ← h.sq_eq_rhs]; ring

/-- STATUS: If `P = (x, y)` and `2P = (u, v)` is finite, then `4 f u = 4 f x - ψ` and `4 f ≠ 0`. -/
theorem x_double {P : Pt a b} {x y u v : F} (h : IsAff P x y) (hd : IsAff (P + P) u v) :
    4 * rhs a b x * u = 4 * rhs a b x * x - psi a b x ∧ 4 * rhs a b x ≠ 0 := by
  have hy := h.two_mul_y_ne hd.ne_zero
  obtain ⟨l, -, e, hl⟩ := exists_slope h hy
  refine ⟨?_, ?_⟩
  · rw [(hd.unique hl).1]; linear_combination -e
  · rw [← h.sq_eq_rhs, show 4 * y ^ 2 = (2 * y) ^ 2 by ring]
    exact pow_ne_zero 2 hy

/-- STATUS: For a finite point `P = (x, y)`, `ψ(x) = 0` exactly if `3P = O`. -/
theorem psi_eq_zero_iff (h2 : (2 : F) ≠ 0) {P : Pt a b} {x y : F} (h : IsAff P x y) :
    psi a b x = 0 ↔ P + P + P = 0 := by
  by_cases hy : 2 * y = 0
  · have hy0 : y = 0 := (mul_eq_zero.1 hy).resolve_left h2
    have hm : tanNum a x ≠ 0 := h.tangent_ne hy
    rw [h.add_self_eq_zero_iff.2 hy, zero_add, psi, ← h.sq_eq_rhs, hy0]
    simp [hm, h.ne_zero]
  · obtain ⟨l, -, e, hl⟩ := exists_slope h hy
    have hf := (x_double h hl).2
    rw [← e, mul_eq_zero, or_iff_right hf, sub_eq_zero, eq_comm, hl.x_eq_iff h,
      add_eq_zero_iff_eq_neg, or_iff_right]
    intro h'
    exact h.ne_zero (by simpa using h')

/-- STATUS: If `P = (x, y)` and `3P = (u, v)` is finite, then `ψ^2 u = ψ^2 x + h` and `ψ ≠ 0`. -/
theorem x_triple (h2 : (2 : F) ≠ 0) {P : Pt a b} {x y u v : F} (h : IsAff P x y)
    (ht : IsAff (P + P + P) u v) :
    psi a b x ^ 2 * u = psi a b x ^ 2 * x + tripleNum a b x ∧ psi a b x ≠ 0 := by
  have hψ : psi a b x ≠ 0 := fun e => ht.ne_zero ((psi_eq_zero_iff h2 h).1 e)
  refine ⟨?_, hψ⟩
  by_cases hy : 2 * y = 0
  · have hy0 : y = 0 := (mul_eq_zero.1 hy).resolve_left h2
    rw [h.add_self_eq_zero_iff.2 hy, zero_add] at ht
    rw [(ht.unique h).1, tripleNum, ← h.sq_eq_rhs, hy0]; ring
  · obtain ⟨l, hm, e, hl⟩ := exists_slope h hy
    have hd : x - (l ^ 2 - 2 * x) ≠ 0 := fun h0 => hψ (by rw [← e, h0, mul_zero])
    obtain ⟨μ, hμ⟩ : ∃ μ, μ * (x - (l ^ 2 - 2 * x)) = 2 * y := ⟨_, div_mul_cancel₀ _ hd⟩
    have := hl.add h (l := μ - l) (fun h0 => hd (by rw [h0, sub_self])) (by linear_combination -hμ)
    rw [(ht.unique this).1, tripleNum, ← e, ← hm, ← h.sq_eq_rhs]
    linear_combination (16 * y ^ 4 * (μ * (x - (l ^ 2 - 2 * x)) + 2 * y)
      - 32 * y ^ 4 * l * (x - (l ^ 2 - 2 * x))) * hμ

/-- STATUS: Affine `2P` and `3P` from one inverse. With `e = -ψ` and `i (2 y e) = 1`, the tangent's
slope is `m e i` and the slope of the chord through `P` and `2P = (x₂, y₂)` is `(y₂ - y) 8 f y i`.
Such an `i` exists exactly if neither `2P` nor `3P` is `O`. -/
theorem two_three_of_inv (h2 : (2 : F) ≠ 0) {P : Pt a b} {x y : F} (h : IsAff P x y) :
    (2 * y * -psi a b x ≠ 0 ↔ P + P ≠ 0 ∧ P + P + P ≠ 0) ∧
    ∀ i l x₂ y₂ l' x₃ y₃ : F, i * (2 * y * -psi a b x) = 1 →
      l = tanNum a x * (-psi a b x * i) → x₂ = l ^ 2 - (x + x) → y₂ = l * (x - x₂) - y →
      l' = (y₂ - y) * (rhs a b x * (8 * y) * i) → x₃ = l' ^ 2 - (x + x₂) → y₃ = l' * (x - x₃) - y →
      IsAff (P + P) x₂ y₂ ∧ IsAff (P + P + P) x₃ y₃ := by
  constructor
  · rw [mul_ne_zero_iff, neg_ne_zero, ne_eq, ne_eq, ne_eq, ne_eq, psi_eq_zero_iff h2 h,
      h.add_self_eq_zero_iff]
  · intro i l x₂ y₂ l' x₃ y₃ hi hl hx₂ hy₂ hl' hx₃ hy₃
    have hy : 2 * y ≠ 0 := fun h0 => by rw [h0] at hi; simp at hi
    have hm : l * (2 * y) = tanNum a x := by rw [hl]; linear_combination tanNum a x * hi
    have d := h.double hy hm
    rw [show l ^ 2 - 2 * x = x₂ by rw [hx₂]; ring, ← hy₂] at d
    have e := (x_double h d).1
    have k : (x - x₂) * (rhs a b x * (8 * y) * i) = -1 := by
      linear_combination -2 * y * i * e - hi
    have hx : x ≠ x₂ := fun h0 => by rw [h0] at k; simp at k
    have t := h.add d (l := l') hx (by rw [hl']; linear_combination (y₂ - y) * k)
    rw [show l' ^ 2 - x - x₂ = x₃ by rw [hx₃]; ring, ← hy₃, ← add_assoc] at t
    exact ⟨d, t⟩

omit [DecidableEq F] in
/-- STATUS: One power serves two points. For `t = 4 f_R e_A e_R`, `y_A = f_A t r`, `y_A^2 = f_A ≠ 0`
and `y_R^2 = f_R`, the number `r y_R` is the inverse of `(2 y_A e_A) (2 y_R e_R)`, and it changes its
sign with the sign of either root. -/
theorem inv_for_two_points {fA fR eA eR t r yA yR : F} (ht : t = 4 * (fR * (eA * eR)))
    (hA : yA = fA * t * r) (h0 : fA ≠ 0) (tA : yA ^ 2 = fA) (tR : yR ^ 2 = fR)
    {s u : F} (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) :
    s * u * (r * yR) * ((2 * (s * yA) * eA) * (2 * (u * yR) * eR)) = 1 := by
  have k := inv_of_root_test hA h0 tA
  rw [ht, ← tR] at k
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;> linear_combination k

/-! ## The joint table -/

/-- The denominators of `x(P)`, `x(2P)`, `x(3P)`: `1`, `4 f`, `ψ^2`. -/
def smallDen (a b x : F) : Fin 3 → F := ![1, 4 * rhs a b x, psi a b x ^ 2]

/-- The numerators of `x(i A) - x(j R)` from `x_A` and `x_R`, each by at most two multiplications from earlier
ones. (The entry for `i = j = 2` is not wanted by joint digits that are not both even.) -/
def jointNum (a b xA xR : F) : Fin 3 → Fin 3 → F :=
  let gA := 4 * rhs a b xA; let gR := 4 * rhs a b xR
  let pA := psi a b xA; let pR := psi a b xR
  let hA := tripleNum a b xA; let hR := tripleNum a b xR
  let d := xA - xR
  let n21 := gA * d - pA
  let n31 := pA ^ 2 * d + hA
  ![![d, gR * d + pR, pR ^ 2 * d - hR],
    ![n21, n21 * gR + gA * pR, n21 * pR ^ 2 - gA * hR],
    ![n31, n31 * gR + pA ^ 2 * pR, n31 * pR ^ 2 - pA ^ 2 * hR]]

theorem smallDen_mul (h2 : (2 : F) ≠ 0) {P : Pt a b} {x y u v : F} (h : IsAff P x y) (i : Fin 3)
    (hi : IsAff ((i.val + 1) • P) u v) :
    smallDen a b x i ≠ 0 ∧ smallDen a b x i * u =
      smallDen a b x i * x + ![0, -psi a b x, tripleNum a b x] i := by
  fin_cases i
  · simp only [zero_add, one_smul] at hi
    simp [smallDen, (hi.unique h).1]
  · rw [show ((⟨1, by omega⟩ : Fin 3).val + 1) • P = P + P from two_nsmul P] at hi
    obtain ⟨e, hn⟩ := x_double h hi
    exact ⟨hn, by simpa [smallDen, sub_eq_add_neg] using e⟩
  · rw [show ((⟨2, by omega⟩ : Fin 3).val + 1) • P = P + P + P from three'_nsmul P] at hi
    obtain ⟨e, hn⟩ := x_triple h2 h hi
    exact ⟨pow_ne_zero 2 hn, by simpa [smallDen] using e⟩

/-- STATUS: For `i, j ∈ {1, 2, 3}` with `i A = (u, v)` and `j R = (u', v')` finite, the numerator made
from `x_A` and `x_R` alone is `d_i(A) d_j(R) (u - u')` with non-zero denominators `d`; it is zero
exactly if `i A = ± j R`. -/
theorem jointNum_spec (h2 : (2 : F) ≠ 0) {A R : Pt a b} {xA yA xR yR u v u' v' : F}
    (hA : IsAff A xA yA) (hR : IsAff R xR yR) (i j : Fin 3)
    (hi : IsAff ((i.val + 1) • A) u v) (hj : IsAff ((j.val + 1) • R) u' v') :
    jointNum a b xA xR i j = smallDen a b xA i * smallDen a b xR j * (u - u') ∧
      smallDen a b xA i * smallDen a b xR j ≠ 0 ∧
      (jointNum a b xA xR i j = 0 ↔
        (i.val + 1) • A = (j.val + 1) • R ∨ (i.val + 1) • A = -((j.val + 1) • R)) := by
  obtain ⟨dA, eA⟩ := smallDen_mul h2 hA i hi
  obtain ⟨dR, eR⟩ := smallDen_mul h2 hR j hj
  have e : jointNum a b xA xR i j = smallDen a b xA i * smallDen a b xR j * (u - u') := by
    have : smallDen a b xA i * smallDen a b xR j * (u - u') =
        smallDen a b xR j * (smallDen a b xA i * u) - smallDen a b xA i * (smallDen a b xR j * u') := by
      ring
    rw [this, eA, eR]
    fin_cases i <;> fin_cases j <;> simp [jointNum, smallDen] <;> ring
  refine ⟨e, mul_ne_zero dA dR, ?_⟩
  rw [e, mul_eq_zero, or_iff_right (mul_ne_zero dA dR), sub_eq_zero, hi.x_eq_iff hj]

/-- STATUS: Sum and difference of two affine points from one inverse `w` of `x₁ - x₂`. -/
theorem sum_diff_of_inv {P Q : Pt a b} {x₁ y₁ x₂ y₂ w : F} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (hw : w * (x₁ - x₂) = 1) :
    (let l := (y₁ - y₂) * w; let x := l ^ 2 - x₁ - x₂; IsAff (P + Q) x (l * (x₁ - x) - y₁)) ∧
    (let l := (y₁ + y₂) * w; let x := l ^ 2 - x₁ - x₂; IsAff (P - Q) x (l * (x₁ - x) - y₁)) := by
  have hx : x₁ ≠ x₂ := fun h0 => by rw [h0] at hw; simp at hw
  refine ⟨h₁.add h₂ hx (by linear_combination (y₁ - y₂) * hw), ?_⟩
  rw [sub_eq_add_neg P]
  exact h₁.add h₂.neg hx (by linear_combination (y₁ + y₂) * hw)

/-! ## On the two curves -/

/-- STATUS: On a curve of large prime order `ψ(x) ≠ 0` for the `x` of every point. (For the other `x`
nothing is needed: a zero makes the root's test fail.) -/
theorem psi_ne_zero (C : Curve) {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    psi (-3 : C.F) C.b x ≠ 0 := by
  rw [ne_eq, psi_eq_zero_iff (two_ne_zero C) h]
  have := zsmul_ne_zero_of_small C h.ne_zero (k := 3) (by norm_num) (by norm_num)
  convert this using 2
  module

end NistP.PublicInput
