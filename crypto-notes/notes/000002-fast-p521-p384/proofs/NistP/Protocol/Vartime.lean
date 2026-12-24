import NistP.Protocol.StickyTurn
import NistP.Protocol.HalfSize
import NistP.Protocol.Api
import NistP.Protocol.EcdsaFast
import NistP.Protocol.Schnorr
import NistP.Formulas.Frame

/-!
# Variable-time sums: the branch that decides

A list of steps from an untrusted recoder is checked, and run with incomplete formulas on tables whose
points share a denominator. `Z ≠ 0` at the end decides the public double multiplication, ECDSA
verification or Schnorr verification; `Z = 0` leaves the question to the complete sum.
`NistP.Protocol.VartimeApi` joins the two branches. Two loops are shown to meet the contract
`SumResult`, on tables that are assumed right: one with the textbook formulas and one with the
formulas of the portable design. `NistP.Protocol.VartimeTables` adds the construction of the tables.
Tables over a common denominator are the relative coordinates of Fay (ePrint 2014/1014) and the effective affine
tables of Dettman (libsecp256k1, 2014).
The tables are numbered: 0 and 1 for the caller's points, 2 for `G`, 3 for `H = 2^h G`.
-/
namespace NistP.Vartime
open Finset

/-- An accumulator for the group `A` serves for every group that maps to `A`. -/
def StickyOps.comap {S Q A B : Type*} [AddCommGroup A] [AddCommGroup B] (o : StickyOps S Q A)
    (e : B →+ A) : StickyOps S Q B where
  rel s P := o.rel s (e P)
  relQ q T := o.relQ q (e T)
  zero := o.zero
  dbl := o.dbl
  add := o.add
  dbl_zero := o.dbl_zero
  add_zero := o.add_zero
  dbl_exact h h₁ h₂ := by rw [map_add]; exact o.dbl_exact h h₁ h₂
  add_exact h h' h₁ h₂ := by rw [map_add]; exact o.add_exact h h' h₁ h₂

section CommonDenominator
variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- STATUS: (Tables over a common denominator) Let every operand be held as `(x f^2, y f^3)` for one
`f`, run the checked steps with the Jacobian formulas for the constant `a f^4`, and multiply the last
`Z` by `f`. If `Z f ≠ 0`, then `(X, Y, Z f)` are Jacobian coordinates of `Σ k_t P_t`. -/
theorem runSteps_over {sizes : List ℕ} {ks : List ℤ} {steps : List PosStep}
    (h : checkSteps sizes ks steps) (hne : steps ≠ []) (P : ℕ → Pt a b) (f : F) {x y : ℕ → F}
    (hq : ∀ i < steps.length, IsAff ((steps.getD i default).operand P) (x i) (y i)) {X Y Z : F}
    (hr : (jacobianOps (a * f ^ 4) (b * f ^ 6)).runSteps steps (fun i => (f ^ 2 * x i, f ^ 3 * y i))
      (f ^ 2 * x (steps.length - 1), f ^ 3 * y (steps.length - 1), 1) = (X, Y, Z))
    (hZ : Z * f ≠ 0) :
    IsAff (∑ t ∈ range ks.length, ks.getD t 0 • P t) (X / (Z * f) ^ 2) (Y / (Z * f) ^ 3) := by
  have hf : f ≠ 0 := right_ne_zero_of_mul hZ
  have hl := List.length_pos_iff.2 hne
  let e := scaleEquiv (a := a) (b := b) hf rfl rfl
  have := ((jacobianOps (a * f ^ 4) (b * f ^ 6)).comap e.toAddMonoidHom).runSteps_exact h hne P
    (q := fun i => (f ^ 2 * x i, f ^ 3 * y i))
    (s := (f ^ 2 * x (steps.length - 1), f ^ 3 * y (steps.length - 1), 1))
    (fun i hi => scaleEquiv_isAff hf rfl rfl (hq i (by omega)))
    (by
      have := scaleEquiv_isAff hf rfl rfl (hq (steps.length - 1) (by omega))
      change IsAff _ (_ / 1 ^ 2) (_ / 1 ^ 3)
      rwa [one_pow, one_pow, div_one, div_one])
  have hs : ((jacobianOps (a * f ^ 4) (b * f ^ 6)).comap e.toAddMonoidHom).runSteps steps
      (fun i => (f ^ 2 * x i, f ^ 3 * y i))
      (f ^ 2 * x (steps.length - 1), f ^ 3 * y (steps.length - 1), 1) = (X, Y, Z) := by
    rw [← hr, StickyOps.runSteps, StickyOps.runSteps]
    congr 1
    generalize (f ^ 2 * x (steps.length - 1), f ^ 3 * y (steps.length - 1), (1 : F)) = s
    induction steps.length - 1 generalizing s with
    | zero => rfl
    | succ m ih => exact ih _
  rw [hs] at this
  have h3 := isAff_of_scaleEquiv hf rfl rfl (this (left_ne_zero_of_mul hZ))
  rwa [div_div, div_div, ← mul_pow, ← mul_pow] at h3

end CommonDenominator

variable {C : Curve}

theorem xModEq_iff {X : C.Point} {r : ℕ} (hr : r < C.n) : C.XModEq X r ↔ C.XModN X r :=
  ⟨fun ⟨_, _, h, e⟩ => (Curve.xModN_iff_of_isAff h hr).2 e,
    fun h => let ⟨x, y, h'⟩ := exists_isAff h.ne_zero
      ⟨x, y, h', (Curve.xModN_iff_of_isAff h' hr).1 h⟩⟩

/-- The points of the four tables. -/
noncomputable def tables (h : ℕ) (P₀ P₁ : C.Point) : ℕ → C.Point
  | 0 => P₀
  | 1 => P₁
  | 2 => C.G
  | _ => (2 : ℤ) ^ h • C.G

/-- What a variable-time routine promises for a list of steps: if `Z ≠ 0`, the list is not empty and
`(X, Y, Z)` are Jacobian coordinates of the value of Horner's rule over it. This is soundness
only: a routine that always returns `Z = 0` keeps the promise, and is merely slow. -/
def SumResult (h : ℕ) (P₀ P₁ : C.Point) (steps : List PosStep) (X Y Z : C.F) : Prop :=
  Z ≠ 0 → steps ≠ [] ∧ IsAff (runSteps (tables h P₀ P₁) steps) (X / Z ^ 2) (Y / Z ^ 3)

/-- STATUS: The loop with the textbook Jacobian formulas on tables over a common denominator `f` keeps
this promise for every non-empty checked list whose table entries are right, whatever `f` is. -/
theorem sumResult_of_run {h : ℕ} {P₀ P₁ : C.Point} {sizes : List ℕ} {ks : List ℤ}
    {steps : List PosStep} (hc : checkSteps sizes ks steps) (hne : steps ≠ []) (f : C.F)
    {x y : ℕ → C.F}
    (hq : ∀ i < steps.length, IsAff ((steps.getD i default).operand (tables h P₀ P₁)) (x i) (y i))
    {X Y Z : C.F}
    (hr : (jacobianOps (-3 * f ^ 4) (C.b * f ^ 6)).runSteps steps (fun i => (f ^ 2 * x i, f ^ 3 * y i))
      (f ^ 2 * x (steps.length - 1), f ^ 3 * y (steps.length - 1), 1) = (X, Y, Z)) :
    SumResult h P₀ P₁ steps X Y (Z * f) := fun hZ =>
  ⟨hne, by rw [(runSteps_of_check hc hne _).2]; exact runSteps_over hc hne _ f hq hr hZ⟩

/-- STATUS: The loop in tangent coordinates with formulas that turn the sign, on tables of points
`(x f^2, 2 y f^3)` over a common denominator `f`, keeps this promise for every non-empty checked list
whose table entries are right, whatever `f` is; at the end `N` is halved and its sign set right, and
`Z` is multiplied by `f`. -/
theorem sumResult_of_tangent_run {h : ℕ} {P₀ P₁ : C.Point} {sizes : List ℕ} {ks : List ℤ}
    {steps : List PosStep} (hc : checkSteps sizes ks steps) (hne : steps ≠ []) (f : C.F)
    {x y : ℕ → C.F}
    (hq : ∀ i < steps.length, IsAff ((steps.getD i default).operand (tables h P₀ P₁)) (x i) (y i))
    {X N Z L : C.F} {flip : Bool}
    (hr : let X₀ := f ^ 2 * x (steps.length - 1)
      (tangentOps (-3 * f ^ 4) (C.b * f ^ 6) C.two_ne_zero_F).runSteps steps
        (fun i => (f ^ 2 * x i, f ^ 3 * (2 * y i)))
        (X₀, f ^ 3 * (2 * y (steps.length - 1)), 1, 3 * (X₀ - f ^ 2) * (X₀ + f ^ 2))
        = ((X, N, Z, L), flip)) :
    SumResult h P₀ P₁ steps X (if flip then -(N / 2) else N / 2) (Z * f) := by
  refine fun hZ => ⟨hne, ?_⟩
  have hf : f ≠ 0 := right_ne_zero_of_mul hZ
  have hZ' : Z ≠ 0 := left_ne_zero_of_mul hZ
  have h2 := C.two_ne_zero_F
  have hl := List.length_pos_iff.2 hne
  let e := scaleEquiv (a := (-3 : C.F)) (b := C.b) hf rfl rfl
  have hop (i) (hi : i < steps.length) :
      IsAff ((steps.getD i default).operand fun t => e (tables h P₀ P₁ t)) (f ^ 2 * x i)
        (f ^ 3 * y i) := by
    rw [PosStep.operand, ← map_zsmul]
    exact scaleEquiv_isAff hf rfl rfl (hq i hi)
  have := (tangentOps (-3 * f ^ 4) (C.b * f ^ 6) h2).runSteps_exact hc hne
    (fun t => e (tables h P₀ P₁ t)) (q := fun i => (f ^ 2 * x i, f ^ 3 * (2 * y i)))
    (fun i hi => by
      change IsAff _ _ (f ^ 3 * (2 * y i) / 2)
      rw [show f ^ 3 * (2 * y i) / 2 = f ^ 3 * y i by field_simp]
      exact hop i (by omega))
    (s := (f ^ 2 * x (steps.length - 1), f ^ 3 * (2 * y (steps.length - 1)), 1,
      3 * (f ^ 2 * x (steps.length - 1) - f ^ 2) * (f ^ 2 * x (steps.length - 1) + f ^ 2)))
    ⟨_, _, hop _ (by omega), by simp, by simp only; ring, fun _ => by simp only; ring⟩
  simp only at hr
  rw [hr] at this
  obtain ⟨x', y', hP, hX, hN, -⟩ := this hZ'
  simp only [← map_zsmul, ← map_sum, ← (runSteps_of_check hc hne _).2] at hP hX hN
  have hx : X / (Z * f) ^ 2 = x' / f ^ 2 := by rw [hX]; field_simp
  cases flip
  · have hy : N / 2 / (Z * f) ^ 3 = y' / f ^ 3 := by rw [hN]; field_simp
    simpa only [Bool.false_eq_true, ite_false, hx, hy] using isAff_of_scaleEquiv hf rfl rfl hP
  · have hy : -(N / 2) / (Z * f) ^ 3 = -y' / f ^ 3 := by rw [hN]; field_simp
    have hP' := hP.neg
    simp only [TurnOps.signed, ite_true, neg_neg] at hP'
    simpa only [ite_true, hx, hy] using isAff_of_scaleEquiv hf rfl rfl hP'

/-- The list with the one step "add `G`" and the result `(x_G, y_G, 1)`. -/
example (P₀ P₁ : C.Point) : checkSteps [1, 1, 1, 1] [0, 0, 1, 0] [⟨0, 2, 0, false⟩] ∧
    SumResult 5 P₀ P₁ [⟨0, 2, 0, false⟩] C.gx C.gy 1 :=
  ⟨by decide, fun _ => ⟨by simp, by
    simpa [runSteps, hornerDown, PosStep.operand, PosStep.digit, tables] using C.G_isAff⟩⟩

theorem SumResult.isAff {h : ℕ} {P₀ P₁ : C.Point} {steps : List PosStep} {X Y Z : C.F}
    (hr : SumResult h P₀ P₁ steps X Y Z) {sizes : List ℕ} {k₀ k₁ k₂ k₃ : ℤ}
    (hc : checkSteps sizes [k₀, k₁, k₂, k₃] steps) (hZ : Z ≠ 0) :
    IsAff (k₀ • P₀ + k₁ • P₁ + (k₂ + k₃ * 2 ^ h) • C.G) (X / Z ^ 2) (Y / Z ^ 3) := by
  obtain ⟨hne, hA⟩ := hr hZ
  rw [runSteps_four hc hne] at hA
  rwa [add_zsmul, mul_zsmul, ← add_assoc]

/-- STATUS: The public double multiplication: if the steps pass the check for numbers congruent to `b`
and `a` and `Z ≠ 0`, the status is OK and the output is the encoding of `(X / Z^2, Y / Z^3)`. (For
`Z = 0` the complete sum answers.) -/
theorem mul2_of_steps {a b bs : Bytes} {Q : C.Point} (hQ : C.decodeXY bs = some Q) {h : ℕ}
    {P₁ : C.Point} {steps : List PosStep} {X Y Z : C.F} (hr : SumResult h Q P₁ steps X Y Z)
    {sizes : List ℕ} {k₀ k₂ k₃ : ℤ} (hc : checkSteps sizes [k₀, 0, k₂, k₃] steps)
    (hb : (k₀ : C.S) = C.scalar b) (ha : ((k₂ + k₃ * 2 ^ h : ℤ) : C.S) = C.scalar a) (hZ : Z ≠ 0) :
    Api.mul2 C.toParams a b bs =
      (.ok, beBytes C.bytes (X / Z ^ 2).val ++ beBytes C.bytes (Y / Z ^ 3).val) := by
  have hA := hr.isAff hc hZ
  rw [zero_zsmul, add_zero, ← Curve.intCast_smul, ← Curve.intCast_smul, ha, hb, add_comm] at hA
  rw [Curve.api_mul2 a b hQ, Curve.result, ite_eq_right hA.ne_zero, Curve.encodeXY_of_isAff hA]

/-- STATUS: ECDSA verification in variable time: with a checked inverse `w` of `s` and checked steps for
`r w` and `e w`, if `Z ≠ 0` then the product test on `r`, `X`, `Z` decides the signature. -/
theorem ecdsa_of_steps {Q P₁ : C.Point} {e s w : C.S} {r : ℕ} (hr0 : 0 < r) (hrn : r < C.n)
    (hw : s * w = 1) {h : ℕ} {steps : List PosStep} {X Y Z : C.F}
    (hr : SumResult h Q P₁ steps X Y Z) {sizes : List ℕ} {k₀ k₂ k₃ : ℤ}
    (hc : checkSteps sizes [k₀, 0, k₂, k₃] steps) (hb : (k₀ : C.S) = r * w)
    (ha : ((k₂ + k₃ * 2 ^ h : ℤ) : C.S) = e * w) (hZ : Z ≠ 0) :
    C.EcdsaValid Q e r s ↔
      (r : C.F) * Z ^ 2 = X ∨ (r + C.n < C.p ∧ ((r + C.n : ℕ) : C.F) * Z ^ 2 = X) := by
  have hA := hr.isAff hc hZ
  obtain ⟨hs, he⟩ := Curve.ecdsaPoint_of_checked_inverse Q e r hw
  rw [zero_zsmul, add_zero, ← Curve.intCast_smul, ← Curve.intCast_smul, ha, hb, add_comm, ← he] at hA
  rw [Curve.ecdsaValid_iff_point, Curve.xModN_iff_of_isAff hA hrn,
    Curve.x_mod_n_iff hZ (X := X) (by field_simp) hrn]
  simp [hs, (Curve.natCast_S_ne_zero_iff hrn).2 hr0]

/-- STATUS: The equation of a Schnorr signature with half-size scalars: with checked `u = v c`, `v ≠ 0`
modulo `n` and checked steps for `-u`, `-(v - 1)` and the two halves of `v s`, if `Z ≠ 0` then
`s G = R + c A` holds exactly if `X = x_R Z^2` and `Y = y_R Z^3`. -/
theorem half_of_steps {A R : C.Point} {s c : C.S} {x y : C.F} (hR : IsAff R x y) {u v t₀ t₁ : ℤ}
    {h : ℕ} (hv : (v : C.S) ≠ 0) (hu : (u : C.S) = v * c)
    (ht : ((t₀ + t₁ * 2 ^ h : ℤ) : C.S) = v * s) {steps : List PosStep} {X Y Z : C.F}
    (hr : SumResult h A R steps X Y Z) {sizes : List ℕ}
    (hc : checkSteps sizes [-u, -(v - 1), t₀, t₁] steps) (hZ : Z ≠ 0) :
    s • C.G = R + c • A ↔ X = x * Z ^ 2 ∧ Y = y * Z ^ 3 := by
  have hA := hr.isAff hc hZ
  rw [← Curve.intCast_smul, ← Curve.intCast_smul, ← Curve.intCast_smul, ht] at hA
  push_cast at hA
  rw [hu] at hA
  rw [← div_eq_iff (pow_ne_zero 2 hZ), ← div_eq_iff (pow_ne_zero 3 hZ)]
  constructor
  · intro he
    have : -((v : C.S) * c) • A + -((v : C.S) - 1) • R + ((v : C.S) * s) • C.G = R := by
      linear_combination (norm := module) (v : C.S) • he
    rw [this] at hA
    exact hA.unique hR
  · rintro ⟨h2, h3⟩
    rw [h2, h3] at hA
    exact (smul_right_inj hv).1 (by linear_combination (norm := module) hA.point_eq hR)

/-- STATUS: The same for the validity of a parsed signature, with its challenge for `c`. -/
theorem schnorr_of_steps {S : Exec.Schnorr.Suite} {pk ctx m sig : Bytes} {A R : C.Point} {s : C.S}
    (hp : Curve.Schnorr.Parsed C pk sig A R s) {x y : C.F} (hR : IsAff R x y) {u v t₀ t₁ : ℤ} {h : ℕ}
    (hv : (v : C.S) ≠ 0) (hu : (u : C.S) = v * Curve.Schnorr.chal C S R A ctx m)
    (ht : ((t₀ + t₁ * 2 ^ h : ℤ) : C.S) = v * s) {steps : List PosStep} {X Y Z : C.F}
    (hr : SumResult h A R steps X Y Z) {sizes : List ℕ}
    (hc : checkSteps sizes [-u, -(v - 1), t₀, t₁] steps) (hZ : Z ≠ 0) :
    Curve.Schnorr.Valid C S pk ctx m sig ↔ X = x * Z ^ 2 ∧ Y = y * Z ^ 3 := by
  rw [← half_of_steps hR hv hu ht hr hc hZ]
  refine ⟨fun ⟨A', R', s', hp', he⟩ => ?_, fun he => ⟨A, R, s, hp, he⟩⟩
  obtain ⟨rfl, rfl, rfl⟩ := hp.unique hp'
  exact he

end NistP.Vartime
