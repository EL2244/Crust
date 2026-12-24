import NistP.Formulas.Rounds
import NistP.Formulas.PublicInput.RootFree
import NistP.Formulas.PublicInput.BeforeRoot
import NistP.Formulas.Public.CheckTwoUnknownRoots
import NistP.Formulas.Public.CheckWithoutRootJac
import NistP.Formulas.Public.CheckWithoutRootZz
import NistP.Formulas.Public.Odd357FromX
import NistP.Formulas.Public.Odd357WithRoot
import NistP.Formulas.Public.TwoThreeForTwo
import NistP.Formulas.Public.JointTableWithRoots

/-!
# The programs of the catalogue and the theorems on public inputs

The files of this directory state their theorems for definitions written by hand. Here these are tied to the programs of
the family `public`. Two programs name the wanted roots as inputs that no line reads; for them the statement is derived
from the test `r^2 v = 1`, which is what an implementation has.
-/
namespace NistP

section
variable {R : Type*} [CommRing R]

theorem Expr.eval_congr {env env' : List R} (e : Expr)
    (h : ∀ i ∈ e.reads, env.getD i ((0 : ℤ) : R) = env'.getD i ((0 : ℤ) : R)) : e.eval env = e.eval env' := by
  induction e <;> simp_all [Expr.eval, Expr.reads, or_imp, forall_and]

/-- An input that is not read has no influence on the results. -/
theorem Slp.eval_set (p : Slp) (inp : List R) (k : ℕ) (y : R)
    (h : (p.lines.all fun e => !e.reads.contains k) = true) (ho : k ∉ p.outs) : p.eval (inp.set k y) = p.eval inp := by
  have key : ∀ (es : List Expr) (env env' : List R), (∀ e ∈ es, k ∉ e.reads) → env.length = env'.length →
      (∀ i ≠ k, env.getD i ((0 : ℤ) : R) = env'.getD i ((0 : ℤ) : R)) →
      ∀ i ≠ k, (Slp.runLines env es).getD i ((0 : ℤ) : R) = (Slp.runLines env' es).getD i ((0 : ℤ) : R) := by
    intro es
    induction es with
    | nil => exact fun _ _ _ _ h => h
    | cons e es ih =>
      intro env env' hr hl he
      refine ih _ _ (fun e he => hr e (List.mem_cons_of_mem _ he)) (by simp [hl]) fun i hi => ?_
      rw [e.eval_congr fun j hj => he j fun hjk => hr e List.mem_cons_self (hjk ▸ hj)]
      have := he i hi
      rcases lt_or_ge i env.length with hi | hi
      · simpa only [List.getD, List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi)] using this
      · simp only [List.getD, List.getElem?_append_right hi, List.getElem?_append_right (hl ▸ hi), hl]
  refine List.map_congr_left fun v hv => key _ _ _ (by simpa using h) (by simp) (fun i hi => ?_) v fun e => ho (e ▸ hv)
  simp [List.getD, List.getElem?_set_ne hi.symm]

end

namespace Formulas
open PublicInput
variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- STATUS: The program `check-without-root-jac` computes the values `rootFreeJac` of `RootFree.lean`. -/
theorem check_without_root_jac.eq_rootFreeJac {f xR X Y z X' Y' q i w y d : F}
    (ε : check_without_root_jac.prog.eval [f, xR, X, Y, z, X', Y', q, i] = [w, y, d]) :
    let o := rootFreeJac f xR X Y z X' Y' q
    w = o.w i ∧ y = o.yR i ∧ d = o.d := by
  simp only [rootFreeJac]
  refine check_without_root_jac.lines ε ?_
  intros
  subst_vars
  refine ⟨by ring, by ring, by ring⟩

omit [DecidableEq F] in
/-- STATUS: The program `check-without-root-zz` computes the values `rootFreeZZ` of `RootFree.lean`. -/
theorem check_without_root_zz.eq_rootFreeZZ {f xR X N ZZ ZZZ X' N' ZZ' ZZZ' i w y d : F}
    (ε : check_without_root_zz.prog.eval [f, xR, X, N, ZZ, ZZZ, X', N', ZZ', ZZZ', i] = [w, y, d]) :
    let o := rootFreeZZ f xR X N ZZ ZZZ X' N' ZZ' ZZZ'
    w = o.w i ∧ y = o.yR i ∧ d = o.d := by
  refine check_without_root_zz.lines ε ?_
  intros
  subst_vars
  exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
/-- STATUS: The program `odd-357-from-x` computes the values `beforeRoot` of `BeforeRoot.lean`, for `a = -3`. -/
theorem odd_357_from_x.eq_beforeRoot {x b f D X₃ Y₃ X₅ Y₅ X₇ Y₇ : F}
    (ε : odd_357_from_x.prog.eval [x, b] = [f, D, X₃, Y₃, X₅, Y₅, X₇, Y₇]) :
    let o := beforeRoot x (rhs (-3) b x) (tanNum (-3) x)
    f = rhs (-3) b x ∧ D = o.D ∧ X₃ = o.X₃ ∧ Y₃ = o.Y₃ ∧ X₅ = o.X₅ ∧ Y₅ = o.Y₅ ∧ X₇ = o.X₇ ∧ Y₇ = o.Y₇ := by
  rw [show rhs (-3) b x = (x ^ 2 - 3) * x + b by rw [rhs]; ring,
    show tanNum (-3) x = 3 * x ^ 2 - 3 by rw [tanNum]; ring]
  refine odd_357_from_x.lines ε ?_
  intros
  subst_vars
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq F] in
/-- STATUS: The program `odd-357-with-root` computes the values of `beforeRoot_sound`: the root `f (2 D) r`, and the
numerators of `beforeRoot` times `r^2` and `r^3`. -/
theorem odd_357_with_root.eq_beforeRoot {x b r w x₃ y₃ x₅ y₅ x₇ y₇ v D : F}
    (ε : odd_357_with_root.prog.eval [x, b, r] = [w, x₃, y₃, x₅, y₅, x₇, y₇, v, D]) :
    let o := beforeRoot x (rhs (-3) b x) (tanNum (-3) x)
    w = rhs (-3) b x * (2 * o.D) * r ∧ v = rhs (-3) b x * (2 * o.D) * (2 * o.D) ∧ x₃ = o.X₃ * r ^ 2 ∧
      y₃ = o.Y₃ * r ^ 3 ∧ x₅ = o.X₅ * r ^ 2 ∧ y₅ = o.Y₅ * r ^ 3 ∧ x₇ = o.X₇ * r ^ 2 ∧ y₇ = o.Y₇ * r ^ 3 := by
  rw [show rhs (-3) b x = (x ^ 2 - 3) * x + b by rw [rhs]; ring,
    show tanNum (-3) x = 3 * x ^ 2 - 3 by rw [tanNum]; ring, pow_succ r 2]
  refine odd_357_with_root.lines ε ?_
  intros
  subst_vars
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- STATUS: `two-three-for-two` from the test alone. Let `R = (x_R, w_R)` be a point and `r^2 v = 1`; the inputs
`y_A`, `y_R` are arbitrary. Then `A = (x_A, w_A)` is a point, and the results are `2A`, `3A`, `2R`, `3R`. -/
theorem two_three_for_two.of_roots (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0)
    {b xA yA xR yR r wR v wA x2A y2A x3A y3A x2R y2R x3R y3R t : F} {R : Pt (-3 : F) b} (hR : Rep.aff R xR wR)
    (ε : two_three_for_two.prog.eval [xA, yA, xR, yR, b, r, wR] = [v, wA, x2A, y2A, x3A, y3A, x2R, y2R, x3R, y3R, t])
    (hr : r ^ 2 * v = 1) :
    ∃ A : Pt (-3 : F) b, Rep.aff A xA wA ∧ Rep.aff ((2 : ℤ) • A) x2A y2A ∧ Rep.aff ((3 : ℤ) • A) x3A y3A ∧
      Rep.aff ((2 : ℤ) • R) x2R y2R ∧ Rep.aff ((3 : ℤ) • R) x3R y3R := by
  have e : r * wA * t = r ^ 2 * v ∧ wA ^ 2 = (xA ^ 3 - 3 * xA + b) * r ^ 2 * v := by
    refine two_three_for_two.lines ε ?_
    intro xx fA
    intros
    rw [‹wA = _›, ‹v = _›, ‹fA = _›, ‹xx = _›]
    constructor <;> ring
  obtain ⟨e₁, e₂⟩ := e
  have hw : wA ≠ 0 := fun h => by rw [h, hr] at e₁; simp at e₁
  obtain ⟨A, hA⟩ := exists_point (a := -3) (b := b) (x := xA) (y := wA)
    (by linear_combination e₂ + (xA ^ 3 - 3 * xA + b) * hr) (mul_ne_zero h₂ hw)
  rw [← Slp.eval_set _ _ 1 wA (by decide) (by decide),
    ← Slp.eval_set _ _ 3 wR (by decide) (by decide)] at ε
  obtain ⟨a, b, c, d, e, -⟩ := two_three_for_two.correct h₂ h₃ ⟨_, _, hA, rfl, rfl⟩ hR ε (e₁.trans hr) rfl
  exact ⟨A, a, b, c, d, e⟩

/-- STATUS: `joint-table-with-roots` from the test alone. Let `R = (x_R, w_R)` be a point and `r^2 v = 1`; the inputs
`y_A`, `y_R` are arbitrary. Then `A = (x_A, w_A)` is a point, and the results are `3A`, `3R` and `iA ± jR` for
`i, j` in 1, 2, 3, not both 2. -/
theorem joint_table_with_roots.of_roots (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0)
    {b xA yA xR yR r wR half v wA x3A y3A x3R y3R xs11 ys11 xd11 yd11 xs12 ys12 xd12 yd12 xs13 ys13 xd13 yd13 xs21 ys21 xd21 yd21 xs23
      ys23 xd23 yd23 xs31 ys31 xd31 yd31 xs32 ys32 xd32 yd32 xs33 ys33 xd33 yd33 t : F}
    (hh : 2 * half = 1) {R : Pt (-3 : F) b} (hR : Rep.aff R xR wR)
    (ε : joint_table_with_roots.prog.eval [xA, yA, xR, yR, b, r, wR, half] =
      [v, wA, x3A, y3A, x3R, y3R, xs11, ys11, xd11, yd11, xs12, ys12, xd12, yd12, xs13, ys13, xd13, yd13, xs21,
       ys21, xd21, yd21, xs23, ys23, xd23, yd23, xs31, ys31, xd31, yd31, xs32, ys32, xd32, yd32, xs33, ys33,
       xd33, yd33, t])
    (hr : r ^ 2 * v = 1) :
    ∃ A : Pt (-3 : F) b, Rep.aff A xA wA ∧
      Rep.aff ((3 : ℤ) • A) x3A y3A ∧ Rep.aff ((3 : ℤ) • R) x3R y3R ∧ Rep.aff (A + R) xs11 ys11 ∧
      Rep.aff (A - R) xd11 yd11 ∧ Rep.aff (A + (2 : ℤ) • R) xs12 ys12 ∧
      Rep.aff (A - (2 : ℤ) • R) xd12 yd12 ∧ Rep.aff (A + (3 : ℤ) • R) xs13 ys13 ∧
      Rep.aff (A - (3 : ℤ) • R) xd13 yd13 ∧ Rep.aff ((2 : ℤ) • A + R) xs21 ys21 ∧
      Rep.aff ((2 : ℤ) • A - R) xd21 yd21 ∧ Rep.aff ((2 : ℤ) • A + (3 : ℤ) • R) xs23 ys23 ∧
      Rep.aff ((2 : ℤ) • A - (3 : ℤ) • R) xd23 yd23 ∧ Rep.aff ((3 : ℤ) • A + R) xs31 ys31 ∧
      Rep.aff ((3 : ℤ) • A - R) xd31 yd31 ∧ Rep.aff ((3 : ℤ) • A + (2 : ℤ) • R) xs32 ys32 ∧
      Rep.aff ((3 : ℤ) • A - (2 : ℤ) • R) xd32 yd32 ∧ Rep.aff ((3 : ℤ) • A + (3 : ℤ) • R) xs33 ys33 ∧
      Rep.aff ((3 : ℤ) • A - (3 : ℤ) • R) xd33 yd33 := by
  have e : r * wA * t = r ^ 2 * v ∧ wA ^ 2 = (xA ^ 3 - 3 * xA + b) * r ^ 2 * v := by
    refine joint_table_with_roots.lines ε ?_
    intro xx fA
    intros
    have hj := ‹_ = r * t›
    rw [‹wA = _›, ‹v = _›, hj, ‹fA = _›, ‹xx = _›]
    constructor <;> ring
  obtain ⟨e₁, e₂⟩ := e
  have hw : wA ≠ 0 := fun h => by rw [h, hr] at e₁; simp at e₁
  obtain ⟨A, hA⟩ := exists_point (a := -3) (b := b) (x := xA) (y := wA)
    (by linear_combination e₂ + (xA ^ 3 - 3 * xA + b) * hr) (mul_ne_zero h₂ hw)
  rw [← Slp.eval_set _ _ 1 wA (by decide +kernel) (by decide +kernel),
    ← Slp.eval_set _ _ 3 wR (by decide +kernel) (by decide +kernel)] at ε
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, -⟩ :=
    joint_table_with_roots.correct h₂ h₃ hh ⟨_, _, hA, rfl, rfl⟩ hR ε (e₁.trans hr) rfl
  exact ⟨A, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩

open PublicInput in
/-- STATUS: For three points with different x-coordinates, two of them with y-coordinates known up to a root, and results `al`, `d` of
`check-two-unknown-roots` not 0: the sum is `O` exactly if `n^2 = f_A d^2` and the roots are `y_A = n / d`, `y_R = -(be y_A + ga) / al`.
The first condition alone does not tell the signs of the roots. -/
theorem check_two_unknown_roots.decides {a b x1 r1 fR x2 r2 fA x3 y3 yR yA al be ga n d : F} {P1 P2 P3 : Pt a b}
    (π1 : IsAff P1 x1 (yR * r1)) (π2 : IsAff P2 x2 (yA * r2)) (π3 : IsAff P3 x3 y3)
    (hR : yR ^ 2 = fR) (hA : yA ^ 2 = fA) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (ε : check_two_unknown_roots.prog.eval [x1, r1, fR, x2, r2, fA, x3, y3] = [al, be, ga, n, d])
    (hα : al ≠ 0) (hd : d ≠ 0) :
    P1 + P2 + P3 = 0 ↔ (n ^ 2 = fA * d ^ 2 ∧ yA = n / d ∧ yR = -(be * yA + ga) / al) := by
  simp [check_two_unknown_roots.prog, Slp.eval, Slp.runLines, Expr.eval] at ε
  obtain ⟨e1, e2, e3, e4, e5⟩ := ε
  rw [e1, e2, e3] at e4; rw [e2, e3] at e5
  have hn : n = al ^ 2 * fR - be ^ 2 * fA - ga ^ 2 := by rw [← e4]; ring
  have hd' : d = 2 * be * ga := by rw [← e5]; ring
  rw [three_points_two_roots π1 π2 π3 h12 h13 h23, e1, e2, e3, hn, hd', ← two_roots_iff hα (hd' ▸ hd)]
  simp [hR, hA]

end Formulas
end NistP
