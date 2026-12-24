import NistP.Spec.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The sticky zero

Sums of public multiples may use addition formulas that are wrong for some pairs of points, and
not test for these pairs on the way. It is enough that a wrong step makes a coordinate `Z` zero,
and that all later steps keep it zero: then `Z ≠ 0` at the end says that no step was wrong.
`Z = 0` says nothing, and a complete method decides.  That the zero stays is in Montgomery
(Math. Comp. 48, 1987, section 10.3.1) and in Izu and Takagi,
"Exceptional procedure attack on elliptic curve cryptosystems" (PKC 2003, section 2.3).
-/
namespace NistP.Vartime

section Abstract
variable {S A : Type*}

/-- A step of a program, as a relation `next` between states, that is meant to apply `f` to the
value that the state stands for. It keeps the mark `zero`, and it is right unless it sets it. -/
structure StickyStep (rel : S → A → Prop) (zero : S → Prop) (next : S → S → Prop) (f : A → A) :
    Prop where
  keeps : ∀ {s s'}, next s s' → zero s → zero s'
  exact : ∀ {s s' P}, next s s' → rel s P → ¬ zero s → ¬ zero s' → rel s' (f P)

/-- `s'` is reached from `s` by the steps of the list, in order. -/
def Runs : List ((S → S → Prop) × (A → A)) → S → S → Prop
  | [], s, s' => s = s'
  | st :: r, s, s' => ∃ t, st.1 s t ∧ Runs r t s'

/-- STATUS: (Sticky zero) Let every step keep the mark "`Z = 0`" and be right whenever it does not
set it. If the mark is not set at the end of a run, it was not set at the start and the final state
stands for the intended value. -/
theorem sticky_run {rel : S → A → Prop} {zero : S → Prop}
    {steps : List ((S → S → Prop) × (A → A))} (h : ∀ st ∈ steps, StickyStep rel zero st.1 st.2)
    {s s' : S} (hr : Runs steps s s') (hz : ¬ zero s') :
    ¬ zero s ∧ ∀ P, rel s P → rel s' (steps.foldl (fun a st => st.2 a) P) := by
  induction steps generalizing s with
  | nil => cases hr; exact ⟨hz, fun _ h => h⟩
  | cons st r ih =>
    obtain ⟨t, h1, h2⟩ := hr
    obtain ⟨ht, ih⟩ := ih (fun st hs => h st (by simp [hs])) h2
    have hs : ¬ zero s := fun h0 => ht ((h st (by simp)).keeps h1 h0)
    exact ⟨hs, fun P hP => ih _ ((h st (by simp)).exact h1 hP hs ht)⟩

/-- The usual way to show a step sticky: it is right outside a set of exceptional values, and
there it sets the mark. -/
theorem StickyStep.of_exceptions {rel : S → A → Prop} {zero : S → Prop} {next : S → S → Prop}
    {f : A → A} (exc : A → Prop) (keeps : ∀ {s s'}, next s s' → zero s → zero s')
    (right : ∀ {s s' P}, next s s' → rel s P → ¬ exc P → rel s' (f P))
    (marks : ∀ {s s' P}, next s s' → rel s P → exc P → zero s') : StickyStep rel zero next f :=
  ⟨keeps, fun h1 h2 _ h4 => right h1 h2 fun he => h4 (marks h1 h2 he)⟩

/-- STATUS: A fast method that may leave a question inconclusive, and is right when it decides,
followed by a complete method for what is left, is a complete method. -/
theorem fallback_eq {α β : Type*} (spec : α → β) (fast : α → Option β) (slow : α → β)
    (hfast : ∀ x y, fast x = some y → y = spec x) (hslow : ∀ x, slow x = spec x) (x : α) :
    (fast x).getD (slow x) = spec x := by
  cases h : fast x with
  | none => exact hslow x
  | some y => exact hfast x y h

end Abstract

/-- An accumulator with a doubling and the addition of an operand, both sticky. This is a contract of
soundness only: operations that always set `Z = 0` meet it. `jacAdd_z_eq_zero_iff` and
`jacDbl_z_eq_zero_iff` say when the textbook formulas set it. -/
structure StickyOps (S Q A : Type*) [AddCommGroup A] where
  /-- the accumulator stands for the point -/
  rel : S → A → Prop
  /-- the operand stands for the point -/
  relQ : Q → A → Prop
  /-- `Z = 0` -/
  zero : S → Prop
  dbl : S → S
  add : S → Q → S
  dbl_zero : ∀ {s}, zero s → zero (dbl s)
  add_zero : ∀ {s} (q), zero s → zero (add s q)
  dbl_exact : ∀ {s P}, rel s P → ¬ zero s → ¬ zero (dbl s) → rel (dbl s) (P + P)
  add_exact : ∀ {s q P T}, rel s P → relQ q T → ¬ zero s → ¬ zero (add s q) → rel (add s q) (P + T)

namespace StickyOps
variable {S Q A : Type*} [AddCommGroup A] (o : StickyOps S Q A)

theorem iterate_dbl (d : ℕ) {s : S} (hz : ¬ o.zero (o.dbl^[d] s)) :
    ¬ o.zero s ∧ ∀ P, o.rel s P → o.rel (o.dbl^[d] s) ((2 : ℤ) ^ d • P) := by
  induction d generalizing s with
  | zero => exact ⟨hz, fun P h => by simpa using h⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hz ⊢
    obtain ⟨h1, h2⟩ := ih hz
    have hs : ¬ o.zero s := fun h => h1 (o.dbl_zero h)
    refine ⟨hs, fun P hP => ?_⟩
    have : (2 : ℤ) ^ (d + 1) • P = (2 : ℤ) ^ d • (P + P) := by rw [pow_succ]; module
    exact this ▸ h2 _ (o.dbl_exact hP hs h1)

/-- One step of the loop: `d` doublings and one addition. -/
def step (s : S) (d : ℕ) (q : Q) : S := o.add (o.dbl^[d] s) q

theorem step_exact {s : S} {d : ℕ} {q : Q} (hz : ¬ o.zero (o.step s d q)) :
    ¬ o.zero s ∧ ∀ P T, o.rel s P → o.relQ q T → o.rel (o.step s d q) ((2 : ℤ) ^ d • P + T) := by
  have h0 : ¬ o.zero (o.dbl^[d] s) := fun h => hz (o.add_zero q h)
  obtain ⟨h1, h2⟩ := o.iterate_dbl d h0
  exact ⟨h1, fun P T hP hT => o.add_exact (h2 P hP) hT h0 hz⟩

/-- The loop over a list of (doublings, operand). -/
def run (s : S) (l : List (ℕ × Q)) : S := l.foldl (fun s st => o.step s st.1 st.2) s

/-- STATUS: A loop of doublings and additions without tests for exceptional cases: if `Z ≠ 0` at
the end, the accumulator stands for the value of the same loop in the group. -/
theorem run_exact {l : List (ℕ × Q)} {l' : List (ℕ × A)}
    (h : List.Forall₂ (fun a b => a.1 = b.1 ∧ o.relQ a.2 b.2) l l') {s : S}
    (hz : ¬ o.zero (o.run s l)) :
    ¬ o.zero s ∧ ∀ P, o.rel s P →
      o.rel (o.run s l) (l'.foldl (fun a st => (2 : ℤ) ^ st.1 • a + st.2) P) := by
  induction h generalizing s with
  | nil => exact ⟨hz, fun _ h => h⟩
  | cons hab _ ih =>
    obtain ⟨h1, h2⟩ := ih (s := o.step s _ _) hz
    obtain ⟨h3, h4⟩ := o.step_exact h1
    exact ⟨h3, fun P hP => h2 _ (hab.1 ▸ h4 P _ hP hab.2)⟩

end StickyOps

/-- STATUS: (The end of a verification) A sum that should be `0` ends with the addition of a point
`T` and `d` doublings. If no element but `0` doubles to `0`, the sum is `0` exactly if the
accumulator before that addition is `-T`. So the addition is replaced by a comparison, and nothing
is accepted on the strength of `Z = 0`. -/
theorem ending_iff {A : Type*} [AddCommGroup A] (h2 : ∀ P : A, P + P = 0 → P = 0) (acc T : A)
    (d : ℕ) : (2 : ℤ) ^ d • (acc + T) = 0 ↔ acc = -T := by
  rw [← add_eq_zero_iff_eq_neg]
  generalize acc + T = X
  refine ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih (h2 _ _)
    rw [← h, pow_succ]; module

/-! ## Jacobian coordinates with affine operands -/
section Jacobian
variable {F : Type*} [Field F] [DecidableEq F] (a b : F)

/-- The textbook doubling in Jacobian coordinates. -/
def jacDbl (s : F × F × F) : F × F × F :=
  let (X, Y, Z) := s
  let M := 3 * X ^ 2 + a * Z ^ 4
  let S := 4 * X * Y ^ 2
  let X₃ := M ^ 2 - 2 * S
  (X₃, M * (S - X₃) - 8 * Y ^ 4, 2 * Y * Z)

/-- The textbook mixed addition. -/
def jacAdd (s : F × F × F) (q : F × F) : F × F × F :=
  let (X, Y, Z) := s
  let H := q.1 * Z ^ 2 - X
  let r := q.2 * Z ^ 3 - Y
  let X₃ := r ^ 2 - H ^ 3 - 2 * X * H ^ 2
  (X₃, r * (X * H ^ 2 - X₃) - Y * H ^ 3, Z * H)

/-- STATUS: Jacobian doubling and mixed addition on any curve `y^2 = x^3 + a x + b` over any field
are sticky: they keep `Z = 0`, and a result with `Z ≠ 0` is the right point. -/
def jacobianOps : StickyOps (F × F × F) (F × F) (Pt a b) where
  rel s P := IsAff P (s.1 / s.2.2 ^ 2) (s.2.1 / s.2.2 ^ 3)
  relQ q T := IsAff T q.1 q.2
  zero s := s.2.2 = 0
  dbl := jacDbl a
  add := jacAdd
  dbl_zero := by rintro ⟨X, Y, Z⟩ (h : Z = 0); simp [jacDbl, h]
  add_zero := by rintro ⟨X, Y, Z⟩ q (h : Z = 0); simp [jacAdd, h]
  dbl_exact := by
    rintro ⟨X, Y, Z⟩ P hP (hZ : Z ≠ 0) (h : 2 * Y * Z ≠ 0)
    have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
    have hY : Y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    have := IsAff.double (l := (3 * X ^ 2 + a * Z ^ 4) / (2 * Y * Z)) hP
      (by simp [h2, hY, hZ]) (by field_simp)
    convert this using 1 <;> simp only [jacDbl] <;> field_simp <;> ring
  add_exact := by
    rintro ⟨X, Y, Z⟩ ⟨x, y⟩ P T hP hT (hZ : Z ≠ 0) (h : Z * (x * Z ^ 2 - X) ≠ 0)
    obtain ⟨H, rfl⟩ : ∃ H, X = x * Z ^ 2 - H := ⟨x * Z ^ 2 - X, by ring⟩
    simp only [jacAdd, sub_sub_cancel] at h hP hT ⊢
    have hH : H ≠ 0 := right_ne_zero_of_mul h
    have hx : (x * Z ^ 2 - H) / Z ^ 2 ≠ x := by
      rw [Ne, div_eq_iff (pow_ne_zero 2 hZ), sub_eq_self]; exact hH
    have := IsAff.add (l := (y * Z ^ 3 - Y) / (Z * H)) hP hT hx (by field_simp; ring)
    convert this using 1 <;> field_simp <;> ring

variable {a b}

omit [DecidableEq F] in
/-- STATUS: The projective comparison at the end of a verification: for an accumulator
`(X, Y, Z)`, `Z ≠ 0`, that stands for `P` and an affine `T = (x, y)`, `P = -T` exactly if
`X = x Z^2` and `Y = -y Z^3`. -/
theorem jacobian_eq_neg_iff {P T : Pt a b} {X Y Z x y : F} (hZ : Z ≠ 0)
    (hP : IsAff P (X / Z ^ 2) (Y / Z ^ 3)) (hT : IsAff T x y) :
    P = -T ↔ X = x * Z ^ 2 ∧ Y = -y * Z ^ 3 := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2⟩ := hP.unique hT.neg
    exact ⟨by rw [← h1]; field_simp, by rw [← h2]; field_simp⟩
  · rintro ⟨rfl, rfl⟩
    have e1 : x * Z ^ 2 / Z ^ 2 = x := by field_simp
    have e2 : -y * Z ^ 3 / Z ^ 3 = -y := by field_simp
    rw [e1, e2] at hP
    exact hP.point_eq hT.neg

omit [DecidableEq F] in
/-- STATUS: The projective comparison with a target: `P = T` exactly if `X = x Z^2` and
`Y = y Z^3`, for `Z ≠ 0`. -/
theorem jacobian_eq_iff {P T : Pt a b} {X Y Z x y : F} (hZ : Z ≠ 0)
    (hP : IsAff P (X / Z ^ 2) (Y / Z ^ 3)) (hT : IsAff T x y) :
    P = T ↔ X = x * Z ^ 2 ∧ Y = y * Z ^ 3 := by
  simpa using jacobian_eq_neg_iff hZ hP hT.neg

omit [DecidableEq F] in
/-- STATUS: Adding a point to itself by the mixed addition gives zeros. -/
theorem jacAdd_self (x y : F) : jacAdd (x, y, 1) (x, y) = (0, 0, 0) := by simp [jacAdd]

omit [DecidableEq F] in
/-- STATUS: From an accumulator with `Z ≠ 0` that stands for `P`, the mixed addition of `T` gives `Z = 0`
exactly if `P = T` or `P = -T`. -/
theorem jacAdd_z_eq_zero_iff {P T : Pt a b} {X Y Z x y : F} (hZ : Z ≠ 0)
    (hP : IsAff P (X / Z ^ 2) (Y / Z ^ 3)) (hT : IsAff T x y) :
    (jacAdd (X, Y, Z) (x, y)).2.2 = 0 ↔ P = T ∨ P = -T := by
  rw [← hP.x_eq_iff hT, div_eq_iff (pow_ne_zero 2 hZ), eq_comm (a := X), ← sub_eq_zero (b := X)]
  simp [jacAdd, hZ]

/-- STATUS: From an accumulator with `Z ≠ 0` that stands for `P`, the doubling gives `Z = 0` exactly if
`P + P` is the point at infinity. -/
theorem jacDbl_z_eq_zero_iff {P : Pt a b} {X Y Z : F} (hZ : Z ≠ 0)
    (hP : IsAff P (X / Z ^ 2) (Y / Z ^ 3)) : (jacDbl a (X, Y, Z)).2.2 = 0 ↔ P + P = 0 := by
  rw [hP.add_self_eq_zero_iff]
  simp [jacDbl, hZ]

/-- STATUS: (Negative) `Z = 0` does not mean that the sum is the point at infinity: for a point with
`2 y ≠ 0` the mixed addition to itself gives `Z = 0`, while `P + P` is finite. -/
theorem jacAdd_self_finite {P : Pt a b} {x y : F} (hP : IsAff P x y) (hy : 2 * y ≠ 0) :
    (jacAdd (x, y, 1) (x, y)).2.2 = 0 ∧ P + P ≠ 0 :=
  ⟨by rw [jacAdd_self], fun h => hy (hP.add_self_eq_zero_iff.1 h)⟩

/-- STATUS: (Columns) Affine sums that share one inversion (Montgomery's trick): if `e` times the product of all
differences of `x` is `1`, no pair is exceptional, and each sum is given by the chord rule with
the inverse that is taken out of `e`. -/
theorem shared_inversion_sums {ι : Type*} [DecidableEq ι] (s : Finset ι) {P Q : ι → Pt a b}
    {x₁ y₁ x₂ y₂ : ι → F} (hP : ∀ i ∈ s, IsAff (P i) (x₁ i) (y₁ i))
    (hQ : ∀ i ∈ s, IsAff (Q i) (x₂ i) (y₂ i)) {e : F} (he : e * ∏ i ∈ s, (x₁ i - x₂ i) = 1)
    {i : ι} (hi : i ∈ s) :
    let l := (y₁ i - y₂ i) * (e * ∏ j ∈ s.erase i, (x₁ j - x₂ j))
    IsAff (P i + Q i) (l ^ 2 - x₁ i - x₂ i) (l * (x₁ i - (l ^ 2 - x₁ i - x₂ i)) - y₁ i) := by
  intro l
  rw [← Finset.mul_prod_erase _ _ hi] at he
  refine (hP i hi).add (hQ i hi) (fun h => ?_) ?_
  · simp [h] at he
  · simp only [l]; linear_combination (y₁ i - y₂ i) * he

end Jacobian

/-- A run on `y^2 = x^3 + 2 x + 3` over `ℚ` from `P = (3, 6)`: `2 P + P` ends with `Z ≠ 0`, while
`P + P` by the addition ends with `Z = 0` and stays there. -/
example : ((jacobianOps (2 : ℚ) 3).run (3, 6, 1) [(1, (3, 6))]).2.2 ≠ 0 ∧
    ((jacobianOps (2 : ℚ) 3).run (3, 6, 1) [(0, (3, 6)), (2, (3, -6))]).2.2 = 0 := by
  simp only [StickyOps.run, StickyOps.step, jacobianOps, jacDbl, jacAdd, List.foldl,
    Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  norm_num

end NistP.Vartime
