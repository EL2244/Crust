import NistP.Protocol.Steps

/-!
# The sticky zero for formulas that turn the sign

The doubling and addition in tangent coordinates of the portable design return minus the result, and the last of a
run of doublings leaves out what only a doubling needs. The loop keeps a bit that says whether the
accumulator holds the sum or its negative, and negates the operands accordingly.
-/
namespace NistP.Vartime
open Finset

/-- Chains of consecutive doublings and an addition that give minus the result. `rel` is the state that doublings
need, `rel'` the weaker one that an addition needs. As for `StickyOps`, this is soundness only. -/
structure TurnOps (S Q A : Type*) [AddCommGroup A] where
  rel : S → A → Prop
  rel' : S → A → Prop
  relQ : Q → A → Prop
  zero : S → Prop
  /-- `d` doublings, none for `d = 0` -/
  dbls : ℕ → S → S
  add : S → Q → S
  neg : Q → Q
  neg_exact : ∀ {q T}, relQ q T → relQ (neg q) (-T)
  dbls_zero : ∀ {s} (d), zero s → zero (dbls d s)
  add_zero : ∀ {s} (q), zero s → zero (add s q)
  dbls_exact : ∀ {s P} (d), rel s P → ¬ zero (dbls d s) → rel' (dbls d s) ((-2 : ℤ) ^ d • P)
  add_exact : ∀ {s q P T}, rel' s P → relQ q T → ¬ zero (add s q) → rel (add s q) (-(P + T))

namespace TurnOps
variable {S Q A : Type*} [AddCommGroup A] (o : TurnOps S Q A)

/-- `P`, or `-P` if the bit is set. -/
def signed (flip : Bool) (P : A) : A := if flip then -P else P

theorem signed_dbls (flip : Bool) (d : ℕ) (P : A) :
    (-2 : ℤ) ^ d • signed flip P = signed (flip ^^ d % 2 == 1) ((2 : ℤ) ^ d • P) := by
  rcases Nat.even_or_odd d with h | h
  · cases flip <;> simp [signed, h.neg_pow, Nat.even_iff.1 h]
  · cases flip <;> simp [signed, h.neg_pow, Nat.odd_iff.1 h]

/-- Doublings, with the bit. -/
def dblsBit (d : ℕ) (s : S × Bool) : S × Bool := (o.dbls d s.1, s.2 ^^ d % 2 == 1)

/-- An addition, with the bit. -/
def addBit (s : S × Bool) (q : Q) : S × Bool := (o.add s.1 (if s.2 then o.neg q else q), !s.2)

theorem addBit_exact {s : S × Bool} {q : Q} {P T : A} (h : o.rel' s.1 (signed s.2 P))
    (hq : o.relQ q T) (hz : ¬ o.zero (o.addBit s q).1) :
    o.rel (o.addBit s q).1 (signed (o.addBit s q).2 (P + T)) := by
  obtain ⟨s, _ | _⟩ := s
  · exact o.add_exact h hq hz
  · have := o.add_exact h (o.neg_exact hq) hz
    simp only [signed, ite_true, ← neg_add, neg_neg] at this
    exact this

/-- The loop "for `i = m - 1` down to `0`: double `g i` times, add operand `i`". -/
def runDown (g : ℕ → ℕ) (q : ℕ → Q) : (m : ℕ) → S × Bool → S × Bool
  | 0, s => s
  | i + 1, s => runDown g q i (o.addBit (o.dblsBit (g i) s) (q i))

theorem runDown_exact (g : ℕ → ℕ) {q : ℕ → Q} {col : ℕ → A} (m : ℕ)
    (h : ∀ i < m, o.relQ (q i) (col i)) {s : S × Bool} (hz : ¬ o.zero (o.runDown g q m s).1) :
    ¬ o.zero s.1 ∧ ∀ P, o.rel s.1 (signed s.2 P) →
      o.rel (o.runDown g q m s).1 (signed (o.runDown g q m s).2 (hornerDown g col m P)) := by
  induction m generalizing s with
  | zero => exact ⟨hz, fun _ h => h⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (by omega)) hz
    have h3 : ¬ o.zero (o.dbls (g i) s.1) := fun e => h1 (o.add_zero _ e)
    refine ⟨fun e => h3 (o.dbls_zero _ e), fun P hP => h2 _ ?_⟩
    have h4 := o.dbls_exact (g i) hP h3
    rw [signed_dbls] at h4
    have h5 := h i (by omega)
    exact o.addBit_exact (s := o.dblsBit (g i) s) h4 h5 h1

/-- The loop over a list of steps, from an accumulator `s` that holds the operand of the last step. -/
def runSteps (steps : List PosStep) (q : ℕ → Q) (s : S) : S × Bool :=
  o.dblsBit (steps.getD 0 default).pos (o.runDown (stepGap steps) q (steps.length - 1) (s, false))

/-- STATUS: Let a non-empty list of steps pass the check, and let the loop run with formulas that turn
the sign, without tests for exceptional cases. If `Z ≠ 0` at the end, the accumulator stands for
`Σ k_t P_t`, or for its negative if the bit is set. -/
theorem runSteps_exact {sizes : List ℕ} {ks : List ℤ} {steps : List PosStep}
    (h : checkSteps sizes ks steps) (hne : steps ≠ []) (P : ℕ → A) {q : ℕ → Q} {s : S}
    (hq : ∀ i < steps.length - 1, o.relQ (q i) ((steps.getD i default).operand P))
    (hs : o.rel s ((steps.getD (steps.length - 1) default).operand P))
    (hz : ¬ o.zero (o.runSteps steps q s).1) :
    o.rel' (o.runSteps steps q s).1
      (signed (o.runSteps steps q s).2 (∑ t ∈ range ks.length, ks.getD t 0 • P t)) := by
  rw [← (runSteps_of_check h hne P).2]
  have h1 := (o.runDown_exact (stepGap steps) _ hq (s := (s, false))
    fun e => hz (o.dbls_zero _ e)).2 _ hs
  have h2 := o.dbls_exact _ h1 hz
  rwa [signed_dbls] at h2

/-- The group itself, with operations that turn the sign. -/
example : TurnOps A A A where
  rel := Eq
  rel' := Eq
  relQ := Eq
  zero _ := False
  dbls d s := (-2 : ℤ) ^ d • s
  add s q := -(s + q)
  neg q := -q
  neg_exact h := by rw [h]
  dbls_zero _ := id
  add_zero _ := id
  dbls_exact _ h _ := by rw [h]
  add_exact h h' _ := by rw [h, h']

end TurnOps

/-! ## Tangent coordinates

The state `(X, N, Z, L)` has `x = X / Z^2`, `y = N / (2 Z^3)` and `L = 3 X^2 + a Z^4`; an operand is
`(x, 2 y)`. -/
section Tangent
variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- Minus the double; the tangent is made only if asked for. -/
def tanDbl (tangent : Bool) (s : F × F × F × F) : F × F × F × F :=
  let (X, N, Z, L) := s
  let G := N * N
  let V := -X * G
  let X' := L * L + 2 * V
  let S := X' + V
  let N' := 2 * L * S + G * G
  (X', N', Z * N, if tangent then S * S + L * N' else L)

/-- Minus the sum with the affine point `(x, u / 2)`. -/
def tanAdd (s : F × F × F × F) (q : F × F) : F × F × F × F :=
  let (X, N, Z, _) := s
  let h := Z * Z * q.1 - X
  let r := Z * (Z * Z) * q.2 - N
  let V := -X * (h * h)
  let B := h * (h * h)
  let m := r / 2
  let X' := m * m + 2 * V - B
  let S := X' + V
  let N' := B * N + r * S
  (X', N', Z * h, S * (S - B) + m * N')

/-- `d` doublings, the last without the tangent. -/
def tanDbls : ℕ → F × F × F × F → F × F × F × F
  | 0, s => s
  | d + 1, s => tanDbl false ((tanDbl true)^[d] s)

/-- The state stands for `P`, and has its tangent if `t` is set. -/
def TanRel (t : Bool) (s : F × F × F × F) (P : Pt a b) : Prop :=
  ∃ x y, IsAff P x y ∧ s.1 = x * s.2.2.1 ^ 2 ∧ s.2.1 = 2 * y * s.2.2.1 ^ 3 ∧
    (t → s.2.2.2 = 3 * s.1 ^ 2 + a * s.2.2.1 ^ 4)

theorem tanDbl_exact (t : Bool) {s : F × F × F × F} {P : Pt a b} (h : TanRel true s P)
    (hz : (tanDbl t s).2.2.1 ≠ 0) : TanRel t (tanDbl t s) (-(P + P)) := by
  obtain ⟨X, N, Z, L⟩ := s
  obtain ⟨x, y, hP, hX, hN, hL⟩ := h
  simp only at hX hN hL
  obtain rfl := hL trivial
  subst hX hN
  have hy : 2 * y ≠ 0 := fun e => hz (by simp [tanDbl, e])
  obtain ⟨l, hl⟩ : ∃ l, l * (2 * y) = 3 * x ^ 2 + a := ⟨_, div_mul_cancel₀ _ hy⟩
  have ha : 3 * (x * Z ^ 2) ^ 2 + a * Z ^ 4 = l * (2 * y) * Z ^ 4 := by rw [hl]; ring
  refine ⟨_, _, (hP.double hy hl).neg, ?_, ?_, ?_⟩
  · simp only [tanDbl, ha]; ring
  · simp only [tanDbl, ha]; ring
  · rintro rfl; simp only [tanDbl, ite_true]; ring

omit [DecidableEq F] in
theorem tanDbl_iterate_zero (d : ℕ) {s : F × F × F × F} (h : s.2.2.1 = 0) :
    ((tanDbl true)^[d] s).2.2.1 = 0 := by
  induction d generalizing s with
  | zero => exact h
  | succ d ih => exact ih (by simp [tanDbl, h])

theorem tanDbl_iterate (d : ℕ) {s : F × F × F × F} {P : Pt a b} (h : TanRel true s P)
    (hz : ((tanDbl true)^[d] s).2.2.1 ≠ 0) :
    TanRel true ((tanDbl true)^[d] s) ((-2 : ℤ) ^ d • P) := by
  induction d generalizing s P with
  | zero => simpa using h
  | succ d ih =>
    have := ih (tanDbl_exact true h fun e => hz (tanDbl_iterate_zero d e)) hz
    rwa [show (-2 : ℤ) ^ d • -(P + P) = (-2 : ℤ) ^ (d + 1) • P by module] at this

theorem tanAdd_exact (h2 : (2 : F) ≠ 0) {s : F × F × F × F} {q : F × F} {P T : Pt a b}
    (h : TanRel false s P) (hq : IsAff T q.1 (q.2 / 2)) (hz : (tanAdd s q).2.2.1 ≠ 0) :
    TanRel true (tanAdd s q) (-(P + T)) := by
  obtain ⟨X, N, Z, L⟩ := s
  obtain ⟨x', u⟩ := q
  obtain ⟨x, y, hP, hX, hN, -⟩ := h
  simp only at hX hN hq
  subst hX hN
  have hx : x - x' ≠ 0 := fun e => hz (by simp only [tanAdd]; linear_combination -Z ^ 3 * e)
  obtain ⟨l, hl⟩ : ∃ l, l * (x - x') = y - u / 2 := ⟨_, div_mul_cancel₀ _ hx⟩
  have hu : u = 2 * (y - l * (x - x')) := by rw [hl]; field_simp; ring
  have ha : a = l * (2 * y - l * (x - x')) - (x ^ 2 + x * x' + x' ^ 2) := by
    apply mul_left_cancel₀ hx
    linear_combination hq.eqn - hP.eqn - (y + u / 2 - l * (x - x')) * hl
  have hm : (Z * (Z * Z) * u - 2 * y * Z ^ 3) / 2 = -l * (x - x') * Z ^ 3 := by
    rw [hu]; field_simp; ring
  refine ⟨_, _, (hP.add hq (sub_ne_zero.1 hx) hl).neg, ?_, ?_, fun _ => ?_⟩
  all_goals simp only [tanAdd, hm]
  · ring
  · rw [hu]; ring
  · rw [hu, ha]; ring

/-- STATUS: The doubling and the addition in tangent coordinates that turn the sign keep `Z = 0`, and a
result with `Z ≠ 0` is minus the double or minus the sum, on any curve `y^2 = x^3 + a x + b` over a
field with `2 ≠ 0`. -/
def tangentOps (a b : F) (h2 : (2 : F) ≠ 0) : TurnOps (F × F × F × F) (F × F) (Pt a b) where
  rel s P := TanRel true s P
  rel' s P := TanRel false s P
  relQ q T := IsAff T q.1 (q.2 / 2)
  zero s := s.2.2.1 = 0
  dbls := tanDbls
  add := tanAdd
  neg q := (q.1, -q.2)
  neg_exact h := by simpa [neg_div] using h.neg
  dbls_zero d h := by
    cases d with
    | zero => exact h
    | succ d => simp [tanDbls, tanDbl, tanDbl_iterate_zero d h]
  add_zero q h := by simp [tanAdd, h]
  dbls_exact := by
    intro s P d h hz
    cases d with
    | zero =>
      obtain ⟨x, y, h1, h2, h3, -⟩ := h
      exact ⟨x, y, by simpa using h1, h2, h3, nofun⟩
    | succ d =>
      have := tanDbl_exact false (tanDbl_iterate d h fun e => hz (by simp [tanDbls, tanDbl, e])) hz
      rwa [show -((-2 : ℤ) ^ d • P + (-2 : ℤ) ^ d • P) = (-2 : ℤ) ^ (d + 1) • P by module] at this
  add_exact h hq hz := tanAdd_exact h2 h hq hz

end Tangent
end NistP.Vartime
