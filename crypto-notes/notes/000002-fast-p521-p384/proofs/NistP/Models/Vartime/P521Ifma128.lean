import NistP.Models.Common.Chars
import NistP.Protocol.Vartime
import NistP.Models.Common.Words
import NistP.Formulas.Shipped.Odd31Frame
import NistP.Formulas.Shipped.DblTwoLaneScaled2m6s
import NistP.Formulas.Addition.MaddTwoLaneScaled9m3s
import NistP.Scalar.Comb
import NistP.Scalar.RecodeThm
import NistP.Spec.P521


/-!
# P-521, IFMA-128 design, variable time: the sum of a list of steps on field elements

Tables of 16 odd multiples of two points are made in two lanes over one denominator and made affine by one inversion.
An entry is `(6 x, 36 y)`.  Horner's rule runs without tests for exceptional cases on the state `[w, v, z, ρ, E]`, whose
addition gives minus the sum, so that the sign of the state alternates.  The method guesses carries and returns `Z = 0` if a
guess was wrong; the model has the values for right guesses.  When `Z ≠ 0` is the subject of `P521Ifma128Decides`; `P521Witnesses` has examples.
-/
set_option exponentiation.threshold 300

namespace NistP.Models.Vartime.P521Ifma128
open NistP.Formulas NistP.Vartime

section Model
variable {R : Type} [CommRing R] (inv : R → R) (p₀ p₁ : R × R) (g h : ℕ → R × R)

/-- The odd multiples of `(x, n / 2)`, over a denominator that has the factor `o`. -/
def lane (x n o : R) : List R :=
  let L := 3 * (x ^ 2 - 1)
  odd_31_frame.prog.eval [4 * x, n, 4 * L ^ 2 - 2 * (4 * x * n ^ 2), L * (8 * L ^ 2 - 6 * (4 * x * n ^ 2)) + 4 * (n ^ 2) ^ 2, 1, o]

/-- What a lane gives to the other; it does not depend on `o`. -/
def own (x n : R) : R := (lane x n 1).getD 34 0

def first : List R := lane p₀.1 (2 * p₀.2) (own p₁.1 (-(2 * p₁.2)))
def second : List R := lane p₁.1 (-(2 * p₁.2)) (own p₀.1 (2 * p₀.2))

def scale : R := inv ((first p₀ p₁).getD 32 0 * (first p₀ p₁).getD 33 0)

/-- Entry `i` of table `t`; `g` and `h` are the constant tables, which hold `(3 x, 18 y)`. -/
def entry : (t i : ℕ) → R × R
  | 0, i => (6 * (first p₀ p₁).getD (2 * i) 0 * scale inv p₀ p₁ ^ 2, 36 * (first p₀ p₁).getD (2 * i + 1) 0 * scale inv p₀ p₁ ^ 3)
  | 1, i => (6 * (second p₀ p₁).getD (2 * i) 0 * scale inv p₀ p₁ ^ 2,
      -(36 * (second p₀ p₁).getD (2 * i + 1) 0 * scale inv p₀ p₁ ^ 3))
  | 2, i => (2 * (g i).1, 2 * (g i).2)
  | _, i => (2 * (h i).1, 2 * (h i).2)

def signed (neg : Bool) (q : R × R) : R × R := (q.1, if neg then -q.2 else q.2)

/-- Minus the entry, as a state; `c` is `1 / 18`. -/
def start (c : R) (q : R × R) : List R := [-24 * (3 * c * q.1), 2 * (c * q.2), 2, 0, 12 * ((3 * c * q.1) ^ 2 - 1)]

def double (s : List R) : List R := (dbl_two_lane_scaled_2m6s.prog.eval s).take 5

def add (s : List R) (q : R × R) : List R := (madd_two_lane_scaled_9m3s.prog.eval (s.take 3 ++ [q.1, q.2])).take 5

/-- For `i = m - 1` down to `0`: double `gap i` times, add entry `i`; the bit says that the state is minus the sum so far. -/
def loop (gap : ℕ → ℕ) (q : ℕ → R × R) (neg : ℕ → Bool) : (m : ℕ) → List R × Bool → List R × Bool
  | 0, s => s
  | i + 1, s => loop gap q neg i (add (double^[gap i] s.1) (signed (neg i ^^ s.2) (q i)), !s.2)

def run (c : R) (q : ℕ → R × R) (steps : List PosStep) : R × R × R :=
  let neg := fun i => (steps.getD i default).neg
  let s := loop (stepGap steps) q neg (steps.length - 1)
    (start c (signed (neg (steps.length - 1)) (q (steps.length - 1))), true)
  let r := double^[(steps.getD 0 default).pos] s.1
  (-(3 * c) * r.getD 0 0, (if s.2 then 2 else -2) * r.getD 1 0, r.getD 2 0)

/-- The sum of the steps, Jacobian; `Z = 0` if inconclusive, as for no steps or more than 176.  Without a second point the
first takes its lane. -/
def coreSum (c : R) (two : Bool) (steps : List PosStep) : R × R × R :=
  if steps = [] ∨ 176 < steps.length then (0, 0, 0) else
  run c (fun i => entry inv p₀ (if two then p₁ else p₀) g h (steps.getD i default).table (steps.getD i default).index) steps

end Model

abbrev F := P521.F

def IsEntry (E : P521.Point) (q : F × F) : Prop := ∃ x y, IsAff E x y ∧ q = (6 * x, 36 * y)

def IsState (A : P521.Point) (s : List F) : Prop := ∃ w v z ρ E, s = [w, v, z, ρ, E] ∧ Rep.jacLanesL A w v z ρ E

private theorem two : (2 : F) ≠ 0 := P521.two_ne'
private theorem three : (3 : F) ≠ 0 := P521.three_ne'

theorem lane_ok {P : P521.Point} {x y o : F} (hP : IsAff P x y) (ho : o ≠ 0) :
    (∀ i < 16, Rep.jac ((2 * ((i : ℕ) : ℤ) + 1) • P) ((lane x (2 * y) o).getD (2 * i) 0) ((lane x (2 * y) o).getD (2 * i + 1) 0)
      ((lane x (2 * y) o).getD 32 0 * (lane x (2 * y) o).getD 33 0)) ∧
    (lane x (2 * y) o).getD 34 0 * o = (lane x (2 * y) o).getD 32 0 * (lane x (2 * y) o).getD 33 0 := by
  obtain ⟨t, ht⟩ := exists_inv' two
  have nz : ∀ j : ℤ, 0 < j ∧ j < 64 → j • P ≠ 0 := fun j h => P521.small_smul_ne hP.ne_zero h.1 (h.2.trans (by norm_num))
  unfold lane
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := odd_31_frame.shape (4 * x) (2 * y)
    (4 * (3 * (x ^ 2 - 1)) ^ 2 - 2 * (4 * x * (2 * y) ^ 2))
    (3 * (x ^ 2 - 1) * (8 * (3 * (x ^ 2 - 1)) ^ 2 - 6 * (4 * x * (2 * y) ^ 2)) + 4 * ((2 * y) ^ 2) ^ 2) 1 o
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, q⟩ := odd_31_frame.correct (L := 3 * (x ^ 2 - 1)) two three ht
    ⟨x, y, hP, one_ne_zero, by linear_combination (x * (2 * t + 1)) * ht, by ring,
      by linear_combination (-3 * x ^ 2 * (4 * t ^ 2 + 1) * (2 * t + 1)) * ht⟩ ho (by ring) (by ring) e
    (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
  simp only [e]
  refine ⟨fun i hi => ?_, q⟩
  interval_cases i
  · simpa using a0
  all_goals assumption

theorem own_eq (x n o : F) : (lane x n o).getD 34 0 = own x n := by
  unfold own lane
  simp only
  generalize 4 * x = a
  generalize 4 * (3 * (x ^ 2 - 1)) ^ 2 - _ = b
  generalize 3 * (x ^ 2 - 1) * _ + _ = c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := odd_31_frame.shape a n b c 1 o
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e'⟩ := odd_31_frame.shape a n b c 1 1
  rw [e, e']
  refine odd_31_frame.lines e ?_
  intros
  refine odd_31_frame.lines e' ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  clear e e'
  repeat (intro h; replace h := Eq.symm h; cases h.symm.trans (Eq.symm (by assumption)); clear h)
  intros
  rfl

private theorem unscale {E : P521.Point} {X Y s i : F} (h : Rep.jac E X Y s) (hi : i * s = 1) :
    IsEntry E (6 * X * i ^ 2, 36 * Y * i ^ 3) := by
  obtain ⟨x, y, a, -, rfl, rfl⟩ := h
  exact ⟨x, y, a, Prod.ext (by linear_combination 6 * x * (i * s + 1) * hi)
    (by linear_combination 36 * y * ((i * s) ^ 2 + i * s + 1) * hi)⟩

/-- The constant tables hold 128 odd multiples of `G` and 64 of `2 ^ 260 G`. -/
structure Constants (g h : ℕ → F × F) : Prop where
  g : ∀ i : ℕ, i < 128 → ∃ x y, IsAff ((2 * (i : ℤ) + 1) • P521.G) x y ∧ g i = (3 * x, 18 * y)
  h : ∀ i : ℕ, i < 64 → ∃ x y, IsAff ((2 * (i : ℤ) + 1) • (2 : ℤ) ^ 260 • P521.G) x y ∧ h i = (3 * x, 18 * y)

variable {inv : F → F} {p₀ p₁ : F × F} {g h : ℕ → F × F} {P₀ P₁ : P521.Point}

theorem entry_ok (hi : ∀ a ≠ 0, inv a * a = 1) (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : IsAff P₁ p₁.1 p₁.2) (hc : Constants g h)
    {t i : ℕ} (hl : i < [16, 16, 128, 64].getD t 0) :
    IsEntry ((2 * (i : ℤ) + 1) • tables 260 P₀ P₁ t) (entry inv p₀ p₁ g h t i) := by
  have n₁ : -(2 * p₁.2) = 2 * -p₁.2 := by ring
  have nz : ∀ {P : P521.Point} {x y : F}, IsAff P x y → own x (2 * y) ≠ 0 := fun hP => by
    obtain ⟨a, b⟩ := lane_ok hP one_ne_zero
    rw [own, ← mul_one (List.getD _ _ _), b]; exact (a 0 (by omega)).over.2
  obtain ⟨a, ea⟩ := lane_ok h₀ (nz h₁.neg)
  obtain ⟨b, eb⟩ := lane_ok h₁.neg (nz h₀)
  rw [own_eq] at ea eb
  rw [← eb, mul_comm (own _ _), ea] at b
  rw [← n₁] at a b
  have hs := hi _ (a 0 (by omega)).over.2
  match t, hl with
  | 0, hl => exact unscale (a i hl) hs
  | 1, hl =>
    obtain ⟨x, y, r, e⟩ := unscale (b i hl) hs
    refine ⟨x, -y, by have := r.neg; rwa [zsmul_neg', neg_zsmul, neg_neg] at this, ?_⟩
    simp only [Prod.mk.injEq, entry, second, scale, first] at e ⊢
    exact ⟨e.1, by rw [e.2]; ring⟩
  | 2, hl => obtain ⟨x, y, r, e⟩ := hc.g i hl; exact ⟨x, y, r, by simp only [entry, e]; exact Prod.ext (by ring) (by ring)⟩
  | 3, hl => obtain ⟨x, y, r, e⟩ := hc.h i hl; exact ⟨x, y, r, by simp only [entry, e]; exact Prod.ext (by ring) (by ring)⟩
  | _ + 4, hl => simp at hl

/-- A state with `z = 0`. -/
private def Zero (s : List F) : Prop := ∃ w v ρ E, s = [w, v, 0, ρ, E]

private theorem Zero.double {s : List F} (h : Zero s) (n : ℕ) : Zero (double^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨w, v, ρ, E, e⟩ := ih
    obtain ⟨_, _, z, _, _, _, e'⟩ := dbl_two_lane_scaled_2m6s.shape w v 0 ρ E
    obtain rfl : z = 0 := dbl_two_lane_scaled_2m6s.lines e' (by intros; subst_vars; ring)
    exact ⟨_, _, _, _, by rw [Function.iterate_succ_apply', e, P521Ifma128.double, e']; rfl⟩

private theorem Zero.add {s : List F} (h : Zero s) (q) : Zero (add s q) := by
  obtain ⟨w, v, ρ, E, rfl⟩ := h
  obtain ⟨_, _, z, _, _, _, e⟩ := madd_two_lane_scaled_9m3s.shape w v 0 q.1 q.2
  obtain rfl : z = 0 := madd_two_lane_scaled_9m3s.lines e (by intros; subst_vars; ring)
  exact ⟨_, _, _, _, congrArg (List.take 5) e⟩

private theorem Zero.loop {gap q neg} (m : ℕ) {s : List F × Bool} (h : Zero s.1) : Zero (loop gap q neg m s).1 := by
  induction m generalizing s with
  | zero => exact h
  | succ m ih => exact ih ((h.double _).add _)

theorem double_ok {A : P521.Point} {s : List F} (h : IsState A s) (n : ℕ) : IsState ((2 : ℤ) ^ n • A) (double^[n] s) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨w, v, z, ρ, E, e, x, y, r, hz, e₁, e₂, e₃⟩ := ih
    obtain ⟨t, ht⟩ := exists_inv' two
    obtain ⟨u, hu⟩ := exists_inv' three
    obtain rfl : t = 2⁻¹ := eq_inv_of_mul_eq_one_right ht
    obtain rfl : u = 3⁻¹ := eq_inv_of_mul_eq_one_right hu
    have := two
    have := three
    obtain ⟨w', v', z', ρ', E', _, e'⟩ := dbl_two_lane_scaled_2m6s.shape w v z ρ E
    obtain ⟨x', y', r', hz', f₁, f₂, f₃⟩ := dbl_two_lane_scaled_2m6s.correct two three ht hu
      (L := (3 * x ^ 2 - 3) * (z / 2) ^ 4)
      ⟨x, y, r, mul_ne_zero hz (inv_ne_zero two), by rw [e₁]; field_simp; ring, by field_simp; linear_combination -e₂,
        by rw [e₁]; field_simp; ring⟩
      (mul_left_cancel₀ (pow_ne_zero 2 two) (by field_simp; linear_combination -4 * e₃)) e'
      (P521.small_smul_ne r.ne_zero (by norm_num) (by norm_num))
    refine ⟨w', v', z', ρ', E', by rw [Function.iterate_succ_apply', e, double, e']; rfl, x', y',
      by rwa [pow_succ', mul_smul], left_ne_zero_of_mul hz', ?_, ?_, ?_⟩
    · field_simp at f₁; linear_combination -f₁
    · field_simp at f₂; linear_combination -f₂
    · rw [f₁] at f₃; field_simp at f₃; linear_combination -f₃

private theorem add_ok {A E : P521.Point} {s : List F} {q} (h : IsState A s) (hE : IsEntry E q) (neg : Bool) :
    Zero (add s (signed neg q)) ∨ IsState (-A - sgn neg • E) (add s (signed neg q)) := by
  obtain ⟨w, v, z, ρ, W, rfl, x, y, r, hz, e₁, e₂, -⟩ := h
  obtain ⟨a, b, r', rfl⟩ := hE
  obtain ⟨w', v', z', ρ', E', _, e⟩ := madd_two_lane_scaled_9m3s.shape w v z (6 * a) (if neg then -(36 * b) else 36 * b)
  have hT : Rep.aff (sgn neg • E) a (if neg then -b else b) := by
    cases neg
    · exact ⟨a, b, by simpa [sgn] using r', rfl, rfl⟩
    · exact ⟨a, -b, by simpa [sgn] using r'.neg, rfl, rfl⟩
  have hy : (if neg then -(36 * b) else 36 * b) = 36 * if neg then -b else b := by cases neg <;> simp
  by_cases ex : A = sgn neg • E ∨ A = -(sgn neg • E)
  · obtain rfl := madd_two_lane_scaled_9m3s.case1 two three ⟨x, y, r, hz, e₁, e₂⟩ hT rfl hy e ex
    exact .inl ⟨_, _, _, _, congrArg (List.take 5) e⟩
  · rw [not_or] at ex
    exact .inr ⟨_, _, _, _, _, congrArg (List.take 5) e,
      (madd_two_lane_scaled_9m3s.correct two three ⟨x, y, r, hz, e₁, e₂⟩ hT rfl hy e ex.1 ex.2).1⟩

theorem run_correct {c : F} (hc : 18 * c = 1) {T : ℕ → P521.Point} {steps : List PosStep} (hne : steps ≠ [])
    {q : ℕ → F × F} (hq : ∀ i < steps.length,
      IsEntry (sgn (steps.getD i default).neg • (steps.getD i default).operand T) (q i)) :
    let r := run c q steps
    r.2.2 ≠ 0 → Rep.jac (runSteps T steps) r.1 r.2.1 r.2.2 := by
  have hl := List.length_pos_iff.2 hne
  have key : ∀ m < steps.length, ∀ (s : List F × Bool) A, IsState (sgn s.2 • A) s.1 →
      let o := loop (stepGap steps) q (fun i => (steps.getD i default).neg) m s
      Zero o.1 ∨ IsState (sgn o.2 • hornerDown (stepGap steps) (fun i => (steps.getD i default).operand T) m A) o.1 := by
    intro m
    induction m with
    | zero => exact fun _ _ _ h => .inr h
    | succ m ih =>
      intro hm s A h
      rcases add_ok (double_ok h (stepGap steps m)) (hq m (by omega)) ((steps.getD m default).neg ^^ s.2) with z | o
      · exact .inl (Zero.loop m (s := (_, _)) z)
      · refine ih (by omega) (_, _) _ ?_
        convert o using 1
        cases (steps.getD m default).neg <;> cases s.2 <;> simp only [sgn, Bool.not_true, Bool.not_false, Bool.xor_false,
          Bool.xor_true, Bool.false_eq_true, ite_true, ite_false] <;> module
  intro r hz
  rcases key _ (Nat.sub_lt hl one_pos) (start c (signed (steps.getD (steps.length - 1) default).neg (q (steps.length - 1))), true)
    ((steps.getD (steps.length - 1) default).operand T) (by
      obtain ⟨x, y, a, e⟩ := hq _ (Nat.sub_lt hl one_pos)
      rw [e]
      revert a
      cases (steps.getD (steps.length - 1) default).neg <;> intro a
      · exact ⟨_, _, _, _, _, rfl, x, -y, by simpa [sgn] using a.neg, two, by simp only [signed]; linear_combination -24 * x * hc,
          by simp [signed]; linear_combination 8 * y * hc, by simp only [signed]; linear_combination -48 * x ^ 2 * (18 * c + 1) * hc⟩
      · exact ⟨_, _, _, _, _, rfl, x, y, by simpa [sgn] using a, two, by simp only [signed]; linear_combination -24 * x * hc,
          by simp [signed]; linear_combination 8 * y * hc, by simp only [signed]; linear_combination -48 * x ^ 2 * (18 * c + 1) * hc⟩)
    with z | o
  · obtain ⟨_, _, _, _, e⟩ := z.double (steps.getD 0 default).pos
    exact absurd (by simp only [r, run, e]; rfl) hz
  · obtain ⟨w, v, z, ρ, E, e, x, y, p, -, e₁, e₂, -⟩ := double_ok o (steps.getD 0 default).pos
    rw [smul_comm] at p
    simp only [r, run, e, List.getD_cons_zero, List.getD_cons_succ] at hz ⊢
    change IsAff (sgn _ • runSteps T steps) x y at p
    generalize Prod.snd (loop (R := F) _ _ _ _ _) = b at *
    have hX : -(3 * c) * w = x * z ^ 2 := by rw [e₁]; linear_combination x * z ^ 2 * hc
    cases b
    · exact ⟨x, y, by simpa [sgn] using p, hz, hX, by simp only [Bool.false_eq_true, ite_false]; linear_combination -e₂⟩
    · exact ⟨x, -y, by simpa [sgn] using p.neg, hz, hX, by simp only [ite_true]; linear_combination e₂⟩

/-- STATUS: P-521, IFMA-128 design, variable time: if the constant tables are right, then for a list of steps that
passes the check the field-level model gives `Z = 0` or Jacobian coordinates of the sum.  The model has the values of the
method where its guesses of carries are right. -/
theorem coreSum_correct {c : F} (h18 : 18 * c = 1) (hi : ∀ a ≠ 0, inv a * a = 1) {two : Bool}
    (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2) (hc : Constants g h) {steps : List PosStep}
    {ks : List ℤ} (hs : checkSteps [16, if two then 16 else 0, 128, 64] ks steps) :
    let r := coreSum inv p₀ p₁ g h c two steps
    SumResult 260 P₀ P₁ steps r.1 r.2.1 r.2.2 := by
  intro r hz
  by_cases hne : steps = [] ∨ 176 < steps.length
  · exact absurd (by simp only [r, coreSum, hne, ite_true]) hz
  simp only [r, coreSum, hne, ite_false] at hz ⊢
  replace hne : steps ≠ [] := fun e => hne (.inl e)
  obtain ⟨x, y, a, -, eX, eY⟩ := run_correct h18 (T := tables 260 P₀ P₁) hne (fun i hl => by
    have hmem : steps.getD i default ∈ steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    have b := ((runSteps_of_check hs hne (tables 260 P₀ P₁)).1 _ hmem).2
    generalize steps.getD i default = s at *
    have : IsEntry ((2 * (s.index : ℤ) + 1) • tables 260 P₀ P₁ s.table)
        (entry inv p₀ (if two then p₁ else p₀) g h s.table s.index) := by
      cases two
      · have := entry_ok hi h₀ h₀ hc (t := s.table) (i := s.index) (by
          rcases hs : s.table with _ | _ | _ | _ | _ <;> simp_all)
        rcases hs : s.table with _ | _ | _ | _ | _ <;> simp_all [tables]
      · exact entry_ok hi h₀ (h₁ rfl) hc b
    convert this using 1
    rw [PosStep.operand, PosStep.digit, smul_smul]
    cases s.neg <;> simp [sgn]) hz
  exact ⟨hne, by
    rwa [eX, eY, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz), mul_div_cancel_right₀ _ (pow_ne_zero 3 hz)]⟩

/-! ## The stored constant tables -/

open Isa NistP.Word NistP.Sched

asm_words tableWords "tables/P521Ifma128.S" "table"

/-- `n` entries of twenty words: for each digit of 52 bits that of `3 x`, then that of `18 y`. -/
def pairsOf (ws : List W) (n : Nat) : List (Int × Int) :=
  (rows 20 n ws).map fun r =>
    let c := fun o => sumTo (fun j => 2 ^ (52 * j) * (r.getD (2 * j + o) 0).toNat) 10
    ((c 0 : Nat), (c 1 : Nat))

def stored : List (List (Int × Int)) := [pairsOf tableWords 128, pairsOf (tableWords.drop 2560) 64]

def oddTables : List Table := [combTable 0 1 7, combTable 260 1 6]

/-- The inverses of 3 and 18. -/
def unscaled : Scale := ⟨(2 * params521.p + 1) / 3, 0, (params521.p * 11 + 1) / 18, 0⟩

theorem stored_check : areCombs params521 unscaled (params521.gx, params521.gy) oddTables stored = true := by
  decide +kernel

/-- Entry `i` of table `t` as field elements. -/
def pair (t i : ℕ) : F × F := (((stored.getD t []).getD i (0, 0)).1, ((stored.getD t []).getD i (0, 0)).2)

private theorem pair_ok {t i : ℕ} (ht : t < 2) (hi : i < 2 ^ (oddTables.getD t default).low.length) :
    ∃ x y, IsAff ((oddTables.getD t default).entry i • P521.G) x y ∧ pair t i = (3 * x, 18 * y) := by
  obtain ⟨h1, h2⟩ := areCombs_sound (C := P521) P521.G_isAff stored_check t ht
  rw [← h1] at hi
  refine ⟨_, _, h2 i _ (List.getElem?_eq_getElem hi), ?_⟩
  have e3 : (3 : F) * (unscaled.ax : ℤ) = 1 := by decide +kernel
  have e18 : (18 : F) * (unscaled.ay : ℤ) = 1 := by decide +kernel
  rw [pair, List.getD_eq_getElem?_getD (l := stored.getD t []), List.getElem?_eq_getElem hi, Option.getD_some]
  generalize (stored.getD t [])[i] = q
  refine Prod.ext ?_ ?_ <;> simp only [Scale.x, Scale.y, show unscaled.bx = 0 from rfl, show unscaled.by' = 0 from rfl] <;>
    push_cast
  · linear_combination -(q.1 : F) * e3
  · linear_combination -(q.2 : F) * e18

theorem constants : Constants (pair 0) (pair 1) where
  g i hi := by
    have e : ∀ i < 128, (oddTables.getD 0 default).entry i = 2 * (i : ℤ) + 1 := by decide +kernel
    rw [← e i hi]; exact pair_ok (by decide) hi
  h i hi := by
    have e : ∀ i < 64, (oddTables.getD 1 default).entry i = (2 * (i : ℤ) + 1) * 2 ^ 260 := by decide +kernel
    rw [← mul_smul, ← e i hi]; exact pair_ok (by decide) hi

/-- STATUS: P-521, IFMA-128 design, variable time: with the stored tables, the
field-level model gives `Z = 0` or Jacobian coordinates of the sum, for every list of steps that passes the check
(the values of the method where its guesses of carries are right). -/
theorem coreSum_shipped {c : F} (h18 : 18 * c = 1) (hi : ∀ a ≠ 0, inv a * a = 1) {two : Bool}
    (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [16, if two then 16 else 0, 128, 64] ks steps) :
    let r := coreSum inv p₀ p₁ (pair 0) (pair 1) c two steps
    SumResult 260 P₀ P₁ steps r.1 r.2.1 r.2.2 :=
  coreSum_correct h18 hi h₀ h₁ constants hs

end NistP.Models.Vartime.P521Ifma128
