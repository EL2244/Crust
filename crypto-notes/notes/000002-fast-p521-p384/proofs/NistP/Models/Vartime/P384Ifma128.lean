import NistP.Protocol.Vartime
import NistP.Models.Common.Chars
import NistP.Models.Common.Frame
import NistP.Models.Common.Words
import NistP.Formulas.Shipped.Odd63Scaled
import NistP.Formulas.Shipped.MaddSixUnlagged
import NistP.Formulas.Doubling.DblSix2m6s
import NistP.Scalar.Comb

/-!
# P-384, IFMA on two lanes, variable time: the sum of a list of steps on field elements

Tables of 32 odd multiples of one or two points over a common denominator `f`, constant tables brought to it, and
Horner's rule without tests for exceptional cases. An entry is `(6 x f^2, 36 y f^3)`. The state `[m, v, z, A, W]` is
that of the doubling by six squares, whose denominator lags by a factor 2 at each doubling; `z` is multiplied by
`2 ^ n` before `n` doublings to make up for it (the method does this in several parts). The model describes the method for
positions below `2 ^ 16`.
-/
namespace NistP.Models.Vartime.P384Ifma128
open NistP.Formulas NistP.Vartime

section Model
variable {R : Type} [CommRing R] (two : Bool) (p₀ p₁ : R × R) (g h : ℕ → R × R)

/-- `[ye₁, xe₁, .., ye₆₃, xe₆₃, F]` from a point over the denominator `E`; the entries are over `E F`. -/
def table (x y E : R) : List R := odd_63_scaled.prog.eval [x, 6 * (x ^ 2 - E ^ 4), 2 * y]

def entryOf (T : List R) (i : ℕ) : R × R := (T.getD (2 * i + 1) 0, T.getD (2 * i) 0)

def rescale (l : R) (q : R × R) : R × R := (q.1 * l ^ 2, q.2 * l ^ 3)

def first : List R := table p₀.1 p₀.2 1

def second : List R :=
  let f := (first p₀).getD 64 0
  table (p₁.1 * f ^ 2) (p₁.2 * f ^ 3) f

def frame : R := if two then (first p₀).getD 64 0 * (second p₀ p₁).getD 64 0 else (first p₀).getD 64 0

/-- Entry `i` of table `t`; `g` and `h` are the constant tables of affine points. -/
def entry : (t i : ℕ) → R × R
  | 0, i => if two then rescale ((second p₀ p₁).getD 64 0) (entryOf (first p₀) i) else entryOf (first p₀) i
  | 1, i => entryOf (second p₀ p₁) i
  | 2, i => (6 * frame two p₀ p₁ ^ 2 * (g i).1, 36 * frame two p₀ p₁ ^ 3 * (g i).2)
  | _, i => (6 * frame two p₀ p₁ ^ 2 * (h i).1, 36 * frame two p₀ p₁ ^ 3 * (h i).2)

/-- Minus the entry `q`, as a state. -/
def start (q : R × R) (f : R) : List R := [18 * q.1, 24 * q.2, 6, 0, 432 * q.1 ^ 2 - 15552 * f ^ 4]

/-- `n` doublings, each of which negates. -/
def doublings (n : ℕ) (s : List R) : List R := dbl_six_2m6s.prog.eval^[n] (s.modify 2 (· * 2 ^ n))

/-- The state minus the entry `q`, or plus it. -/
def add (s : List R) (q : R × R) (neg : Bool) : List R :=
  madd_six_unlagged.prog.eval (s.take 3 ++ [q.1, if neg then -q.2 else q.2])

/-- For `i = m - 1` down to `0`: double `gap i` times, add entry `i`. -/
def loop (gap : ℕ → ℕ) (q : ℕ → R × R) (neg : ℕ → Bool) : (m : ℕ) → List R → List R
  | 0, s => s
  | i + 1, s => loop gap q neg i (add (doublings (gap i) s) (q i) (neg i))

/-- The sign of a step, and the parity of its position. -/
def parity (s : PosStep) : Bool := s.neg ^^ s.pos % 2 == 1

/-- The sum of the steps from the entries `q` over `f`. The highest entry is taken as it is, so that the last state is
minus the sum, or the sum if `flip` is set. -/
def run (third quarter f : R) (q : ℕ → R × R) (steps : List PosStep) : R × R × R :=
  let flip := parity (steps.getD (steps.length - 1) default)
  let s := doublings (steps.getD 0 default).pos (loop (stepGap steps) q
    (fun i => parity (steps.getD i default) ^^ flip) (steps.length - 1) (start (q (steps.length - 1)) f))
  (third * s.getD 0 0, (if flip then -quarter else quarter) * s.getD 1 0, f * s.getD 2 0)

/-- The sum of the steps, Jacobian; `Z = 0` if inconclusive, as for no steps or more than 120. -/
def coreSum (third quarter : R) (steps : List PosStep) : R × R × R :=
  if steps = [] ∨ 120 < steps.length then (0, 0, 0) else
  run third quarter (frame two p₀ p₁)
    (fun i => entry two p₀ p₁ g h (steps.getD i default).table (steps.getD i default).index) steps

end Model

/-- The pair is an entry for `E` over `f`. -/
def IsEntry (E : P384.Point) (q : P384.F × P384.F) (f : P384.F) : Prop := Rep.jac E (6 * q.1) (6 * q.2) (6 * f)

/-- The list is a state for `A` without lag. -/
def IsState (A : P384.Point) (s : List P384.F) (f : P384.F) : Prop :=
  ∃ m v z a W, s = [m, v, z, a, W] ∧ Rep.jacSix A m v z f a W

private theorem six_ne : (6 : P384.F) ≠ 0 := num_ne two_ne384 three_ne384 1 1 (by norm_num)

theorem table_ok {P : P384.Point} {x y E : P384.F} (hP : Rep.jac P x y E) (i : ℕ) (hi : i < 32) :
    IsEntry ((2 * (i : ℤ) + 1) • P) (entryOf (table x y E) i) (E * (table x y E).getD 64 0) := by
  have hE := hP.over.2
  have nz : ∀ j : ℤ, 0 < j ∧ j < 64 → j • frameHom hE P ≠ 0 := fun j h e =>
    P384.small_smul_ne hP.over.1.ne_zero h.1 (h.2.trans (by norm_num))
      ((frameHom_eq_zero hE).1 (by rwa [map_zsmul]))
  obtain ⟨x', y', a, rfl, rfl⟩ := aff_frameHom hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ :=
    odd_63_scaled.shape x (6 * (x ^ 2 - E ^ 4)) (2 * y)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ :=
    odd_63_scaled.correct two_ne384 three_ne384 ⟨x, y, a, rfl, rfl⟩ (by ring) e rfl
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
  rw [IsEntry, show 6 * (E * (table x y E).getD 64 0) = 6 * (table x y E).getD 64 0 * E by ring,
    ← jac_frameHom_iff hE, map_zsmul, table, e]
  interval_cases i
  · simpa [entryOf] using a0
  all_goals assumption

variable {two : Bool} {p₀ p₁ : P384.F × P384.F} {g h : ℕ → P384.F × P384.F} {P₀ P₁ : P384.Point}

/-- The constant tables hold 256 odd multiples of `G` and 128 of `2 ^ 192 G`. -/
structure Constants (g h : ℕ → P384.F × P384.F) : Prop where
  g : ∀ i : ℕ, i < 256 → IsAff ((2 * (i : ℤ) + 1) • P384.G) (g i).1 (g i).2
  h : ∀ i : ℕ, i < 128 → IsAff ((2 * (i : ℤ) + 1) • (2 : ℤ) ^ 192 • P384.G) (h i).1 (h i).2

private theorem rescale_ok {E : P384.Point} {q : P384.F × P384.F} {f l : P384.F} (h : IsEntry E q f) (hl : f * l ≠ 0) :
    IsEntry E (rescale l q) (f * l) := by
  obtain ⟨x, y, r, -, ex, ey⟩ := h
  exact ⟨x, y, r, mul_ne_zero six_ne hl, by simp only [rescale]; linear_combination l ^ 2 * ex,
    by simp only [rescale]; linear_combination l ^ 3 * ey⟩

theorem entry_ok (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2) (hc : Constants g h) {t i : ℕ}
    (hi : i < [32, if two then 32 else 0, 256, 128].getD t 0) :
    IsEntry ((2 * (i : ℤ) + 1) • tables 192 P₀ P₁ t) (entry two p₀ p₁ g h t i) (frame two p₀ p₁) := by
  have a := table_ok (P := P₀) (x := p₀.1) (y := p₀.2) (E := 1) ⟨_, _, h₀, one_ne_zero, by ring, by ring⟩
  simp only [one_mul] at a
  have fa : (first p₀).getD 64 0 ≠ 0 := right_ne_zero_of_mul (a 0 (by omega)).over.2
  have b := fun ht => table_ok (P := P₁) ⟨_, _, h₁ ht, fa, rfl, rfl⟩
  have hf : frame two p₀ p₁ ≠ 0 := by
    unfold frame; split
    · exact right_ne_zero_of_mul (b ‹_› 0 (by omega)).over.2
    · exact fa
  match t, hi with
  | 0, hi =>
    cases two
    · exact a i hi
    · exact rescale_ok (a i hi) hf
  | 1, hi =>
    cases two
    · simp at hi
    · exact b rfl i hi
  | 2, hi => exact ⟨_, _, hc.g i hi, mul_ne_zero six_ne hf, by simp only [entry]; ring, by simp only [entry]; ring⟩
  | 3, hi => exact ⟨_, _, hc.h i hi, mul_ne_zero six_ne hf, by simp only [entry]; ring, by simp only [entry]; ring⟩
  | _ + 4, hi => simp at hi

private theorem iterate_zero {m v a W : P384.F} (n : ℕ) :
    ∃ m' v' a' W', dbl_six_2m6s.prog.eval^[n] [m, v, 0, a, W] = [m', v', 0, a', W'] := by
  induction n with
  | zero => exact ⟨_, _, _, _, rfl⟩
  | succ n ih =>
    obtain ⟨m', v', a', W', e⟩ := ih
    obtain ⟨_, _, z, _, _, e'⟩ := dbl_six_2m6s.shape m' v' 0 a' W'
    obtain rfl : z = 0 := dbl_six_2m6s.lines e' (by intros; subst_vars; ring)
    exact ⟨_, _, _, _, by rw [Function.iterate_succ_apply', e, e']⟩

private theorem iterate_ok {A : P384.Point} {m v z c a W : P384.F} (h : Rep.jacSix A m v z c a W) (n : ℕ) :
    ∃ m' v' z' a' W', dbl_six_2m6s.prog.eval^[n] [m, v, z, a, W] = [m', v', z', a', W'] ∧
      Rep.jacSix ((-2 : ℤ) ^ n • A) m' v' z' (2 ^ n * c) a' W' := by
  induction n with
  | zero => exact ⟨_, _, _, _, _, rfl, by simpa using h⟩
  | succ n ih =>
    obtain ⟨m', v', z', a', W', e, r⟩ := ih
    obtain ⟨_, _, _, _, _, e'⟩ := dbl_six_2m6s.shape m' v' z' a' W'
    refine ⟨_, _, _, _, _, by rw [Function.iterate_succ_apply', e, e'], ?_⟩
    rw [pow_succ', mul_smul, pow_succ', mul_assoc]
    exact dbl_six_2m6s.correct two_ne384 three_ne384 r e'
      (P384.small_smul_ne r.choose_spec.choose_spec.1.ne_zero (by norm_num) (by norm_num))

theorem doublings_ok {A : P384.Point} {s : List P384.F} {f : P384.F} (h : IsState A s f) (n : ℕ) :
    IsState ((-2 : ℤ) ^ n • A) (doublings n s) f := by
  obtain ⟨m, v, z, a, W, rfl, x, y, r, hz, hf, e₁, e₂, e₃⟩ := h
  have h2 : (2 : P384.F) ^ n ≠ 0 := pow_ne_zero n two_ne384
  have e : 2 * (f / 2 ^ n) * (z * 2 ^ n) = 2 * f * z := by field_simp
  have := iterate_ok (c := f / 2 ^ n) ⟨x, y, r, mul_ne_zero hz h2, div_ne_zero hf h2, by rw [e]; exact e₁,
    by rw [e]; exact e₂, by rw [e]; exact e₃⟩ n
  rwa [mul_div_cancel₀ _ h2] at this

/-- A state with `z = 0`. -/
private def Zero (s : List P384.F) : Prop := ∃ m v a W, s = [m, v, 0, a, W]

private theorem Zero.doublings {s : List P384.F} (h : Zero s) (n : ℕ) : Zero (doublings n s) := by
  obtain ⟨m, v, a, W, rfl⟩ := h
  simpa [P384Ifma128.doublings, Zero] using iterate_zero n

private theorem Zero.add {s : List P384.F} (h : Zero s) (q neg) : Zero (add s q neg) := by
  obtain ⟨m, v, a, W, rfl⟩ := h
  obtain ⟨_, _, z, _, _, e⟩ := madd_six_unlagged.shape m v 0 q.1 (if neg then -q.2 else q.2)
  obtain rfl : z = 0 := madd_six_unlagged.lines e (by intros; subst_vars; ring)
  exact ⟨_, _, _, _, e⟩

private theorem Zero.loop {gap q neg} (m : ℕ) {s : List P384.F} (h : Zero s) : Zero (loop gap q neg m s) := by
  induction m generalizing s with
  | zero => exact h
  | succ m ih => exact ih ((h.doublings _).add _ _)

private theorem add_ok {A E : P384.Point} {s : List P384.F} {f : P384.F} {q} (h : IsState A s f) (hE : IsEntry E q f)
    (neg : Bool) : Zero (add s q neg) ∨ IsState (A - sgn neg • E) (add s q neg) f := by
  obtain ⟨m, v, z, a, W, rfl, x, y, r, hz, hf, e₁, e₂, -⟩ := h
  obtain ⟨third, ht⟩ := exists_inv' three_ne384
  obtain ⟨m', v', z', a', W', e⟩ := madd_six_unlagged.shape m v z q.1 (if neg then -q.2 else q.2)
  have hA : Rep.jac A (4 * m * third) (-(2 * v)) (2 * f * z) :=
    ⟨x, y, r, mul_ne_zero (mul_ne_zero two_ne384 hf) hz,
      by linear_combination third * e₁ + x * (2 * f * z) ^ 2 * ht, by linear_combination -e₂⟩
  have hT : Rep.jac (-(sgn neg • E)) (6 * q.1) (-(6 * if neg then -q.2 else q.2)) (6 * f) := by
    obtain ⟨x', y', r', hZ, ex, ey⟩ := hE
    cases neg
    · exact ⟨x', -y', by simpa [sgn] using r'.neg, hZ, ex, by simp [ey]⟩
    · exact ⟨x', y', by simpa [sgn] using r', hZ, ex, by simp [ey]⟩
  by_cases ex : A = -(sgn neg • E) ∨ A = - -(sgn neg • E)
  · obtain rfl := madd_six_unlagged.case1 two_ne384 three_ne384 ht hA hT hf hz e ex
    exact .inl ⟨_, _, _, _, e⟩
  · rw [not_or] at ex
    exact .inr ⟨_, _, _, _, _, e, sub_eq_add_neg A _ ▸
      madd_six_unlagged.correct two_ne384 three_ne384 ht hA hT hf hz e ex.1 ex.2⟩

private theorem rising_le : ∀ {l : List PosStep}, rising l → ∀ i, i + 1 < l.length →
    (l.getD i default).pos ≤ (l.getD (i + 1) default).pos
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: r, h, i, hi => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact rising_le h.2 i (by simpa using hi)

private theorem sgn_odd (p d : ℕ) : (-2 : ℤ) ^ d * sgn ((p + d) % 2 == 1) = sgn (p % 2 == 1) * 2 ^ d := by
  rcases Nat.even_or_odd d with h | h <;> rcases Nat.mod_two_eq_zero_or_one p with h' | h'
  · simp [sgn, h.neg_pow, Nat.add_mod, Nat.even_iff.1 h, h']
  · simp [sgn, h.neg_pow, Nat.add_mod, Nat.even_iff.1 h, h']
  · simp [sgn, h.neg_pow, Nat.add_mod, Nat.odd_iff.1 h, h']
  · simp [sgn, h.neg_pow, Nat.add_mod, Nat.odd_iff.1 h, h']

private theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

private theorem step_sign {G : Type} [AddCommGroup G] {a b c d u : ℤ} (e : a * b = c * d) (e' : u * u = 1) (f : ℤ)
    (A E : G) : -(f * c) • (d • A + E) = a • -(f * b) • A - (u * c * f) • u • E := by
  linear_combination (norm := module) (f * e) • A + (f * c * e') • E

theorem run_correct {third quarter f : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1) {T : ℕ → P384.Point}
    {steps : List PosStep} (hr : rising steps) (hne : steps ≠ []) {q : ℕ → P384.F × P384.F}
    (hq : ∀ i < steps.length, IsEntry (sgn (steps.getD i default).neg • (steps.getD i default).operand T) (q i) f) :
    let r := run third quarter f q steps
    r.2.2 ≠ 0 → Rep.jac (runSteps T steps) r.1 r.2.1 r.2.2 := by
  have hl := List.length_pos_iff.2 hne
  set flip := parity (steps.getD (steps.length - 1) default) with hflip
  have key : ∀ m < steps.length, ∀ s A, IsState (-(sgn flip * sgn ((steps.getD m default).pos % 2 == 1)) • A) s f →
      Zero (loop (stepGap steps) q (fun i => parity (steps.getD i default) ^^ flip) m s) ∨
      IsState (-(sgn flip * sgn ((steps.getD 0 default).pos % 2 == 1)) •
        hornerDown (stepGap steps) (fun i => (steps.getD i default).operand T) m A)
        (loop (stepGap steps) q (fun i => parity (steps.getD i default) ^^ flip) m s) f := by
    intro m
    induction m with
    | zero => exact fun _ _ _ h => .inr h
    | succ m ih =>
      intro hm s A h
      rcases add_ok (doublings_ok h (stepGap steps m)) (hq m (by omega)) (parity (steps.getD m default) ^^ flip) with z | o
      · exact .inl (z.loop m)
      · refine ih (by omega) _ _ ?_
        convert o using 1
        have e := sgn_odd (steps.getD m default).pos (stepGap steps m)
        rw [show (steps.getD m default).pos + stepGap steps m = (steps.getD (m + 1) default).pos by
          have := rising_le hr m hm; unfold stepGap; omega] at e
        rw [parity, sgn_xor, sgn_xor]
        exact step_sign e (sgn_sq _) _ _ _
  intro r hz
  have hf : f ≠ 0 := left_ne_zero_of_mul hz
  rcases key _ (Nat.sub_lt hl one_pos) (start (q (steps.length - 1)) f)
    ((steps.getD (steps.length - 1) default).operand T) (by
      obtain ⟨x, y, a, -, ex, ey⟩ := hq _ (Nat.sub_lt hl one_pos)
      have ex' : (q (steps.length - 1)).1 = 6 * x * f ^ 2 := mul_left_cancel₀ six_ne (by linear_combination ex)
      have ey' : (q (steps.length - 1)).2 = 36 * y * f ^ 3 := mul_left_cancel₀ six_ne (by linear_combination ey)
      refine ⟨_, _, _, _, _, rfl, x, -y, ?_, six_ne, hf, by rw [ex']; ring, by rw [ey']; ring, by rw [ex']; ring⟩
      rw [hflip, parity, sgn_xor, mul_assoc, sgn_sq, mul_one, neg_smul]
      exact a.neg) with z | o
  · obtain ⟨_, _, _, _, e⟩ := z.doublings (steps.getD 0 default).pos
    exact absurd (by simp only [r, run, ← hflip, e]; simp) hz
  · obtain ⟨m, v, z, a, W, e, x, y, p, -, -, e₁, e₂, -⟩ := doublings_ok o (steps.getD 0 default).pos
    have es := sgn_odd 0 (steps.getD 0 default).pos
    rw [zero_add, show sgn (0 % 2 == 1) = 1 from rfl] at es
    rw [smul_smul, show (-2 : ℤ) ^ (steps.getD 0 default).pos * -(sgn flip * sgn ((steps.getD 0 default).pos % 2 == 1)) =
      -sgn flip * 2 ^ (steps.getD 0 default).pos by linear_combination -sgn flip * es,
      mul_smul] at p
    have hX : third * m = x * (f * z) ^ 2 := by
      linear_combination quarter * third * e₁ - third * m * h4 + third * 3 * x * (f * z) ^ 2 * h4 + x * (f * z) ^ 2 * h3
    have hY : quarter * v = -y * (f * z) ^ 3 := by
      refine mul_left_cancel₀ two_ne384 ?_
      linear_combination quarter * e₂ - 2 * y * (f * z) ^ 3 * h4
    simp only [r, run, ← hflip, e, List.getD_cons_zero, List.getD_cons_succ] at hz ⊢
    change IsAff (-sgn flip • runSteps T steps) x y at p
    generalize flip = b at *
    cases b
    · exact ⟨x, -y, by simpa [sgn] using p.neg, hz, hX, hY⟩
    · exact ⟨x, y, by simpa [sgn] using p, hz, hX, by simp only [ite_true]; linear_combination -hY⟩

/-- STATUS: P-384, IFMA on two lanes, variable time: if the constant tables are right, then for a list of steps that
passes the check the field-level model gives `Z = 0` or Jacobian coordinates of the sum. -/
theorem coreSum_correct {third quarter : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1)
    (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2) (hc : Constants g h) {steps : List PosStep}
    {ks : List ℤ} (hs : checkSteps [32, if two then 32 else 0, 256, 128] ks steps) :
    let r := coreSum two p₀ p₁ g h third quarter steps
    SumResult 192 P₀ P₁ steps r.1 r.2.1 r.2.2 := by
  intro r hz
  by_cases hne : steps = [] ∨ 120 < steps.length
  · exact absurd (by simp only [r, coreSum, hne, ite_true]) hz
  simp only [r, coreSum, hne, ite_false] at hz ⊢
  replace hne : steps ≠ [] := fun e => hne (.inl e)
  have hr : rising steps := by
    simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.1.1.2
  obtain ⟨x, y, a, -, eX, eY⟩ := run_correct h3 h4 (T := tables 192 P₀ P₁) hr hne (fun i hi => by
    have hmem : steps.getD i default ∈ steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have := entry_ok h₀ h₁ hc ((runSteps_of_check hs hne (tables 192 P₀ P₁)).1 _ hmem).2
    generalize steps.getD i default = s at *
    convert this using 1
    rw [PosStep.operand, PosStep.digit, smul_smul]
    cases s.neg <;> simp [sgn]) hz
  exact ⟨hne, by
    rwa [eX, eY, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz), mul_div_cancel_right₀ _ (pow_ne_zero 3 hz)]⟩

/-! ## The stored constant tables -/

open Isa NistP.Word NistP.Sched

asm_words tableWords "tables/P384Ifma128.S" "table"

/-- `n` entries of twelve words: for each limb of 48 bits the six bytes of `y`, then those of `x`. -/
def pairsOf (ws : List W) (n : Nat) : List (Int × Int) :=
  (rows 12 n ws).map fun r =>
    let w := packWords r
    let c := fun o => sumTo (fun j => 2 ^ (48 * j) * (w >>> (96 * j + o) % 2 ^ 48)) 8
    ((c 48 : Nat), (c 0 : Nat))

def stored : List (List (Int × Int)) := [pairsOf tableWords 256, pairsOf (tableWords.drop 3072) 128]

def oddTables : List Table := [combTable 0 1 8, combTable 192 1 7]

theorem stored_check : areCombs params384 ⟨1, 0, 1, 0⟩ (params384.gx, params384.gy) oddTables stored = true := by
  decide +kernel

/-- Entry `i` of table `t` as field elements. -/
def pair (t i : ℕ) : P384.F × P384.F := (tabX ⟨1, 0, 1, 0⟩ stored t i, tabY ⟨1, 0, 1, 0⟩ stored t i)

theorem constants : Constants (pair 0) (pair 1) where
  g i hi := by
    have e : ∀ i < 256, (oddTables.getD 0 default).entry i = 2 * (i : ℤ) + 1 := by decide +kernel
    rw [← e i hi]; exact holds_of_areCombs P384.G_isAff stored_check 0 (by decide) i hi
  h i hi := by
    have e : ∀ i < 128, (oddTables.getD 1 default).entry i = (2 * (i : ℤ) + 1) * 2 ^ 192 := by decide +kernel
    rw [← mul_smul, ← e i hi]; exact holds_of_areCombs P384.G_isAff stored_check 1 (by decide) i hi

/-- STATUS: P-384, IFMA on two lanes, variable time: with the stored tables, the
field-level model gives `Z = 0` or Jacobian coordinates of the sum, for every list of steps that passes the check. -/
theorem coreSum_shipped {third quarter : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1)
    (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [32, if two then 32 else 0, 256, 128] ks steps) :
    let r := coreSum two p₀ p₁ (pair 0) (pair 1) third quarter steps
    SumResult 192 P₀ P₁ steps r.1 r.2.1 r.2.2 :=
  coreSum_correct h3 h4 h₀ h₁ constants hs

end NistP.Models.Vartime.P384Ifma128
