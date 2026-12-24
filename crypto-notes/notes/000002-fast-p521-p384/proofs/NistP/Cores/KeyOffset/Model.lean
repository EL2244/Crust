import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.Key.Columns
import NistP.Models.Common.Chars
import NistP.Formulas.Shipped.OffsetFirst
import NistP.Formulas.Shipped.OffsetColumn
import NistP.Formulas.Shipped.OffsetColumnTwin
import NistP.Formulas.Shipped.PairMinusSum
/-!
# P-384: the rows of a key's tables, added up by columns of four entries with an offset

The state is a pair at a common scale; minus its sum is the sum so far.  An exceptional addition makes the scale 0, and it stays 0.
-/
namespace NistP.Cores.KeyOffset
open NistP.Formulas

section Model
variable {R : Type} [CommRing R] (twin : Bool) (H half : R)

def first (r : List R) : List R := offset_first.prog.eval (r ++ [H])

def column (s r : List R) : List R :=
  (if twin then offset_column_twin.prog else offset_column.prog).eval (s ++ r ++ [H, half])

def last (s : List R) : List R := pair_minus_sum.prog.eval (s ++ [half])

def row (a : List R) (r : Nat) : List R := (a.drop (8 * r)).take 8

/-- The state after the rows up to `t`. -/
def state (a : List R) : Nat → List R
  | 0 => first H (row a 0)
  | t + 1 => column twin H half (state a t) (row a (t + 1))

def core (a : List R) : List R := last half (state twin H half a 23)

end Model

abbrev flips : Nat := 2 ^ 24 - 2

variable {twin : Bool} {H half : P384.F}

/-- The sum of row `r`. -/
def rowSum (E : Nat → P384.Point) (r : Nat) : P384.Point := E (4 * r) + E (4 * r + 1) + E (4 * r + 2) + E (4 * r + 3)

/-- The sum of the pair after the rows up to `t`. -/
def pairSum (E : Nat → P384.Point) : Nat → P384.Point
  | 0 => -rowSum E 0
  | t + 1 => pairSum E t + pairSum E t + rowSum E (t + 1)

def Pair (S : P384.Point) (s : List P384.F) : Prop :=
  ∃ xU yU xV yV W, s = [xU, yU, xV, yV, W] ∧ (W ≠ 0 → ∃ U V, Rep.jac U xU yU W ∧ Rep.jac V xV yV W ∧ U + V = S)

theorem row_eq {a : List P384.F} {r : Nat} (h : 8 * r + 8 ≤ a.length) : row a r =
    [a.getD (8 * r) 0, a.getD (8 * r + 1) 0, a.getD (8 * r + 2) 0, a.getD (8 * r + 3) 0, a.getD (8 * r + 4) 0,
      a.getD (8 * r + 5) 0, a.getD (8 * r + 6) 0, a.getD (8 * r + 7) 0] := by
  apply List.ext_getElem (by simp [row]; omega)
  intro i h1 h2
  have hi : i < 8 := by simpa using h2
  have : 8 * r + i < a.length := by omega
  simp only [row, List.getElem_take, List.getElem_drop]
  rw [show a[8 * r + i] = a.getD (8 * r + i) 0 by simp [List.getD_eq_getElem?_getD, this]]
  interval_cases i <;> rfl

theorem column_frame {xU yU xV yV x0 y0 x1 y1 x2 y2 x3 y3 p q r s t : P384.F}
    (e : column twin H half [xU, yU, xV, yV, 0] [x0, y0, x1, y1, x2, y2, x3, y3] = [p, q, r, s, t]) : t = 0 := by
  cases twin
  · refine offset_column.lines e ?_
    intros; simp only [*, zero_mul]
  · refine offset_column_twin.lines e ?_
    intros; simp only [*, zero_mul]

theorem column_pair (hh : 2 * half = 1) {S P0 P1 P2 P3 : P384.Point} {s : List P384.F} {x0 y0 x1 y1 x2 y2 x3 y3 : P384.F}
    (hs : Pair S s) (h0 : Rep.affHalf P0 x0 (y0 - H)) (h1 : Rep.affHalf P1 x1 (y1 - H)) (h2 : Rep.affHalf P2 x2 (y2 - H))
    (h3 : Rep.affHalf P3 x3 (y3 - H)) :
    Pair (S + S + (P0 + P1 + P2 + P3)) (column twin H half s [x0, y0, x1, y1, x2, y2, x3, y3]) := by
  obtain ⟨xU, yU, xV, yV, W, rfl, hs⟩ := hs
  obtain ⟨p, q, r, s, t, e⟩ : ∃ p q r s t, column twin H half [xU, yU, xV, yV, W] [x0, y0, x1, y1, x2, y2, x3, y3] = [p, q, r, s, t] := by
    cases twin
    exacts [offset_column.shape .., offset_column_twin.shape ..]
  refine ⟨p, q, r, s, t, e, fun ht => ?_⟩
  obtain ⟨U, V, hU, hV, rfl⟩ := hs fun w => ht (column_frame (w ▸ e))
  refine ⟨U + V + P0 + P1, U + V + P2 + P3, ?_⟩
  rw [← and_assoc]
  refine ⟨?_, by abel⟩
  cases twin
  · have n := mt (offset_column.case1 two_ne384 three_ne384 hh h0 h1 h2 h3 hU hV e) ht
    simp only [not_or] at n
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
    exact offset_column.correct two_ne384 three_ne384 hh h0 h1 h2 h3 hU hV e n0 n1 n2 n3 n4 n5 n6 n7 n8 n9
  · have n := mt (offset_column_twin.case1 two_ne384 three_ne384 hh h0 h1 h2 h3 hU hV e) ht
    simp only [not_or] at n
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
    exact offset_column_twin.correct two_ne384 three_ne384 hh h0 h1 h2 h3 hU hV e n0 n1 n2 n3 n4 n5 n6 n7 n8 n9

theorem state_pair (hh : 2 * half = 1) {a : List P384.F} (ha : a.length = 192) {E : Nat → P384.Point}
    (hE : ∀ i < 96, Rep.affHalf (E i) (a.getD (2 * i) 0) (a.getD (2 * i + 1) 0 - H)) :
    ∀ t ≤ 23, Pair (pairSum E t) (state twin H half a t)
  | 0, _ => by
    rw [state, row_eq (by omega), first]
    obtain ⟨p, q, r, s, t, e⟩ := offset_first.shape (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0)
      (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) H
    refine ⟨p, q, r, s, t, e, fun ht => ?_⟩
    have h0 := hE 0 (by omega); have h1 := hE 1 (by omega); have h2 := hE 2 (by omega); have h3 := hE 3 (by omega)
    have n := mt (offset_first.case1 two_ne384 three_ne384 h0 h1 h2 h3 e) ht
    simp only [not_or] at n
    obtain ⟨n0, n1, n2, n3⟩ := n
    obtain ⟨u, v⟩ := offset_first.correct two_ne384 three_ne384 h0 h1 h2 h3 e n0 n1 n2 n3
    exact ⟨_, _, u, v, by simp only [pairSum, rowSum]; abel⟩
  | t + 1, ht => by
    rw [state, row_eq (by omega), pairSum, rowSum]
    have g : ∀ j < 4, Rep.affHalf (E (4 * (t + 1) + j)) (a.getD (8 * (t + 1) + 2 * j) 0) (a.getD (8 * (t + 1) + (2 * j + 1)) 0 - H) :=
      fun j hj => by
        have := hE (4 * (t + 1) + j) (by omega)
        rwa [show 2 * (4 * (t + 1) + j) = 8 * (t + 1) + 2 * j by omega, Nat.add_assoc (8 * (t + 1))] at this
    exact column_pair hh (state_pair hh ha hE t (by omega)) (g 0 (by omega)) (g 1 (by omega)) (g 2 (by omega)) (g 3 (by omega))

theorem keySum_eq (E : Nat → P384.Point) : keySum 24 flips E = -pairSum E 23 := by
  have step : ∀ t ≤ 23, ((List.range (4 * (t + 1))).map fun i => keyWeight 24 flips i • E i).sum =
      ((2 : ℤ) ^ (23 - t)) • -pairSum E t := by
    intro t
    induction t with
    | zero =>
      intro _
      have w : ∀ i < 4, keyWeight 24 flips i = 2 ^ 23 := by decide +kernel
      simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, w 0 (by omega), w 1 (by omega), w 2 (by omega), w 3 (by omega), pairSum, rowSum]
      module
    | succ t ih =>
      intro ht
      have w : ∀ t < 23, ∀ j < 4, keyWeight 24 flips (4 * (t + 1) + j) = -2 ^ (23 - (t + 1)) := by decide +kernel
      have w0 := w t (by omega) 0 (by omega)
      rw [Nat.add_zero] at w0
      rw [show 4 * (t + 1 + 1) = 4 * (t + 1) + 1 + 1 + 1 + 1 by omega]
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ih (by omega), Nat.add_assoc (4 * (t + 1)), Nat.reduceAdd, w0, w t (by omega) 1 (by omega), w t (by omega) 2 (by omega),
        w t (by omega) 3 (by omega), pairSum, rowSum]
      rw [show 23 - t = 23 - (t + 1) + 1 by omega, pow_succ]
      module
  simpa [keySum] using step 23 le_rfl

theorem core_sums (twin : Bool) (hh : 2 * half = 1) {a : List P384.F} (ha : a.length = 192) :
    KeySums P384 key384 flips a (core twin (key384.h : P384.F) half a) := by
  intro E hE hz
  obtain ⟨xU, yU, xV, yV, W, es, hs⟩ := state_pair (twin := twin) (H := (key384.h : P384.F)) hh ha (E := E)
    (fun i hi => ⟨_, _, hE i hi, by simp [key384], by simp [key384]⟩) 23 le_rfl
  obtain ⟨X, Y, Z, e⟩ := pair_minus_sum.shape xU yU xV yV W half
  have ec : core twin (key384.h : P384.F) half a = [X, Y, Z] := by rw [core, es]; exact e
  rw [ec] at hz ⊢
  replace hz : Z ≠ 0 := hz
  obtain ⟨U, V, hU, hV, eS⟩ := hs fun w => hz (pair_minus_sum.lines e (by intros; simp only [*, zero_mul]))
  have n := mt (pair_minus_sum.case1 two_ne384 three_ne384 hh hU hV e) hz
  simp only [not_or] at n
  have := pair_minus_sum.correct two_ne384 three_ne384 hh hU hV e n.1 n.2
  rw [show keySum key384.cols flips E = -U - V by rw [← neg_add', eS]; exact keySum_eq E]
  exact this

theorem state_apart (hh : 2 * half = 1) {a : List P384.F} (ha : a.length = 192) {E : Nat → P384.Point}
    (hE : ∀ i < 96, Rep.affHalf (E i) (a.getD (2 * i) 0) (a.getD (2 * i + 1) 0 - H)) (c : Columns 24 (-1) E) :
    ∀ t ≤ 23, ∃ xU yU xV yV W U V, state twin H half a t = [xU, yU, xV, yV, W] ∧ Rep.jac U xU yU W ∧ Rep.jac V xV yV W ∧
      U + V = columnSum (-1) E t ∧ Apart U V
  | 0, _ => by
    rw [state, row_eq (by omega), first]
    obtain ⟨p, q, r, s, t, e⟩ := offset_first.shape (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0)
      (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) H
    obtain ⟨u, v⟩ := offset_first.correct two_ne384 three_ne384 (hE 0 (by omega)) (hE 1 (by omega)) (hE 2 (by omega)) (hE 3 (by omega)) e
      (c.low 0 (by omega)).1 (c.low 0 (by omega)).2 (c.high 0 (by omega)).1 (c.high 0 (by omega)).2
    exact ⟨p, q, r, s, t, _, _, e, u, v, by rw [columnSum, neg_one_smul]; abel, by rw [← neg_add', ← neg_add']; exact (c.halves 0 (by omega)).neg⟩
  | t + 1, ht => by
    obtain ⟨xU, yU, xV, yV, W, U, V, es, hU, hV, eS, ap⟩ := state_apart hh ha hE c t (by omega)
    rw [state, row_eq (by omega), es]
    have g : ∀ j < 4, Rep.affHalf (E (4 * (t + 1) + j)) (a.getD (8 * (t + 1) + 2 * j) 0) (a.getD (8 * (t + 1) + (2 * j + 1)) 0 - H) :=
      fun j hj => by
        have := hE (4 * (t + 1) + j) (by omega)
        rwa [show 2 * (4 * (t + 1) + j) = 8 * (t + 1) + 2 * j by omega, Nat.add_assoc (8 * (t + 1))] at this
    have h0 := g 0 (by omega); have h1 := g 1 (by omega); have h2 := g 2 (by omega); have h3 := g 3 (by omega)
    have n := And.intro ap.1 (And.intro ap.2 (c.row (r := t) (by omega) (.inl eS)))
    have pr := c.pair (r := t) (by omega)
    rw [← eS, ← add_assoc, ← add_assoc] at pr
    have sum : ∀ P0 P1 P2 P3 : P384.Point, U + V + P0 + P1 + (U + V + P2 + P3) = (2 : ℤ) • (U + V) + (P0 + P1 + P2 + P3) := fun _ _ _ _ => by
      rw [two_zsmul]; abel
    cases twin
    · obtain ⟨p, q, r, s, w, e⟩ := offset_column.shape xU yU xV yV W _ _ _ _ _ _ _ _ H half
      have j := (offset_column.core two_ne384 three_ne384 hh h0 h1 h2 h3 hU hV e (.inr n)).2.2
      exact ⟨p, q, r, s, w, _, _, e, j.1, j.2, by rw [columnSum, ← eS]; exact sum .., pr⟩
    · obtain ⟨p, q, r, s, w, e⟩ := offset_column_twin.shape xU yU xV yV W _ _ _ _ _ _ _ _ H half
      have j := (offset_column_twin.core two_ne384 three_ne384 hh h0 h1 h2 h3 hU hV e (.inr n)).2.2
      exact ⟨p, q, r, s, w, _, _, e, j.1, j.2, by rw [columnSum, ← eS]; exact sum .., pr⟩

theorem apart_ok : apartOk P384.n key384.cols key384.teeth flips (columnLins key384.cols (-1)) = true := by kernel_decide

/-- STATUS: P-384: the first pair, 23 columns in either form and the last sum add up the rows of a key's tables, the rows after
the first with a minus, unless Z is 0; on the points that a number of `High` picks it is not. -/
theorem core_ok (twin : Bool) (hh : 2 * half = 1) {a : List P384.F} (ha : a.length = 192) :
    KeyRel P384 key384 flips a (core twin (key384.h : P384.F) half a) := by
  refine ⟨core_sums twin hh ha, fun P h hP hi hE => ?_⟩
  obtain ⟨xU, yU, xV, yV, W, U, V, es, hU, hV, -, ap⟩ := state_apart (twin := twin) (H := (key384.h : P384.F)) hh ha
    (fun i hi => ⟨_, _, hE i hi, by simp [key384], by simp [key384]⟩) (columns_comb P384 apart_ok hP hi) 23 le_rfl
  obtain ⟨X, Y, Z, e⟩ := pair_minus_sum.shape xU yU xV yV W half
  rw [show core twin (key384.h : P384.F) half a = [X, Y, Z] by rw [core, es]; exact e]
  exact (pair_minus_sum.core two_ne384 three_ne384 hh hU hV e (.inr ap)).1

end NistP.Cores.KeyOffset
