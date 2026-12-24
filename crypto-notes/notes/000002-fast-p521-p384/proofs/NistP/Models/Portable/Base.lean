import NistP.Models.Portable.Certified
import NistP.Models.Common.Chars
import NistP.Models.Common.Regs
import NistP.Spec.P521
import NistP.Formulas.Shipped.CombFourSums
import NistP.Formulas.Shipped.CombFirstPair
import NistP.Formulas.Shipped.CombJoin
import NistP.Formulas.Shipped.CombLastSum

/-!
# `[k]G` on plain words

`tab s i` is entry `i` of table `s`. The state is the pair `[xU, yU, xV, yV, W]`; minus its sum is the accumulator.
-/
namespace NistP.Models.Portable
open NistP.Formulas NistP.Sched

section Model
variable {F : Type} [CommRing F] (c : Shape) (tab : ℕ → ℕ → F × F)

/-- The point of table `s` for column `j` of the signs `x`, negated where `flip`. -/
def pick (x : ℕ) (flip : Bool) (j s : ℕ) : List F :=
  let e := tab s (c.place x s j)
  [e.1, if !c.top x s j ^^ flip then -e.2 else e.2]

/-- The eight points of column `j`. -/
def column (x : ℕ) (flip : Bool) (j : ℕ) : List F := (List.range 8).flatMap (pick c tab x flip j)

/-- Four sums of pairs and their frame. -/
def fourSums (half : F) (p : List F) : List F := comb_four_sums.prog.eval (p ++ [half])

/-- The pair after the columns `cols - 1, .., cols - 1 - t`. -/
def pair (half : F) (x : ℕ) (even : Bool) : ℕ → List F
  | 0 => comb_first_pair.prog.eval (fourSums half (column c tab x (!even) (c.cols - 1)) ++ [half])
  | t + 1 => comb_join.prog.eval
      (pair half x even t ++ fourSums half (column c tab x even (c.cols - 1 - (t + 1))) ++ [half])

/-- The field-level model. -/
def coreBase (n : ℕ) (half : F) (k : ℕ) : List F :=
  comb_last_sum.prog.eval
    (pair c tab half (halved c.digits (makeOdd n k).1) (makeOdd n k).2 (c.cols - 1) ++ [half])

/-- The relational form: any sequence of pairs that follows the steps is the model's. -/
theorem pair_unique {half : F} {x : ℕ} {even : Bool} (st : ℕ → List F) (r : ℕ)
    (h0 : st 0 = comb_first_pair.prog.eval (fourSums half (column c tab x (!even) (c.cols - 1)) ++ [half]))
    (hs : ∀ t < r, st (t + 1) = comb_join.prog.eval
      (st t ++ fourSums half (column c tab x even (c.cols - 1 - (t + 1))) ++ [half])) :
    st r = pair c tab half x even r := by
  induction r with
  | zero => exact h0
  | succ r ih => rw [hs r (by omega), ih fun j hj => hs j (by omega)]; rfl

end Model

/-- The stored pairs are the multiples of `G` that the tables of the schedule name. -/
def TablesHold (C : Curve) (c : Shape) (tab : ℕ → ℕ → C.F × C.F) : Prop :=
  ∀ s < 8, ∀ i < 2 ^ c.low s,
    IsAff ((c.schedule.tables.getD s default).entry i • C.G) (tab s i).1 (tab s i).2

section Proof
variable {C : Curve} {c : Shape} {tab : ℕ → ℕ → C.F × C.F} {T : ℕ → ℕ → C.Point} {x : ℕ} {half : C.F}

theorem step_turn (c : Shape) {t i : ℕ} (ht : t < c.cols) (hi : i < 15) :
    c.schedule.steps[15 * t + i]? = (c.turn t)[i]? := by
  have len : ∀ t, (c.turn t).length = 15 := fun t => by simp [Shape.turn]
  have : ∀ m, t < m → ((List.range m).flatMap c.turn)[15 * t + i]? = (c.turn t)[i]? := by
    intro m
    have l : ∀ m, ((List.range m).flatMap c.turn).length = 15 * m := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [len]; omega
    induction m with
    | zero => omega
    | succ m ih =>
      intro h
      rw [List.range_succ, List.flatMap_append]
      by_cases e : t = m
      · subst e
        rw [List.getElem?_append_right (by rw [l]; omega), l]; simp
      · rw [List.getElem?_append_left (by rw [l]; omega), ih (by omega)]
  exact this _ ht

theorem pick_ok (hT : ∀ s < 8, ∀ i < 2 ^ c.low s, IsAff (T s i) (tab s i).1 (tab s i).2) (f : Bool) {t s : ℕ}
    (ht : t < c.cols) (hs : s < 8) :
    ∃ u v, pick c tab x f (c.cols - 1 - t) s = [u, v] ∧ Rep.aff (sgn f • c.schedule.reg T x (15 * t + s)) u v := by
  have e : c.schedule.steps[15 * t + s]? = some (combLook s (c.cols * c.first s) c.cols (c.low s) (c.cols - 1 - t)) := by
    rw [step_turn c ht (by omega), Shape.turn, List.getElem?_append_left (by simpa using hs)]; simp [hs]
  have hi : c.place x s (c.cols - 1 - t) < 2 ^ c.low s := by
    simpa [Shape.sels, Shape.place] using index_lt x (c.top x s (c.cols - 1 - t)) (c.sels s (c.cols - 1 - t))
  have h := hT s hs _ hi
  refine ⟨_, _, rfl, ?_⟩
  rw [Schedule.reg_look e]
  change Rep.aff (sgn f • if c.top x s (c.cols - 1 - t) then T s (c.place x s (c.cols - 1 - t))
    else -T s (c.place x s (c.cols - 1 - t))) _ _
  cases c.top x s (c.cols - 1 - t) <;> cases f
  · exact ⟨_, _, by simpa [sgn] using h.neg, rfl, rfl⟩
  · exact ⟨_, _, by simpa [sgn] using h, rfl, rfl⟩
  · exact ⟨_, _, by simpa [sgn] using h, rfl, rfl⟩
  · exact ⟨_, _, by simpa [sgn] using h.neg, rfl, rfl⟩

theorem add_ok (hs : c.schedule.Safe T x) {t : ℕ} (ht : t < c.cols) (f : Bool) {i a b : ℕ} (hi : i < 15)
    (e : (c.turn t)[i]? = some (.add (15 * t + a) (15 * t + b))) (ha : a < i) (hb : b < i) :
    sgn f • c.schedule.reg T x (15 * t + i) =
        sgn f • c.schedule.reg T x (15 * t + a) + sgn f • c.schedule.reg T x (15 * t + b) ∧
      AddOk (sgn f • c.schedule.reg T x (15 * t + a)) (sgn f • c.schedule.reg T x (15 * t + b)) := by
  obtain ⟨h1, h2⟩ := Schedule.reg_add hs ((step_turn c ht hi).trans e) (by omega) (by omega)
  exact ⟨by rw [h1, zsmul_add], h2.sgn_smul f⟩

theorem fourSums_ok (hh : 2 * half = 1) (hT : ∀ s < 8, ∀ i < 2 ^ c.low s, IsAff (T s i) (tab s i).1 (tab s i).2)
    (hs : c.schedule.Safe T x) (f : Bool) {t : ℕ} (ht : t < c.cols) :
    ∃ x0 y0 x1 y1 x2 y2 x3 y3 Q, fourSums half (column c tab x f (c.cols - 1 - t)) = [x0, y0, x1, y1, x2, y2, x3, y3, Q] ∧
      Rep.jac (-(sgn f • c.schedule.reg T x (15 * t + 8))) x0 y0 Q ∧
      Rep.jac (-(sgn f • c.schedule.reg T x (15 * t + 9))) x1 y1 Q ∧
      Rep.jac (-(sgn f • c.schedule.reg T x (15 * t + 10))) x2 y2 Q ∧
      Rep.jac (-(sgn f • c.schedule.reg T x (15 * t + 11))) x3 y3 Q := by
  obtain ⟨u0, v0, e0, p0⟩ := pick_ok (x := x) hT f ht (s := 0) (by omega)
  obtain ⟨u1, v1, e1, p1⟩ := pick_ok (x := x) hT f ht (s := 1) (by omega)
  obtain ⟨u2, v2, e2, p2⟩ := pick_ok (x := x) hT f ht (s := 2) (by omega)
  obtain ⟨u3, v3, e3, p3⟩ := pick_ok (x := x) hT f ht (s := 3) (by omega)
  obtain ⟨u4, v4, e4, p4⟩ := pick_ok (x := x) hT f ht (s := 4) (by omega)
  obtain ⟨u5, v5, e5, p5⟩ := pick_ok (x := x) hT f ht (s := 5) (by omega)
  obtain ⟨u6, v6, e6, p6⟩ := pick_ok (x := x) hT f ht (s := 6) (by omega)
  obtain ⟨u7, v7, e7, p7⟩ := pick_ok (x := x) hT f ht (s := 7) (by omega)
  obtain ⟨r0, o0⟩ := add_ok hs ht f (i := 8) (a := 0) (b := 1) (by omega) rfl (by omega) (by omega)
  obtain ⟨r1, o1⟩ := add_ok hs ht f (i := 9) (a := 2) (b := 3) (by omega) rfl (by omega) (by omega)
  obtain ⟨r2, o2⟩ := add_ok hs ht f (i := 10) (a := 4) (b := 5) (by omega) rfl (by omega) (by omega)
  obtain ⟨r3, o3⟩ := add_ok hs ht f (i := 11) (a := 6) (b := 7) (by omega) rfl (by omega) (by omega)
  obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3, Q, e⟩ := comb_four_sums.shape u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 u7 v7 half
  have h := comb_four_sums.correct C.two_ne' C.three_ne' hh p0 p1 p2 p3 p4 p5 p6 p7 e
    o0.ne o0.ne_neg o1.ne o1.ne_neg o2.ne o2.ne_neg o3.ne o3.ne_neg
  refine ⟨x0, y0, x1, y1, x2, y2, x3, y3, Q, ?_, ?_⟩
  · rw [← e, fourSums, column]
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_nil, List.flatMap_singleton,
      e0, e1, e2, e3, e4, e5, e6, e7]
    rfl
  · rw [r0, r1, r2, r3, neg_add', neg_add', neg_add', neg_add']; exact h

/-- The list is a pair of points whose sum is `-R` and is not exceptional. -/
def IsPair (R : C.Point) (s : List C.F) : Prop :=
  ∃ U V xU yU xV yV W, s = [xU, yU, xV, yV, W] ∧ Rep.jac U xU yU W ∧ Rep.jac V xV yV W ∧ AddOk U V ∧ -U - V = R

theorem pair_ok (hh : 2 * half = 1) (hT : ∀ s < 8, ∀ i < 2 ^ c.low s, IsAff (T s i) (tab s i).1 (tab s i).2)
    (hs : c.schedule.Safe T x) (f : Bool) (t : ℕ) (ht : t < c.cols) :
    IsPair (sgn f • c.schedule.reg T x (15 * t + 14)) (pair c tab half x f t) := by
  induction t with
  | zero =>
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3, Q, e, n0, n1, n2, n3⟩ := fourSums_ok hh hT hs (!f) ht
    obtain ⟨rA, oA⟩ := add_ok hs ht (!f) (i := 12) (a := 8) (b := 9) (by omega) rfl (by omega) (by omega)
    obtain ⟨rB, oB⟩ := add_ok hs ht (!f) (i := 13) (a := 10) (b := 11) (by omega) rfl (by omega) (by omega)
    obtain ⟨rR, oR⟩ := add_ok hs ht (!f) (i := 14) (a := 12) (b := 13) (by omega) rfl (by omega) (by omega)
    obtain ⟨xU, yU, xV, yV, W, e'⟩ := comb_first_pair.shape x0 y0 x1 y1 x2 y2 x3 y3 Q half
    have oA' := oA.neg_left.neg_right
    have oB' := oB.neg_left.neg_right
    obtain ⟨hU, hV⟩ := comb_first_pair.correct C.two_ne' C.three_ne' hh n0 n1 n2 n3 e'
      oA'.ne oA'.ne_neg oB'.ne oB'.ne_neg
    rw [neg_neg, sub_neg_eq_add, ← rA] at hU
    rw [neg_neg, sub_neg_eq_add, ← rB] at hV
    refine ⟨_, _, xU, yU, xV, yV, W, ?_, hU, hV, oR, ?_⟩
    · rw [Nat.sub_zero] at e
      rw [pair, e]; exact e'
    · rw [← neg_add', ← rR, sgn_not, neg_smul, neg_neg]
  | succ t ih =>
    obtain ⟨U, V, xU, yU, xV, yV, W, es, hU, hV, oUV, eR⟩ := ih (by omega)
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3, Q, e, n0, n1, n2, n3⟩ := fourSums_ok hh hT hs f ht
    obtain ⟨rA, oA⟩ := add_ok hs ht f (i := 12) (a := 8) (b := 9) (by omega) rfl (by omega) (by omega)
    obtain ⟨rB, oB⟩ := add_ok hs ht f (i := 13) (a := 10) (b := 11) (by omega) rfl (by omega) (by omega)
    obtain ⟨r, o1, o2, o3⟩ := Schedule.reg_col hs (a := 15 * t + 14) (b := 15 * (t + 1) + 12) (c := 15 * (t + 1) + 13)
      ((step_turn c ht (i := 14) (by omega)).trans rfl) (by omega) (by omega) (by omega)
    replace o1 := o1.sgn_smul f
    replace o2 := o2.sgn_smul f
    replace o3 := o3.sgn_smul f
    replace r := congrArg (sgn f • ·) r
    simp only [zsmul_add] at o3 r
    rw [← eR, rA] at o1
    rw [← eR, rB] at o2
    rw [← eR, rA, rB] at o3 r
    generalize sgn f • c.schedule.reg T x (15 * (t + 1) + 8) = A0 at *
    generalize sgn f • c.schedule.reg T x (15 * (t + 1) + 9) = A1 at *
    generalize sgn f • c.schedule.reg T x (15 * (t + 1) + 10) = B0 at *
    generalize sgn f • c.schedule.reg T x (15 * (t + 1) + 11) = B1 at *
    obtain ⟨xU', yU', xV', yV', W', e'⟩ := comb_join.shape xU yU xV yV W x0 y0 x1 y1 x2 y2 x3 y3 Q half
    have oA' := oA.neg_left.neg_right
    have oB' := oB.neg_left.neg_right
    obtain ⟨hU', hV'⟩ := comb_join.correct C.two_ne' C.three_ne' hh hU hV n0 n1 n2 n3 e'
      oUV.ne oUV.ne_neg oA'.ne oA'.ne_neg oB'.ne oB'.ne_neg
      (fun z => o1.ne (by linear_combination (norm := module) (-1 : ℤ) • z))
      (fun z => o1.ne_neg (by linear_combination (norm := module) (-1 : ℤ) • z))
      (fun z => o2.ne (by linear_combination (norm := module) (-1 : ℤ) • z))
      (fun z => o2.ne_neg (by linear_combination (norm := module) (-1 : ℤ) • z))
    refine ⟨_, _, xU', yU', xV', yV', W', ?_, hU', hV', ?_, ?_⟩
    · rw [pair, es, e]; exact e'
    · convert o3.neg_left.neg_right using 1 <;> module
    · rw [r]; module

theorem coreBase_of_certified (C : Curve) (c : Shape) (hc : 0 < c.cols) (hd : 0 < c.digits)
    (h : Certified c.schedule C.n (.odd c.digits) 1 1 []) {tab : ℕ → ℕ → C.F × C.F} (hT : TablesHold C c tab)
    {half : C.F} (hh : 2 * half = 1) {k : ℕ} (h0 : 0 < k) (hk : k < C.n) :
    ∃ X Y Z, coreBase c tab C.n half k = [X, Y, Z] ∧ Rep.jac (k • C.G) X Y Z := by
  obtain ⟨e, hs⟩ := h.fixedBase C C.G (fun s i => (c.schedule.tables.getD s default).entry i • C.G) (one_smul _ _)
    (fun _ _ _ _ => rfl) k h0 hk
  have ex : (Recoding.odd c.digits).x C.n k = halved c.digits (makeOdd C.n k).1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Recoding.x, signBits, halved, hd, Nat.shiftRight_eq_div_pow, pow_succ, Nat.add_sub_cancel]; omega
  rw [ex] at e hs
  obtain ⟨U, V, xU, yU, xV, yV, W, es, hU, hV, o, eR⟩ :=
    pair_ok hh hT (hs (by simp)) (makeOdd C.n k).2 (c.cols - 1) (by omega)
  obtain ⟨X, Y, Z, e'⟩ := comb_last_sum.shape xU yU xV yV W half
  refine ⟨X, Y, Z, by rw [coreBase, es]; exact e', ?_⟩
  rw [← e, Schedule.result_eq, show c.schedule.out = 15 * (c.cols - 1) + 14 by simp only [Shape.schedule]; omega]
  exact eR ▸ comb_last_sum.correct C.two_ne' C.three_ne' hh hU hV e' o.ne o.ne_neg

end Proof

/-- STATUS: P-384, the design on plain words: with tables that hold the stated multiples of `G`, the field-level model of `[k]G` gives
Jacobian coordinates of `k G` with `Z ≠ 0` for every `1 ≤ k < n`. -/
theorem coreBase384 {tab : ℕ → ℕ → P384.F × P384.F} (hT : TablesHold P384 shape384 tab) {half : P384.F}
    (hh : 2 * half = 1) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreBase shape384 tab P384.n half k = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z :=
  coreBase_of_certified P384 shape384 (by decide) (by decide) certified384 hT hh h0 hk

/-- STATUS: P-521, the design on plain words: with tables that hold the stated multiples of `G`, the field-level model of `[k]G` gives
Jacobian coordinates of `k G` with `Z ≠ 0` for every `1 ≤ k < n`. -/
theorem coreBase521 {tab : ℕ → ℕ → P521.F × P521.F} (hT : TablesHold P521 shape521 tab) {half : P521.F}
    (hh : 2 * half = 1) {k : ℕ} (h0 : 0 < k) (hk : k < P521.n) :
    ∃ X Y Z, coreBase shape521 tab P521.n half k = [X, Y, Z] ∧ Rep.jac (k • P521.G) X Y Z :=
  coreBase_of_certified P521 shape521 (by decide) (by decide) certified521 hT hh h0 hk

end NistP.Models.Portable
