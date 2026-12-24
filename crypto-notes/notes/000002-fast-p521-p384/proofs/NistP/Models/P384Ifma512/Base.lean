import NistP.Models.P384Ifma512.BaseTree
import NistP.Models.Common.Regs
import NistP.Scalar.CombData.P384Ifma512Base
import NistP.Spec.P384
import NistP.Spec.ExecThm

/-!
# P-384, IFMA on 512-bit registers: the fixed-base model computes `[k]G`

The certified schedule `p384_ifma512_base` shows that no addition is exceptional.
-/
namespace NistP.Models.P384Ifma512
open NistP.Sched

private abbrev S := p384_ifma512_base

/-- The first register of lane `l` in the schedule. -/
private def first (l : ℕ) : ℕ := if l = 7 then 0 else 15 + 17 * (6 - l)

private def sel (l i : ℕ) : Sel := if l = 7 then .bit i else .nbit i

private def top (r l : ℕ) : Sel := if r = 0 then .one else sel l (8 * (6 * r + 5) + l)

private def low (r l : ℕ) : List Sel :=
  (List.range (if r = 0 then 6 else 5)).map fun t => sel l (8 * (6 * r + t) + l)

private theorem steps_look : ∀ l < 8, ∀ r < 8, S.steps[first l + r]? = some (.look r (top r l) (low r l)) := by
  decide +kernel

private theorem steps_add : ∀ l < 8, ∀ j < 7,
    S.steps[first l + (8 + j)]? = some (.add (first l + 2 * j) (first l + (2 * j + 1))) := by decide +kernel

private theorem steps_join : ∀ i < 7, S.steps[first (6 - i) + 15]? = some (.neg (first (6 - i) + 14)) ∧
    S.steps[14 + 17 * (i + 1)]? = some (.dblAdd (14 + 17 * i) (first (6 - i) + 15) true) ∧
    first (6 - i) + 15 < 14 + 17 * (i + 1) := by decide +kernel

private theorem tables_eq : ∀ r < 8, r ≠ 0 → S.tables.getD r default = stored.getD r default := by
  decide +kernel

private theorem sel_eval (u l i : ℕ) : (sel l i).eval u = (u.testBit i ^^ (l != 7)) := by
  by_cases h : l = 7
  · simp [sel, Sel.eval, h]
  · simp [sel, Sel.eval, h, bne_iff_ne.2 h]

private theorem round_zero : ∀ c b0 b1 b2 b3 b4 b5 : Bool,
    let bit := fun (b : Bool) => if (b ^^ c) = true then 1 else 0
    let same := fun (b : Bool) => if b = b5 then 1 else 0
    (S.tables.getD 0 default).entry
        (bit b0 + 2 * (bit b1 + 2 * (bit b2 + 2 * (bit b3 + 2 * (bit b4 + 2 * (bit b5 + 2 * 0)))))) =
      (stored.getD (if (b5 ^^ c) = true then 8 else 0) default).entry
        (same b0 + 2 * (same b1 + 2 * (same b2 + 2 * (same b3 + 2 * (same b4 + 2 * 0))))) := by
  decide +kernel

variable {A : Type*} [AddCommGroup A]

private theorem looked_eq (H : A) (u : ℕ) {r : ℕ} (hr : r < 8) (l : ℕ) :
    Schedule.looked (fun tab i => (S.tables.getD tab default).entry i • H) u r (top r l) (low r l) =
      multiple u r l • H := by
  by_cases h : r = 0
  · subst h
    have := round_zero (l != 7) (tooth u 0 l 0) (tooth u 0 l 1) (tooth u 0 l 2) (tooth u 0 l 3)
      (tooth u 0 l 4) (tooth u 0 l 5)
    simp only [Schedule.looked, top, low, show Sel.one.eval u = true from rfl, ite_true, List.range, List.range.loop, List.map, index,
      sel_eval, multiple, negate, tableOf, combEntry, List.foldr, plus, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ite_false]
    simp only [tooth] at this ⊢
    congr 1
  · have e : index u ((top r l).eval u) (low r l) = combEntry u r l := by
      simp only [top, low, h, ite_false, List.range, List.range.loop, List.map, index, sel_eval, combEntry,
        List.foldr, tooth, Bool.xor_left_inj]
      congr
    have e' : (top r l).eval u = plus u r l := by simp only [top, h, ite_false, sel_eval, plus, tooth]
    rw [Schedule.looked, e, e', tables_eq r hr h]
    cases hp : plus u r l <;> simp [multiple, negate, tableOf, h, hp]

private theorem reg_dblAdd_opp {T : ℕ → ℕ → A} {x i a b : ℕ} (hs : S.Safe T x)
    (h : S.steps[i]? = some (.dblAdd a b true)) (ha : a < i) (hb : b < i) :
    S.reg T x i = S.reg T x a + S.reg T x a + S.reg T x b ∧ S.reg T x a ≠ S.reg T x b ∧ S.reg T x i ≠ 0 := by
  have take : ∀ {j}, j < i → ((run T x [] S.steps).take i).getD j 0 = S.reg T x j := fun h => by
    simp [Schedule.reg, List.getD_eq_getElem?_getD, h]
  obtain ⟨h1, h2⟩ := Schedule.step_spec (T := T) (x := x) h
  have h3 := h2 hs
  rw [eval_dblAdd, take ha, take hb] at h1
  rw [ok_dblAdd_opp, take ha, take hb] at h3
  exact ⟨h1, h3.2.2.1, fun e => h3.2.2.2 (h1 ▸ e)⟩

private theorem of_safe {F : Type} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) {a b : F} {T : ℕ → ℕ → Pt a b}
    {u : ℕ} (safe : S.Safe T u) {x y : ℕ → ℕ → F}
    (hxy : ∀ r < 8, ∀ l < 8, IsAff (S.reg T u (first l + r)) (x r l) (y r l))
    {t : Tree F} (ht : ∀ l < 8, t.Lane x y l) :
    Rep.jac (S.reg T u (14 + 17 * 7)) (join t.X t.Y t.k2).1 (join t.X t.Y t.k2).2.1 (join t.X t.Y t.k2).2.2 := by
  have add := fun l hl j hj => Schedule.reg_add safe (steps_add l hl j hj) (by omega) (by omega)
  have lane : ∀ l < 8, TreeOk (fun r => S.reg T u (first l + r)) ∧
      treeSum (fun r => S.reg T u (first l + r)) = S.reg T u (first l + 14) := by
    intro l hl
    obtain ⟨e0, o0⟩ := add l hl 0 (by decide); obtain ⟨e1, o1⟩ := add l hl 1 (by decide)
    obtain ⟨e2, o2⟩ := add l hl 2 (by decide); obtain ⟨e3, o3⟩ := add l hl 3 (by decide)
    obtain ⟨e4, o4⟩ := add l hl 4 (by decide); obtain ⟨e5, o5⟩ := add l hl 5 (by decide)
    obtain ⟨e6, o6⟩ := add l hl 6 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 o0 o1 o2 o3 o4 o5 o6
    rw [e4, e5] at e6 o6
    rw [e0, e1] at o4
    rw [e2, e3] at o5
    rw [e0, e1, e2, e3] at e6 o6
    exact ⟨⟨o0, o1, o2, o3, o4, o5, o6⟩, e6.symm⟩
  obtain ⟨hs, sums⟩ := Tree.correct h2 ht (Q := fun l r => S.reg T u (first l + r))
    (fun l hl r hr => hxy r hr l hl) fun l hl => (lane l hl).1
  refine join_correct h2 (R := fun i => S.reg T u (14 + 17 * i))
    (A := fun j => -S.reg T u (first j + 14)) hs ?_ (fun j hj => ?_) fun i hi => ?_
  · have := sums 7 (by decide)
    rwa [(lane 7 (by decide)).2] at this
  · rw [neg_neg, ← (lane j (by omega)).2]; exact sums j (by omega)
  · obtain ⟨a, b, c⟩ := steps_join i hi
    have := reg_dblAdd_opp safe b (by omega) c
    rwa [Schedule.reg_neg a (by omega)] at this

attribute [local irreducible] join in
private theorem of_fixedBase {C : Curve} {c : ℕ} (hS : FixedBase C S (.offset c) 2 1 []) {k : ℕ} (h0 : 1 ≤ k)
    (hk : k < C.n) {H : C.Point} (hH : (2 : ℤ) • H = C.G) {x y : ℕ → ℕ → C.F}
    (hxy : ∀ r < 8, ∀ l < 8, IsAff (multiple (k + c) r l • H) (x r l) (y r l))
    {t : Tree C.F} (ht : ∀ l < 8, t.Lane x y l) :
    Rep.jac (k • C.G) (join t.X t.Y t.k2).1 (join t.X t.Y t.k2).2.1 (join t.X t.Y t.k2).2.2 := by
  obtain ⟨res, safe⟩ := hS H (fun tab i => (S.tables.getD tab default).entry i • H) hH (fun _ _ _ _ => rfl) k h0 hk
  simp only [Recoding.x, Recoding.neg, sgn, Bool.false_eq_true, ite_false, one_smul, Schedule.result_eq,
    show S.out = 14 + 17 * 7 from rfl] at res safe
  rw [← res]
  refine of_safe C.two_ne_zero' (safe List.not_mem_nil) (fun r hr l hl => ?_) ht
  rw [Schedule.reg_look (steps_look l hl r hr), looked_eq H _ hr l]
  exact hxy r hr l hl

/-- STATUS: P-384, IFMA on 512-bit registers: for `1 ≤ k < n`, if the eight lanes read the points that the digits of
`k + offset` name and the vectors satisfy the equations of the tree, then the join gives Jacobian coordinates of
`[k]G` with `Z ≠ 0`. -/
theorem base_of_points {k : ℕ} (h0 : 1 ≤ k) (hk : k < P384.n) {H : P384.Point} (hH : (2 : ℤ) • H = P384.G)
    {x y : ℕ → ℕ → P384.F}
    (hxy : ∀ r < 8, ∀ l < 8, IsAff (multiple (k + offset) r l • H) (x r l) (y r l))
    {t : Tree P384.F} (ht : ∀ l < 8, t.Lane x y l) :
    Rep.jac (k • P384.G) (join t.X t.Y t.k2).1 (join t.X t.Y t.k2).2.1 (join t.X t.Y t.k2).2.2 :=
  of_fixedBase (c := offset) (Certified.fixedBase P384 p384_ifma512_base.certified) h0 hk hH hxy ht

theorem entry_lt (u r l : ℕ) : combEntry u r l < 32 := by
  simp only [combEntry, List.range, List.range.loop, List.foldr]
  split_ifs <;> decide

theorem tableOf_lt (u : ℕ) {r : ℕ} (hr : r < 8) (l : ℕ) : tableOf u r l < 9 := by
  unfold tableOf; split_ifs <;> omega

/-- STATUS: P-384, IFMA on 512-bit registers: if the nine stored tables hold the multiples of `G / 2` that `stored`
names, the fixed-base model gives Jacobian coordinates of `[k]G` with `Z ≠ 0` for all `1 ≤ k < n`. -/
theorem coreBase_correct {k : ℕ} (h0 : 1 ≤ k) (hk : k < P384.n) {H : P384.Point} (hH : (2 : ℤ) • H = P384.G)
    {tx ty : ℕ → ℕ → P384.F}
    (hT : ∀ t < 9, ∀ e < 32, IsAff ((stored.getD t default).entry e • H) (tx t e) (ty t e)) :
    Rep.jac (k • P384.G) (coreBase tx ty k).1 (coreBase tx ty k).2.1 (coreBase tx ty k).2.2 := by
  refine base_of_points h0 hk hH (fun r hr l _ => ?_) fun l _ => tree_lane _ _ l
  have := hT _ (tableOf_lt (k + offset) hr l) _ (entry_lt (k + offset) r l)
  simp only [multiple]
  split
  · rw [neg_smul]; exact this.neg
  · exact this

end NistP.Models.P384Ifma512
