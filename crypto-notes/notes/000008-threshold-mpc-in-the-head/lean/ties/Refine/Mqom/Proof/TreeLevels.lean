import Faest.Spec.AES
import Selection.Proof.Mqom.Tree
/-! Trees, level by level. -/
namespace Refine.Mqom
open Faest hiding Params
open Selection Selection.Mqom Selection.Eval
variable {P : Params}

/-! ## Lists of leaves -/

theorem length_toList {α : Type} {d : Nat} (t : Tree α d) : t.toList.length = 2 ^ d := by
  induction t <;> simp [Tree.toList, Nat.pow_succ, Nat.mul_two, *]
theorem toList_map {α β : Type} {d : Nat} (g : α → β) (t : Tree α d) : (t.map g).toList = t.toList.map g := by
  induction t <;> simp [Tree.toList, Tree.map, *]
theorem getElem?_toList {α : Type} {d : Nat} (t : Tree α d) {i : Nat} (hi : i < 2 ^ d) : t.toList[i]? = some (t.get i) := by
  induction t generalizing i with
  | leaf a => obtain rfl : i = 0 := by omega
              rfl
  | @node d l r il ir =>
    by_cases h : i < 2 ^ d
    · rw [Tree.toList, List.getElem?_append_left (by rwa [length_toList]), il h, Tree.get_node_left _ _ h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 ^ d := ⟨i - 2 ^ d, by omega⟩
      rw [Tree.toList, List.getElem?_append_right (by simp [length_toList]), length_toList, Nat.add_sub_cancel,
        ir (by omega), Tree.get_node_right _ _ (by omega)]
theorem sum_toList {d : Nat} (t : Tree K d) : t.toList.sum = t.sum := by
  induction t <;> simp [Tree.toList, Tree.sum, GF.add_zero, *]

/-! ## Levels -/

/-- The level below `l`, where `c` gives the first child. -/
def kids (c : K → K) (l : List K) : List K := l.flatMap fun u => [c u, c u + u]

/-- The sum of the first `n` entries on side `s`. -/
def sideSum (l : List K) (s : Nat) : Nat → K
  | 0 => 0
  | n + 1 => sideSum l s n + l.getD (2 * n + s) 0

@[simp] theorem length_kids (c l) : (kids c l).length = 2 * l.length := by
  induction l <;> simp_all [kids]; omega
theorem kids_append (c a b) : kids c (a ++ b) = kids c a ++ kids c b := by simp [kids]

theorem sideSum_cons (a b : K) (l : List K) (s n : Nat) :
    sideSum (a :: b :: l) s (n + 1) = (a :: b :: l).getD s 0 + sideSum l s n := by
  induction n with
  | zero => simp [sideSum]; grind
  | succ n ih =>
    rw [sideSum, ih, sideSum, show 2 * (n + 1) + s = 2 * n + s + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
    grind

/-- A side of the level below `a`, followed by `l`. -/
theorem sideSum_kids (c a l n) (b : Bool) : sideSum (kids c a ++ l) (if b then 0 else 1) (a.length + n) =
    (a.map fun u => if b then c u else c u + u).sum + sideSum l (if b then 0 else 1) n := by
  induction a with
  | nil => simp [kids, GF.zero_add]
  | cons u a ih =>
    rw [show (u :: a).length + n = a.length + n + 1 by simp; omega,
      show kids c (u :: a) ++ l = c u :: (c u + u) :: (kids c a ++ l) from rfl, sideSum_cons, ih]
    cases b <;> simp <;> grind

variable (f : Fns P) (key : Nat → K)

/-- The first child of a node of height `h`. -/
def child (h : Nat) (u : K) : K := ev f (dm (key h) u)

theorem grown_succ' (h u) : grown f key (h + 1) u =
    .node (grown f key h (child f key (h + 1) u)) (grown f key h (child f key (h + 1) u + u)) := by
  simp [grown, expand, child]

/-- The leaves below the nodes `l` of height `h`. -/
def below (h : Nat) (l : List K) : List K := l.flatMap fun u => (grown f key h u).toList

/-- The sum of `g` over the trees below the nodes `l` of height `h`. -/
def over (h : Nat) (l : List K) (g : Tree K h → K) : K := (l.map fun u => g (grown f key h u)).sum

theorem below_zero (l) : below f key 0 l = l := by
  induction l with
  | nil => rfl
  | cons u l ih => exact congrArg (u :: ·) ih
theorem below_kids (h l) : below f key h (kids (child f key (h + 1)) l) = below f key (h + 1) l := by
  simp [below, kids, List.flatMap_assoc, grown_succ', Tree.toList]
theorem over_kids {h} (l) {g : Tree K h → K} {g' : Tree K (h + 1) → K} (H : ∀ l r, g' (.node l r) = g l + g r) :
    over f key h (kids (child f key (h + 1)) l) g = over f key (h + 1) l g' := by
  induction l with
  | nil => rfl
  | cons u l ih => simp only [over, kids, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, grown_succ', H] at ih ⊢; rw [ih]; simp; grind
theorem over_side (i h l) : over f key (h + 1) l (·.side i h) =
    (l.map fun u => if i.testBit h then child f key (h + 1) u else child f key (h + 1) u + u).sum := by
  simp [over, grown_succ', Tree.side, sum_grown]

/-! ## A whole tree -/

/-- `l` is the level of height `h` of `t`. -/
def LevelOf {d : Nat} (t : Tree K d) (h : Nat) (l : List K) : Prop :=
  l.length = 2 ^ (d - h) ∧ below f key h l = t.toList ∧ ∀ j < h, over f key h l (·.first j) = t.first j

theorem levelOf_top (d δ ρ) : let t := ev f (correlated key (d + 1) δ ρ)
    LevelOf f key t d [ρ, ρ + δ] ∧ t.first d = ρ := by
  have : ev f (correlated key (d + 1) δ ρ) = .node (grown f key d ρ) (grown f key d (ρ + δ)) := by simp [correlated, grown]
  rw [this]
  refine ⟨⟨by simp, by simp [below, Tree.toList], fun j hj => ?_⟩, by simp [Tree.first, sum_grown]⟩
  simp [over, Tree.first, Nat.ne_of_lt hj, GF.add_zero]

theorem LevelOf.step {d h l} {t : Tree K d} (H : LevelOf f key t (h + 1) l) (hd : h < d) :
    LevelOf f key t h (kids (child f key (h + 1)) l) ∧ sideSum (kids (child f key (h + 1)) l) 0 l.length = t.first h := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨⟨?_, by rw [below_kids, h2], fun j hj => ?_⟩, ?_⟩
  · rw [length_kids, h1, show d - h = d - (h + 1) + 1 by omega, Nat.pow_succ']
  · rw [← h3 j (by omega)]; exact over_kids _ _ _ fun _ _ => by simp [Tree.first, Nat.ne_of_lt hj]
  · have := sideSum_kids (child f key (h + 1)) l [] 0 true
    simp only [List.append_nil, Nat.add_zero, ite_true, sideSum, GF.add_zero] at this
    simp [this, ← h3 h (by omega), over, grown_succ', Tree.first, sum_grown]

/-! ## A tree with a hidden leaf -/

variable (i : Nat)

theorem recovered_congr {d} {y y' : Nat → K} (H : ∀ j < d, y j = y' j) : recovered f key i d y = recovered f key i d y' := by
  induction d generalizing y y' with
  | zero => rfl
  | succ d ih => rw [recovered_succ, recovered_succ, H d (by omega), ih fun j hj => by rw [H j (by omega)]]

/-- The leaves below the hidden node of height `h`, with zero for leaf `i`. -/
def filled (z : Nat → K) (h : Nat) : List K := ((opened f key i z h).map (·.getD 0)).toList

theorem filled_succ (z h) : filled f key i z (h + 1) =
    if i.testBit h then below f key h [z h] ++ filled f key i z h else filled f key i z h ++ below f key h [z h] := by
  rw [filled, opened_succ]; split <;> simp [filled, below, Tree.map, Tree.toList, toList_map, Function.comp_def]

/-- The level of height `h` has the open nodes `a` before the hidden node and `b` after it. The opened nodes `z` are
`y`, or follow from `y` if `sums` is set. -/
structure Around (d : Nat) (sums : Bool) (y z : Nat → K) (h : Nat) (a b : List K) : Prop where
  place : a.length = i >>> h
  size : a.length + 1 + b.length = 2 ^ (d - h)
  leaves : filled f key i z d = below f key h a ++ filled f key i z h ++ below f key h b
  nodes : ∀ j < h, z j =
    if sums then recovered f key i h (fun j => y j + (over f key h a (·.side i j) + over f key h b (·.side i j))) j else y j

variable {f key i}

theorem around_top {d sums y} (hi : i < 2 ^ d) :
    Around f key i d sums y (if sums then recovered f key i d y else y) d [] [] :=
  ⟨by simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hi], by simp, by simp [below],
    fun j _ => by cases sums <;> simp [over, GF.add_zero]⟩

theorem Around.step {d sums y z h a b} (H : Around f key i d sums y z (h + 1) a b) (hd : h < d) (u v : K) :
    let o := i >>> h ^^^ 1
    let l := ((kids (child f key (h + 1)) a ++ u :: v :: kids (child f key (h + 1)) b).set o 0).set (o ^^^ 1) 0
    l.length = 2 ^ (d - h) ∧ o < l.length ∧ o ^^^ 1 < l.length ∧
    z h = (if sums then y h + sideSum l (o &&& 1) (l.length / 2) else y h) ∧
    ∃ a' b', l.set o (z h) = a' ++ 0 :: b' ∧ Around f key i d sums y z h a' b' := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  intro o l
  generalize hc : child f key (h + 1) = c
  have hb : i >>> h = 2 * a.length + if i.testBit h then 1 else 0 := by
    simp only [h1, Nat.shiftRight_succ, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
    split <;> omega
  have x0 (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n ∧ (2 * n) ^^^ 1 = 2 * n + 1 := by
    constructor <;> refine Nat.eq_of_testBit_eq fun j => ?_ <;> cases j <;>
      simp [Nat.testBit_succ, Nat.xor_div_two, Nat.mul_add_div]
  have ho : o = 2 * a.length + (if i.testBit h then 0 else 1) ∧ o ^^^ 1 = 2 * a.length + if i.testBit h then 1 else 0 := by
    simp only [o, hb]; split <;> simp [x0]
  have hl : l = kids c a ++ 0 :: 0 :: kids c b := by
    simp only [l, ho.2, hc]; rw [ho.1]; split <;> simp [List.set_append_right]
  have hp : 2 ^ (d - h) = 2 * (a.length + 1 + b.length) := by
    rw [h2, show d - h = d - (h + 1) + 1 by omega, Nat.pow_succ']
  have hn : l.length = 2 * (a.length + 1 + b.length) := by simp [hl]; omega
  have hz : z h = if sums then y h + (over f key (h + 1) a (·.side i h) + over f key (h + 1) b (·.side i h)) else y h := by
    rw [h4 h (by omega), recovered_succ]; simp
  have hr : ∀ j < h, z j = if sums then recovered f key i h (fun j => y j + (over f key h (kids c a) (·.side i j) +
      over f key h (kids c b) (·.side i j)) + (grown f key h (z h)).side i j) j else y j := fun j hj => by
    rw [h4 j (by omega), recovered_succ, hz]
    cases sums
    · rfl
    simp only [ite_true, ite_eq_right (Nat.ne_of_lt hj)]
    rw [recovered_congr f key i fun j hj => ?_]
    rw [← hc, over_kids f key a (g' := (·.side i j)) fun _ _ => by simp [Tree.side, Nat.ne_of_lt hj],
      over_kids f key b (g' := (·.side i j)) fun _ _ => by simp [Tree.side, Nat.ne_of_lt hj]]
  refine ⟨by omega, by rw [ho.1]; split <;> omega, by rw [ho.2]; split <;> omega, ?_, ?_⟩
  · have hs : o &&& 1 = if i.testBit h then 0 else 1 := by rw [Nat.and_one_is_mod, ho.1]; split <;> omega
    have := sideSum_kids c b [] 0 (i.testBit h)
    rw [List.append_nil, Nat.add_zero] at this
    rw [hz, hs, hn, hl, show 2 * (a.length + 1 + b.length) / 2 = a.length + (b.length + 1) by omega, sideSum_kids,
      sideSum_cons, this, over_side, over_side, hc]
    cases i.testBit h <;> simp [sideSum, GF.add_zero, GF.zero_add]
  · rw [filled_succ, ← below_kids, ← below_kids _ _ _ b, hc] at h3
    rw [hl, ho.1]
    by_cases hh : i.testBit h <;> simp only [hh, ite_true, ite_false, Bool.false_eq_true] at h3 hb ⊢
    · refine ⟨kids c a ++ [z h], kids c b, by simp [List.set_append_right], by simp [hb], by simp; omega,
        by simp [h3, below], fun j hj => ?_⟩
      rw [hr j hj]; congr 2; funext j; simp [over]; grind
    · refine ⟨kids c a, z h :: kids c b, by simp [List.set_append_right], by simp [hb], by simp; omega,
        by simp [h3, below], fun j hj => ?_⟩
      rw [hr j hj]; congr 2; funext j; simp [over]; grind

theorem Around.bottom {d sums y z a b} (H : Around f key i d sums y z 0 a b) : a ++ 0 :: b = filled f key i z d := by
  rw [H.leaves, below_zero, below_zero, List.append_assoc]; rfl

end Refine.Mqom
