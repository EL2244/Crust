import Selection.Proof.Mqom.Eval
import Selection.Proof.Mqom.Field
/-! Trees, openings and the top-down rule. -/
namespace Selection.Mqom
open Faest
variable {α β γ : Type} {P : Params} {d : Nat}

namespace Tree
theorem map_map (g : α → β) (g' : β → γ) (t : Tree α d) : (t.map g).map g' = t.map fun a => g' (g a) := by
  induction t <;> simp [map, *]
theorem map_id' (t : Tree α d) : t.map (fun a => a) = t := by induction t <;> simp [map, *]
theorem get_map (g : α → β) (i : Nat) (t : Tree α d) : (t.map g).get i = g (t.get i) := by
  induction t with
  | leaf a => rfl
  | node l r il ir => simp only [map, get, il, ir]; split <;> rfl
theorem total_map {M : Type} [Add M] (g : α → β) (t : Tree α d) (F : Nat → β → M) :
    (t.map g).total F = t.total fun i a => F i (g a) := by
  induction t generalizing F <;> simp [map, total, *]
theorem total_add (t : Tree α d) (F G : Nat → α → L P) :
    (t.total fun i a => F i a + G i a) = t.total F + t.total G := by
  induction t generalizing F G with
  | leaf a => rfl
  | node l r il ir => simp only [total, il, ir]; grind
theorem total_mul (t : Tree α d) (c : L P) (F : Nat → α → L P) : (t.total fun i a => c * F i a) = c * t.total F := by
  induction t generalizing F with
  | leaf a => rfl
  | node l r il ir => simp only [total, il, ir]; grind
theorem total_coord (t : Tree α d) (g g' : α → K) (c : Fin P.n) :
    (t.total fun _ a => (coord (g a) (g' a) c : L P)) = coord (t.map g).sum (t.map g').sum c := by
  induction t with
  | leaf a => rfl
  | node l r il ir => simp only [total, map, sum, il, ir, coord_add]

theorem side_eq_first (i h : Nat) (t : Tree K d) (hh : h < d) :
    t.side i h = t.first h + if i.testBit h then 0 else t.sum := by
  induction t with
  | leaf a => omega
  | @node d l r il ir =>
    simp only [side, first, sum]
    by_cases e : h = d
    · subst e; simp only [ite_true]; split <;> grind
    · simp only [ite_eq_right e, il (by omega), ir (by omega)]; split <;> grind

theorem get_add_pow {e : Nat} (t : Tree α d) (j : Nat) (he : d ≤ e) : t.get (j + 2 ^ e) = t.get j := by
  induction t with
  | leaf a => rfl
  | @node d l r il ir =>
    simp only [get, il (by omega), ir (by omega)]
    rw [Nat.add_comm j, Nat.testBit_two_pow_add_gt (by omega)]

theorem get_node_left (l r : Tree α d) {j : Nat} (hj : j < 2 ^ d) : (node l r).get j = l.get j := by
  simp [get, Nat.testBit_lt_two_pow hj]
theorem get_node_right (l r : Tree α d) {j : Nat} (hj : j < 2 ^ d) : (node l r).get (j + 2 ^ d) = r.get j := by
  rw [get, Nat.add_comm j, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj, Nat.add_comm,
    get_add_pow _ _ (Nat.le_refl _)]; rfl

theorem ext_get {t t' : Tree α d} (h : ∀ j < 2 ^ d, t.get j = t'.get j) : t = t' := by
  induction t with
  | leaf a => cases t'; exact congrArg leaf (h 0 (by decide))
  | @node d l r il ir =>
    cases t' with | node l' r' =>
    rw [il fun j hj => by simpa only [get_node_left _ _ hj] using h j (by omega),
      ir fun j hj => by simpa only [get_node_right _ _ hj] using h (j + 2 ^ d) (by omega)]

theorem mod_succ (i d : Nat) : i % 2 ^ (d + 1) = i % 2 ^ d + if i.testBit d then 2 ^ d else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i / 2 ^ d % 2 = 1
  · simp [h]
  · simp [show i / 2 ^ d % 2 = 0 by omega]

theorem side_congr (i h : Nat) {t t' : Tree K d} (H : ∀ j < 2 ^ d, j ≠ i % 2 ^ d → t.get j = t'.get j) :
    t.side i h = t'.side i h := by
  induction t with
  | leaf a => cases t'; rfl
  | @node d l r il ir =>
    cases t' with | node l' r' =>
    have hm := mod_succ i d
    have := Nat.mod_lt i (Nat.two_pow_pos d)
    have hl j (hj : j < 2 ^ d) (hn : j ≠ i % 2 ^ (d + 1)) : l.get j = l'.get j := by
      simpa only [get_node_left _ _ hj] using H j (by omega) hn
    have hr j (hj : j < 2 ^ d) (hn : j + 2 ^ d ≠ i % 2 ^ (d + 1)) : r.get j = r'.get j := by
      simpa only [get_node_right _ _ hj] using H (j + 2 ^ d) (by omega) hn
    by_cases hb : i.testBit d
    · rw [ite_eq_left hb] at hm
      have e : l = l' := ext_get fun j hj => hl j hj (by omega)
      simp only [side, hb, e, ite_true, ir fun j hj hn => hr j hj (by omega)]
    · rw [ite_eq_right hb] at hm
      have e : r = r' := ext_get fun j hj => hr j hj (by omega)
      simp only [side, hb, e, il fun j hj hn => hl j hj (by omega)]; rfl
end Tree

variable (f : Fns P) (key : Nat → K) (i : Nat)

/-- The values of `expand`, `expandOpen` and `recover`. -/
def grown (h : Nat) (u : K) : Tree K h := ev f (expand key h u)
def opened (z : Nat → K) (d : Nat) : Tree (Option K) d := ev f (expandOpen key i z d)
def recovered (d : Nat) (y : Nat → K) : Nat → K := ev f (recover key i d y)

theorem grown_succ (h u) : ∃ c, grown f key (h + 1) u = .node (grown f key h c) (grown f key h (c + u)) :=
  ⟨ev f (dm (key (h + 1)) u), by simp [grown, expand]⟩
theorem opened_succ (z d) : opened f key i z (d + 1) =
    if i.testBit d then .node ((grown f key d (z d)).map some) (opened f key i z d)
    else .node (opened f key i z d) ((grown f key d (z d)).map some) := by simp [opened, grown, expandOpen]
theorem recovered_succ (d y) : recovered f key i (d + 1) y = fun h =>
    if h = d then y d else recovered f key i d (fun h => y h + (grown f key d (y d)).side i h) h := by
  simp [recovered, grown, recover]

theorem sum_grown (h u) : (grown f key h u).sum = u := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih => obtain ⟨c, e⟩ := grown_succ f key h u; rw [e, Tree.sum, ih, ih]; grind

theorem opened_congr {z z' : Nat → K} {d} (h : ∀ j < d, z j = z' j) : opened f key i z d = opened f key i z' d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [opened_succ, opened_succ, ih fun j hj => h j (by omega), h d (by omega)]

theorem get_opened (z d) : (opened f key i z d).get i = none := by
  induction d with
  | zero => rfl
  | succ d ih => rw [opened_succ]; split <;> simp [Tree.get, *]

theorem total_opened (z d) (F F' : Nat → Option K → L P) (h : ∀ j u, F j (some u) = F' j (some u)) :
    (opened f key i z d).total F + F (i % 2 ^ d) none = (opened f key i z d).total F' + F' (i % 2 ^ d) none := by
  induction d generalizing F F' with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]; show F 0 none + _ = F' 0 none + _; grind
  | succ d ih =>
    rw [opened_succ, Tree.mod_succ]
    split
    · have := ih (fun j => F (j + 2 ^ d)) (fun j => F' (j + 2 ^ d)) fun _ _ => h _ _
      simp only [Tree.total, Tree.total_map, h]; grind
    · have := ih F F' h
      simp only [Tree.total, Tree.total_map, h, Nat.add_zero]; grind

theorem sum_opened (z d) (g : K → K) (a : K) :
    ((opened f key i z d).map (·.elim a g)).sum = a + ((opened f key i z d).map (·.elim 0 g)).sum := by
  induction d with
  | zero => show a = a + 0; grind
  | succ d ih => rw [opened_succ]; split <;> simp only [Tree.map, Tree.sum, Tree.map_map, Option.elim_some, ih] <;> grind

theorem sum_fill (z d) (a : K) : ((opened f key i z d).map (·.getD a)).sum = a + ((List.range d).map z).sum := by
  induction d with
  | zero => show a = a + 0; grind
  | succ d ih =>
    rw [opened_succ, List.range_succ, List.map_append, List.sum_append]
    split <;> simp [Tree.map, Tree.sum, Tree.map_map, Tree.map_id', sum_grown, ih] <;> grind

theorem side_fill_succ (z d h) (a : K) : ((opened f key i z (d + 1)).map (·.getD a)).side i h =
    if h = d then z d else (grown f key d (z d)).side i h + ((opened f key i z d).map (·.getD a)).side i h := by
  rw [opened_succ]
  split <;> simp only [Tree.map, Tree.side, Tree.map_map, Option.getD_some, Tree.map_id', sum_grown, *] <;> grind

theorem side_fill (z d h) (a a' : K) :
    ((opened f key i z d).map (·.getD a)).side i h = ((opened f key i z d).map (·.getD a')).side i h := by
  induction d with
  | zero => rfl
  | succ d ih => rw [side_fill_succ, side_fill_succ, ih]

theorem recovered_side {d} {y z : Nat → K} (H : ∀ h < d, y h = ((opened f key i z d).map (·.getD 0)).side i h) :
    ∀ h < d, recovered f key i d y h = z h := by
  induction d generalizing y with
  | zero => omega
  | succ d ih =>
    intro h hh
    have e : y d = z d := by rw [H d (by omega), side_fill_succ, ite_eq_left rfl]
    rw [recovered_succ]; dsimp only; split
    · grind
    · refine ih (fun j hj => ?_) h (by omega)
      rw [H j (by omega), side_fill_succ, ite_eq_right (by omega), e]; grind

theorem side_recovered {d} {y z : Nat → K} (H : ∀ h < d, z h = recovered f key i d y h) :
    ∀ h < d, ((opened f key i z d).map (·.getD 0)).side i h = y h := by
  induction d generalizing y with
  | zero => omega
  | succ d ih =>
    intro h hh
    have e : z d = y d := by rw [H d (by omega), recovered_succ]; simp
    rw [side_fill_succ]; split
    · grind
    · rw [ih (y := fun h => y h + (grown f key d (y d)).side i h)
        (fun j hj => by rw [H j (by omega), recovered_succ]; simp [show j ≠ d by omega]) h (by omega), e]
      grind

/-- Both subtrees are expansions of their roots. -/
def Expanded : {d : Nat} → Tree K d → Prop
  | _, .leaf _ => True
  | d + 1, .node l r => l = grown f key d l.sum ∧ r = grown f key d r.sum

theorem expanded_grown (h u) : Expanded f key (grown f key h u) := by
  cases h with
  | zero => trivial
  | succ h => obtain ⟨c, e⟩ := grown_succ f key h u; rw [e]; simp [Expanded, sum_grown]

theorem fill_sibling {t : Tree K d} (ht : Expanded f key t) :
    (opened f key i (t.sibling i) d).map (·.getD (t.get i)) = t := by
  induction t with
  | leaf a => rfl
  | @node d l r il ir =>
    obtain ⟨hl, hr⟩ := ht
    rw [opened_succ]
    by_cases hb : i.testBit d
    · rw [ite_eq_left hb, opened_congr (z' := r.sibling i) f key i fun j hj => by simp [Tree.sibling, hb, show j ≠ d by omega]]
      simp only [Tree.map, Tree.get, Tree.sibling, hb, ite_true, Tree.map_map, Option.getD_some, Tree.map_id', ← hl,
        ir (hr ▸ expanded_grown ..)]
    · rw [ite_eq_right hb, opened_congr (z' := l.sibling i) f key i fun j hj => by simp [Tree.sibling, hb, show j ≠ d by omega]]
      simp [Tree.map, Tree.get, Tree.sibling, hb, Tree.map_map, Tree.map_id', ← hr, il (hl ▸ expanded_grown ..)]

theorem correlated_spec (hd : 0 < d) (δ ρ : K) : let t := ev f (correlated key d δ ρ)
    Expanded f key t ∧ t.sum = δ := by
  cases d with
  | zero => omega
  | succ d =>
    have : ev f (correlated key (d + 1) δ ρ) = .node (grown f key d ρ) (grown f key d (ρ + δ)) := by
      simp [correlated, grown]
    simp only [this, Expanded, Tree.sum, sum_grown]; grind

end Selection.Mqom
