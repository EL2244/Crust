import MoulinCores.Statement.Engine.Counted
import MoulinCores.Proof.Engine.FromWires
import MoulinCores.Proof.Circuits.Bits

/-! # Written sums and forms: values, what they read, and their sizes -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Classical Circuits
variable {Pub V I : Type} {π : Pub} {x : V → Bit} {T : V → Prop}

namespace Lin
def con (c : Pub → Bit) : Lin Pub V := ⟨[], c⟩
def var (v : V) : Lin Pub V := ⟨[(v, 1)], 0⟩
instance : Zero (Lin Pub V) := ⟨con 0⟩
instance : Add (Lin Pub V) := ⟨fun a b => ⟨a.terms ++ b.terms, a.const + b.const⟩⟩
def scale (c : Pub → Bit) (a : Lin Pub V) : Lin Pub V := ⟨a.terms.map fun t => (t.1, c * t.2), c * a.const⟩
def len (a : Lin Pub V) : ℕ := a.terms.length
theorem small_iff {a : Lin Pub V} {n} : a.Small n ↔ a.len ≤ n := .rfl
variable {a b : Lin Pub V}
@[simp] theorem value_con (c) : (con c : Lin Pub V).value π x = c π := by simp [con, value]
@[simp] theorem value_var (v) : (var v : Lin Pub V).value π x = x v := by simp [var, value]
@[simp] theorem value_zero : (0 : Lin Pub V).value π x = 0 := value_con _
@[simp] theorem value_add : (a + b).value π x = a.value π x + b.value π x := by
  show ((a.terms ++ b.terms).map _).sum + (a.const π + b.const π) = _
  rw [List.map_append, List.sum_append, value, value]; ring
@[simp] theorem value_scale (c) : (a.scale c).value π x = c π * a.value π x := by
  simp only [scale, value, List.map_map, Function.comp_def, Pi.mul_apply, mul_assoc, List.sum_map_mul_left, mul_add]
@[simp] theorem value_sum (l : List (Lin Pub V)) : l.sum.value π x = (l.map (·.value π x)).sum := by
  induction l with
  | nil => exact value_zero
  | cons a l ih => rw [List.sum_cons, value_add, ih]; rfl
@[simp] theorem len_con (c) : (con c : Lin Pub V).len = 0 := rfl
@[simp] theorem len_var (v) : (var v : Lin Pub V).len = 1 := rfl
@[simp] theorem len_zero : (0 : Lin Pub V).len = 0 := rfl
@[simp] theorem len_add : (a + b).len = a.len + b.len := List.length_append
@[simp] theorem len_scale (c) : (a.scale c).len = a.len := List.length_map _
@[simp] theorem len_sum (l : List (Lin Pub V)) : l.sum.len = (l.map len).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.sum_cons, len_add, ih]; rfl
@[simp] theorem reads_con (c) : (con c : Lin Pub V).Reads T := nofun
@[simp] theorem reads_zero : (0 : Lin Pub V).Reads T := nofun
@[simp] theorem reads_var (v) : (var v : Lin Pub V).Reads T ↔ T v := by simp [var, Reads]
@[simp] theorem reads_add : (a + b).Reads T ↔ a.Reads T ∧ b.Reads T := List.forall_mem_append
@[simp] theorem reads_scale (c) : (a.scale c).Reads T ↔ a.Reads T := by simp only [scale, Reads, List.forall_mem_map]
theorem reads_sum {l : List (Lin Pub V)} (h : ∀ a ∈ l, a.Reads T) : l.sum.Reads T := by
  induction l with
  | nil => exact reads_zero
  | cons a l ih => rw [List.sum_cons, reads_add]; exact ⟨h a (by simp), ih fun b hb => h b (by simp [hb])⟩
theorem Reads.mono {T' : V → Prop} (h : a.Reads T) (e : ∀ v, T v → T' v) : a.Reads T' := fun t ht => e _ (h t ht)
end Lin

namespace Quad
/-- `a b + c`. -/
def mul (a b c : Lin Pub V) : Quad Pub V := ⟨[(a, b)], c⟩
/-- The majority of three bits, with one product. -/
def maj (a b c : Lin Pub V) : Quad Pub V := mul (a + c) (b + c) c
variable {a b c : Lin Pub V}
@[simp] theorem value_mul : (mul a b c).value π x = a.value π x * b.value π x + c.value π x := by simp [mul, value]
theorem value_maj : (maj a b c).value π x = a.value π x * b.value π x + (a.value π x + b.value π x) * c.value π x := by
  simp only [maj, value_mul, Lin.value_add]
  generalize a.value π x = u, b.value π x = v, c.value π x = w
  revert u v w; decide
@[simp] theorem reads_mul : (mul a b c).Reads T ↔ a.Reads T ∧ b.Reads T ∧ c.Reads T := by simp [mul, Reads, and_assoc]
theorem reads_maj (ha : a.Reads T) (hb : b.Reads T) (hc : c.Reads T) : (maj a b c).Reads T := by simp [maj, *]
theorem small_mul {k n} (hk : 1 ≤ k) (ha : a.len ≤ n) (hb : b.len ≤ n) (hc : c.len ≤ n) : (mul a b c).Small k n :=
  ⟨hk, fun t ht => by rw [List.mem_singleton.1 ht]; exact ⟨ha, hb⟩, hc⟩
theorem small_maj {k n} (hk : 1 ≤ k) (ha : a.len + c.len ≤ n) (hb : b.len + c.len ≤ n) : (maj a b c).Small k n :=
  small_mul hk (by simpa) (by simpa) (by omega)
end Quad

/-- In a layered circuit each gate has the value of its form. -/
theorem Circuit.gate_value {c : Circuit Pub I} (h : c.Layered) (π : Pub) (x : I → Bit) (g : c.Gate) :
    c.wires π x (.inr g) = (c.form g).value π (c.wires π x) := by
  have stay (r d) (g : c.Gate) (hg : c.layer g ≤ r) : c.upTo π x (r + d) g = c.upTo π x r g := by
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, Circuit.upTo]; exact (if_neg (by omega)).trans ih
  obtain ⟨r, hr⟩ : ∃ r, c.layer g = r + 1 := ⟨c.layer g - 1, by have := (h g).1; omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c.depth = r + 1 + d := ⟨c.depth - (r + 1), by have := (h g).2.1; omega⟩
  show c.upTo π x c.depth g = _
  rw [hd, stay _ _ g hr.le, Circuit.upTo]
  refine (if_pos hr).trans (FromWires.quad_congr (h g).2.2 π ?_)
  rintro (i | g') hg'
  · rfl
  · have : c.layer g' < c.layer g := hg'
    show c.upTo π x r g' = c.upTo π x c.depth g'
    rw [hd, add_assoc, stay _ _ g' (by omega)]
/-- The bits that a gate of layer `r` may read. -/
abbrev Under {G : Type} (layer : G → ℕ) (r : ℕ) : I ⊕ G → Prop := Sum.elim (fun _ => True) (layer · < r)
theorem Under.mono {G : Type} {layer : G → ℕ} {r r'} (h : r ≤ r') (v : I ⊕ G) : Under layer r v → Under layer r' v := by
  cases v
  exacts [id, fun z => lt_of_lt_of_le z h]

/-! ## Products of bits, and all functions of them -/
/-- The sets of two or more of `a` bits. -/
abbrev Big (a : ℕ) := {S : Finset (Fin a) // 2 ≤ #S}
theorem card_big (a : ℕ) : Fintype.card (Big a) = 2 ^ a - a - 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin a)))) (fun S => 2 ≤ #S)
  have e : univ.filter (fun S : Finset (Fin a) => ¬ 2 ≤ #S) = powersetCard 0 univ ∪ powersetCard 1 univ := by
    ext S; simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]; omega
  rw [e, card_union_of_disjoint (disjoint_left.2 fun S h h' => by
    have := (mem_powersetCard.1 h).2; have := (mem_powersetCard.1 h').2; omega)] at h
  simp only [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_zero_right, Nat.choose_one_right, Fintype.card_finset] at h
  rw [Fintype.card_subtype]; omega
section Products
variable {a : ℕ} (b : Fin a → Lin Pub V) (name : Big a → V)
/-- The product of the bits in `S`, as a sum: a gate, one bit, or 1. -/
def prodLin (S : Finset (Fin a)) : Lin Pub V :=
  if h : 2 ≤ #S then .var (name ⟨S, h⟩) else if h : S.Nonempty then b (S.max' h) else .con 1
theorem Big.nonempty (S : Big a) : S.1.Nonempty := card_pos.1 (lt_of_lt_of_le two_pos S.2)
/-- The gate of a product. -/
def prodForm (S : Big a) : Quad Pub V := .mul (prodLin b name (S.1.erase (S.1.max' S.nonempty))) (b (S.1.max' S.nonempty)) 0
variable {b name}
theorem value_prodLin (h : ∀ S, x (name S) = (prodForm b name S).value π x) (S : Finset (Fin a)) :
    (prodLin b name S).value π x = ∏ i ∈ S, (b i).value π x := by
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    unfold prodLin; split_ifs with h2 h1
    · have m := S.max'_mem (Big.nonempty ⟨S, h2⟩)
      rw [Lin.value_var, h, prodForm, Quad.value_mul, Lin.value_zero, add_zero,
        ih _ (by rw [card_erase_of_mem m]; show #S - 1 < n; omega) _ rfl, prod_erase_mul _ _ m]
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (show #S = 1 by have := card_pos.2 h1; omega)
      simp
    · rw [not_nonempty_iff_eq_empty.1 h1]; simp
theorem reads_prodLin (hb : ∀ i, (b i).Reads T) {S} (hn : ∀ h : 2 ≤ #S, T (name ⟨S, h⟩)) : (prodLin b name S).Reads T := by
  unfold prodLin; split_ifs with h2 h1
  exacts [(Lin.reads_var _).2 (hn h2), hb _, Lin.reads_con _]
theorem reads_prodForm (hb : ∀ i, (b i).Reads T) {S : Big a} (hn : ∀ S' : Big a, #S'.1 < #S.1 → T (name S')) : (prodForm b name S).Reads T :=
  Quad.reads_mul.2 ⟨reads_prodLin hb fun _ => hn _ (card_erase_lt_of_mem (S.1.max'_mem _)), hb _, Lin.reads_zero⟩
theorem len_prodLin {n} (h1 : 1 ≤ n) (hb : ∀ i, (b i).len ≤ n) (S) : (prodLin b name S).len ≤ n := by
  unfold prodLin; split_ifs
  exacts [h1, hb _, Nat.zero_le _]
theorem small_prodForm {k n} (hk : 1 ≤ k) (h1 : 1 ≤ n) (hb : ∀ i, (b i).len ≤ n) (S) : (prodForm b name S).Small k n :=
  Quad.small_mul hk (len_prodLin h1 hb _) (hb _) (Nat.zero_le _)
end Products
/-- The coefficient of the product over `S` in a function of `a` bits. -/
def coef {a : ℕ} (f : (Fin a → Bit) → Bit) (S : Finset (Fin a)) : Bit := ∑ y, f y * ∏ i ∈ univ \ S, (y i + 1)
theorem sum_coef {a : ℕ} (f : (Fin a → Bit) → Bit) (y : Fin a → Bit) : ∑ S, coef f S * ∏ i ∈ S, y i = f y := by
  have e (z : Fin a → Bit) : ∑ S : Finset (Fin a), (∏ i ∈ univ \ S, (z i + 1)) * ∏ i ∈ S, y i = if y = z then 1 else 0 := by
    rw [← Gates.prod_match, prod_add, powerset_univ]; exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [coef, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, e, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
/-- A function of `a` bits, as a sum of the products `P S`. -/
def anyLin {a : ℕ} (f : Pub → (Fin a → Bit) → Bit) (P : Finset (Fin a) → Lin Pub V) : Lin Pub V :=
  (univ.toList.map fun S => (P S).scale fun π => coef (f π) S).sum
section Any
variable {a : ℕ} {f : Pub → (Fin a → Bit) → Bit} {P : Finset (Fin a) → Lin Pub V}
theorem value_anyLin {y : Fin a → Bit} (h : ∀ S, (P S).value π x = ∏ i ∈ S, y i) : (anyLin f P).value π x = f π y := by
  rw [anyLin, Lin.value_sum, List.map_map, ← sum_coef (f π) y, ← sum_map_toList]
  exact congrArg List.sum (List.map_congr_left fun S _ => by simp [h])
theorem reads_anyLin (h : ∀ S, (P S).Reads T) : (anyLin f P).Reads T := Lin.reads_sum fun l hl => by
  obtain ⟨S, -, rfl⟩ := List.mem_map.1 hl; exact (Lin.reads_scale _).2 (h S)
theorem len_anyLin : (anyLin f P).len = ∑ S, (P S).len := by
  rw [anyLin, Lin.len_sum, List.map_map, ← sum_map_toList]
  exact congrArg List.sum (List.map_congr_left fun S _ => by simp)
/-- With the constant 1 for the empty product and one bit for each other. -/
theorem len_anyLin_le (h0 : (P ∅).len = 0) (h : ∀ S, (P S).len ≤ 1) : (anyLin f P).len ≤ 2 ^ a - 1 := by
  rw [len_anyLin, ← add_sum_erase _ _ (mem_univ ∅), h0, zero_add]
  refine (sum_le_card_nsmul _ _ 1 fun S _ => h S).trans ?_
  simp
end Any

end MoulinCores.Run
