import Enrol.Statement.Deal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpolation through the nodes of a deal, and the claims that the key arrives. -/

namespace Enrol

open Polynomial Finset

variable {F P Q : Type} [Field F] [DecidableEq P] [DecidableEq Q]

theorem none_notMem_map (B : Finset Q) : (none : Option Q) ∉ B.map Function.Embedding.some := by
  simp

theorem card_nodes (B : Finset Q) : (nodes B).card = B.card + 1 := by
  rw [nodes, card_insert_of_notMem (none_notMem_map B), card_map]

theorem none_mem_nodes (B : Finset Q) : (none : Option Q) ∈ nodes B := by simp [nodes]

theorem some_mem_nodes {B : Finset Q} {b : Q} (hb : b ∈ B) : some b ∈ nodes B := by
  simp [nodes, hb]

namespace Committee

variable (com : Committee F Q)

theorem injOn_nodes : Set.InjOn (nodePt com.y) (nodes com.B) := by
  intro o ho o' ho' h
  simp only [Finset.mem_coe, nodes, Finset.mem_insert, Finset.mem_map,
    Function.Embedding.some_apply] at ho ho'
  rcases ho with rfl | ⟨b, hb, rfl⟩ <;> rcases ho' with rfl | ⟨b', hb', rfl⟩
  · rfl
  · simp only [nodePt, Option.elim_none, Option.elim_some] at h
    exact absurd h.symm (com.y_ne b' (com.B_sub hb'))
  · simp only [nodePt, Option.elim_none, Option.elim_some] at h
    exact absurd h (com.y_ne b (com.B_sub hb))
  · simp only [nodePt, Option.elim_some] at h
    rw [com.y_inj (com.B_sub hb) (com.B_sub hb') h]

theorem card_nodes_eq : (nodes com.B).card = com.T' := by rw [card_nodes, com.B_card]

theorem degree_poly (a : F) (v : Q → F) : (com.poly a v).degree < com.T' := by
  have h := Lagrange.degree_interpolate_lt (nodeVal a v) com.injOn_nodes
  rw [com.card_nodes_eq] at h
  exact h

theorem poly_eval_zero (a : F) (v : Q → F) : (com.poly a v).eval 0 = a := by
  have h := Lagrange.eval_interpolate_at_node (nodeVal a v) com.injOn_nodes (none_mem_nodes com.B)
  simpa [nodePt, nodeVal, poly] using h

theorem poly_eval_base (a : F) (v : Q → F) {b : Q} (hb : b ∈ com.B) :
    (com.poly a v).eval (com.y b) = v b := by
  have h := Lagrange.eval_interpolate_at_node (nodeVal a v) com.injOn_nodes (some_mem_nodes hb)
  simpa [nodePt, nodeVal, poly] using h

theorem poly_eval (a : F) (v : Q → F) (k : Q) :
    (com.poly a v).eval (com.y k) = v k + com.offset a v k := by
  simp only [poly, offset, weight, Lagrange.interpolate_apply, nodes, sum_insert (none_notMem_map com.B), sum_map, Function.Embedding.some_apply, nodeVal,
    Option.elim_none, Option.elim_some, eval_add, eval_finsetSum, eval_mul, eval_C]
  rw [sum_congr rfl fun b _ => mul_comm (v b) _]
  ring

theorem offset_base (a : F) (v : Q → F) {b : Q} (hb : b ∈ com.B) : com.offset a v b = 0 := by
  have h := com.poly_eval a v b
  rw [com.poly_eval_base a v hb] at h
  linear_combination -h

/-- A polynomial of degree below `T'` is the deal polynomial of its own values at the nodes. -/
theorem poly_of_eval {g : F[X]} (hg : g.degree < com.T') {a : F} {v : Q → F} (h0 : g.eval 0 = a)
    (hB : ∀ b ∈ com.B, g.eval (com.y b) = v b) : com.poly a v = g := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq (nodeVal a v) com.injOn_nodes
    (by rw [com.card_nodes_eq]; exact hg) ?_
  intro o ho
  simp only [nodes, Finset.mem_insert, Finset.mem_map, Function.Embedding.some_apply] at ho
  rcases ho with rfl | ⟨b, hb, rfl⟩
  · simpa [nodePt, nodeVal] using h0
  · simpa [nodePt, nodeVal] using hB b hb

/-- Pads that lie on a polynomial of degree below `T'` through the share give zero offsets. -/
theorem offset_of_eval {g : F[X]} (hg : g.degree < com.T') {a : F} {v : Q → F} (h0 : g.eval 0 = a)
    (hB : ∀ b ∈ com.B, g.eval (com.y b) = v b) {k : Q} (hk : g.eval (com.y k) = v k) :
    com.offset a v k = 0 := by
  have h := com.poly_eval a v k
  rw [com.poly_of_eval hg h0 hB, hk] at h
  linear_combination -h

theorem poly_add (a a' : F) (v v' : Q → F) :
    com.poly (a + a') (v + v') = com.poly a v + com.poly a' v' := by
  have h : nodeVal (a + a') (v + v') = nodeVal a v + nodeVal a' v' := by
    funext o; cases o <;> rfl
  simp only [poly, h, map_add]

theorem offset_add (a a' : F) (v v' : Q → F) (k : Q) :
    com.offset (a + a') (v + v') k = com.offset a v k + com.offset a' v' k := by
  simp only [offset, Pi.add_apply, mul_add, sum_add_distrib]
  ring

end Committee

theorem sum_lag {x : P → F} (hx : Function.Injective x) {S : Finset P} {g : F[X]}
    (hg : g.degree < S.card) : ∑ j ∈ S, lag x S j * g.eval (x j) = g.eval 0 := by
  conv_rhs => rw [Lagrange.eq_interpolate hx.injOn hg]
  simp [lag, weight, Lagrange.interpolate_apply, eval_finsetSum, mul_comm]

theorem degree_newPoly (com : Committee F Q) (x : P → F) (S : Finset P) (f : F[X]) (v : Q → P → F) :
    (newPoly com x S f v).degree < com.T' := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.mpr (com.degree_poly _ _))

theorem arrives : Arrives := by
  intro F P Q _ _ _ com x hx T f S v hf hS
  have hfS : f.degree < S.card := lt_of_lt_of_le hf (by exact_mod_cast hS)
  refine ⟨fun j => ⟨com.degree_poly _ _, com.poly_eval_zero _ _, fun b hb => com.poly_eval_base _ _ hb⟩,
    fun j k => com.poly_eval _ _ k, fun j b hb => com.offset_base _ _ hb, degree_newPoly com x S f v,
    ?_, ?_, ?_⟩
  · simp only [newPoly, eval_finsetSum, eval_mul, eval_C, dealOf, com.poly_eval_zero]
    exact sum_lag hx hfS
  · intro b hb
    simp only [newOffset, offsetOf, com.offset_base _ _ hb, mul_zero, sum_const_zero]
  · intro k
    simp only [newOffset, newPoly, eval_finsetSum, eval_mul, eval_C, dealOf, com.poly_eval, offsetOf,
      ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring

theorem arrivesOpen : ArrivesOpen := by
  intro F P Q _ _ _ com x hx T f S O p hf hS
  obtain ⟨-, -, -, -, h0, -, hk⟩ := arrives F P Q com x hx T f S (openPads O p) hf hS
  refine ⟨h0, fun k => ?_⟩
  rw [← hk k, sum_filter]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : k ∈ O j <;> simp [openPads, h]

theorem rebuilds : Rebuilds := by
  intro F P Q _ _ _ com x hx T f S O p hf hS K hK hc
  obtain ⟨h0, hk⟩ := arrivesOpen F P Q com x hx T f S O p hf hS
  have e := Lagrange.eq_interpolate (f := newPoly com x S f (openPads O p)) (com.y_inj.mono hK)
    (lt_of_lt_of_le (degree_newPoly com x S f _) (by exact_mod_cast hc))
  rw [← h0, e, Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [claimed, hk k, eval_mul, eval_C, weight, mul_comm]

end Enrol
