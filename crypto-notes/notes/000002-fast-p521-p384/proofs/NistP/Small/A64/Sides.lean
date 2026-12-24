import NistP.Small.Words.Halves
import NistP.Small.A64.Lanes
/-! # Helpers for the field units in halves of words -/
namespace NistP.Small.A64
open Isa NistP.Arith
variable {F : Calls}

theorem sides {m a b c d a' b' c' d' f g} (h : Lanes.Refines m a b c d f g) (e : (a, b, c, d) = (a', b', c', d')) : Lanes.Refines m a' b' c' d' f g := by
  cases e; exact h

theorem identity {m a b c d f g} (h : Lanes.Refines m a b c d f g) (l : c.elems.length = 1) (e : ∀ a, g [a] = [a]) : Lanes.Refines m a b c d f id := fun x hx => by
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 ((c.length_res m (Lanes.pick a x)).trans l)
  have := h x hx
  rwa [hz, e, ← hz] at this

open Inv in
theorem twice {n a b : ℕ} (la : ∀ y, (F.fn a y).length = 9) (lb : ∀ y, (F.fn b y).length = 9) (x : List W) :
    Fn.eval F ⟨n, [.app a (nodes 0 n) 9, .app b (nodes n 9) 9], nodes (n + 9) 9⟩ x = F.fn b (F.fn a ((List.range n).map (x.getD · 0))) := by
  have s := Fn.nodes_sat F ⟨n, [.app a (nodes 0 n) 9, .app b (nodes n 9) 9], nodes (n + 9) 9⟩ x (by simp only [wfBody, Stmt.atoms, Stmt.width, Bool.and_eq_true, all_nodes, and_true]; omega)
  have i := Fn.nodes_in F ⟨n, [.app a (nodes 0 n) 9, .app b (nodes n 9) 9], nodes (n + 9) 9⟩ x
  rw [Fn.eval]
  generalize Fn.nodes _ _ x = σ at *
  simp only [Sat, Stmt.Sat, Stmt.width, nodes_eval] at s ⊢
  rw [show seg σ 0 n = (List.range n).map (x.getD · 0) from List.map_congr_left fun k hk => by rw [Nat.zero_add, i k (List.mem_range.1 hk)]] at s
  rw [seg_of s.1 (la _), seg_of s.2.1 (lb _)]

theorem eval_first (f : Fn) (x : List W) : f.eval F ((List.range f.nIn).map (x.getD · 0)) = f.eval F x := by
  have : (List.range f.nIn).map (((List.range f.nIn).map (x.getD · 0)).getD · 0) = (List.range f.nIn).map (x.getD · 0) :=
    List.map_congr_left fun i hi => by simp [List.mem_range.1 hi]
  simp only [Fn.eval, Fn.nodes, this]

end NistP.Small.A64
