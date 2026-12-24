import Aggregate.Circuit.Proof.Fidelity.OpenPin
open Aggregate.Iop.Inner.Tables

open Finset

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame

def PinnedSizedStmt : Prop :=
  ∀ c ∈ [Pins.c8, Pins.c10, Pins.c12].zip pinnedClasses, ∀ l s msg, ∀ k : Ran.Class,
    k.treeTag = 1 → k.leaf = 1 → k.node = 2 → Sized c.1.sched k (pinnedInner c.2 columnsC1 l s msg)

def shapeOf (c : Code) (len : ℕ) : ℕ × List ℕ × ℕ :=
  let b := capBits c.queries (c.logMsg + c.rate)
  (b, List.replicate (c.logMsg + c.rate - b) 1, len)

def shapesOf (P : Pins) (n₁ n₂ n₃ : ℕ) : List (ℕ × List ℕ × ℕ) :=
  [shapeOf P.c₀ n₁, shapeOf P.c₁ n₂, shapeOf P.c₁ n₃] ++
    (P.levels.zip (P.bounds.filterMap Boundary.next)).map fun x => shapeOf x.2 (4 * 2 ^ x.1.fold)

theorem sizes_tail (Z : Statement) :
    (Ran.sizes Z).tail = shapesOf Z.pins Z.ids₁.card Z.M.ids₂.card Z.M.ids₃.card := by
  simp only [Ran.sizes, trees, proofTree, shapesOf, shapeOf, capBits, Nat.log2_eq_log_two,
    List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.tail_cons,
    List.map_map, List.cons.injEq, true_and]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (Z.pins.levels.zip _), List.map_map]
  rfl

theorem sized_of {S : Sched} {k : Ran.Class} {Z : Statement} {n₂ : ℕ} (hk : S.tag = k.treeTag ∧ S.dl = k.leaf ∧
    S.dn = k.node) (h₁ : Z.ids₁ = columnsC1) (h : Z.M.ids₂ = range n₂ ∧ Z.M.ids₃ = Ico 64 103)
    (hs : ∀ j < 5, (shapesOf Z.pins 63 n₂ 39)[j]? = some (capBits (S.tree (j + 1)).2.1 (S.tree (j + 1)).1,
      List.replicate ((S.tree (j + 1)).1 - capBits (S.tree (j + 1)).2.1 (S.tree (j + 1)).1) 1,
      (S.tree (j + 1)).2.2)) : Sized S k Z := by
  refine ⟨hk.1, hk.2.1, hk.2.2, fun i h1 h5 => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have e := sizes_tail Z
  rw [h₁, h.1, h.2, card_range, Nat.card_Ico, show columnsC1.card = 63 by decide] at e
  rw [← List.getElem?_tail, e]
  exact hs j (by omega)

theorem pinned_sized : PinnedSizedStmt := by
  intro c hc l s msg k h1 h2 h3
  simp only [pinnedClasses, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact sized_of ⟨h1.symm, h2.symm, h3.symm⟩ rfl (columns_of tabs8 l.bm s 28 (by decide +kernel))
      (show ∀ j < 5, (shapesOf pins8 63 28 39)[j]? = _ by decide +kernel)
  · exact sized_of ⟨h1.symm, h2.symm, h3.symm⟩ rfl (columns_of tabs10 l.bm s 56 (by decide +kernel))
      (show ∀ j < 5, (shapesOf pins10 63 56 39)[j]? = _ by decide +kernel)
  · exact sized_of ⟨h1.symm, h2.symm, h3.symm⟩ rfl (columns_of tabs12 l.bm s 56 (by decide +kernel))
      (show ∀ j < 5, (shapesOf pins12 63 56 39)[j]? = _ by decide +kernel)

end Aggregate.Iop.Fidelity.Opening
