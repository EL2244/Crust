import Nesting.System
/-! One step of Lemma S1: the predicate lifts a port only from an earlier true anchor. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.Nesting
open NodeRounds CompiledLine CompiledLine.Car
variable {B K' K J I1 I2 A2 E σ Q : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [Algebra B K'] [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype J]
  [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A2] [Fintype E] [Fintype σ] [Fintype Q] {k1 k2 : ℕ}
  {S : NodeRounds.Sys F2 B K J (I1 × I2) (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q}
namespace Fmt
variable (F : Fmt K' S)
/-- The true tree: T l v says that v is a node of level l. Leaves are 0 or earlier anchors (Old), and Str holds the hashed pairs. -/
structure TrueTree (Old : F.Hash → Prop) (T : ℕ → F.Hash → Prop) (Str : F.Hash × F.Hash → Prop) : Prop where
  leaf : ∀ v, T 0 v → v = 0 ∨ Old v
  node : ∀ l v, T (l + 1) v → v = 0 ∨ ∃ x, Str x ∧ T l x.1 ∧ T l x.2 ∧ v = F.circ (F.h (F.pair 1 x))
/-- If the parent's port is the true anchor over the pair z, then the child's port is that anchor or an earlier one, or a string of
the local data collides with a string of the true chain. -/
theorem anchors_sound (one : F.one ≠ 0) {Old T Str} (tt : F.TrueTree Old T Str) {y' y s z} (a : F.Anchors y' y s)
    (hy : y = F.circ (F.h (F.pair 2 z))) (hz : T (F.da + 1) z.2) :
    y' = y ∨ Old y' ∨ Coll (F.cut ∘ F.h) (F.pair 2 (s (.inr false)).1, F.pair 2 z) ∨
      ∃ j x, Str x ∧ Coll (F.cut ∘ F.h) (F.pair 1 (s (.inl j)).1, F.pair 1 x) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  have nz : ∀ v, F.circ v ≠ 0 := fun v e => one ((Function.update_self ..).symm.trans (congrFun e F.jl))
  have co : ∀ t x x', F.circ (F.h (F.pair t x)) = F.circ (F.h (F.pair t x')) →
      F.pair t x = F.pair t x' ∨ Coll (F.cut ∘ F.h) (F.pair t x, F.pair t x') := fun t x x' e =>
    (Classical.em _).imp id fun n => ⟨n, funext fun j => by simpa [circ, cut, j.2] using congrFun e j⟩
  have inj : ∀ t x x', F.pair t x = F.pair t x' → x = x' := fun t x x' e => by
    have := fun z => congrFun (List.head_eq_of_cons_eq e) (F.two z)
    simp only [F.two.injective.extend_apply] at this
    exact Prod.ext (funext fun j => this (false, j)) (funext fun j => this (true, j))
  have dn : ∀ j : Fin (F.da + 1), T (j + 1) (F.circ (F.hp 1 (s (.inl j)))) →
      T j (F.pick (s (.inl j))) ∨ ∃ j x, Str x ∧ Coll (F.cut ∘ F.h) (F.pair 1 (s (.inl j)).1, F.pair 1 x) := fun j h => by
    obtain ⟨x, p, l, r, e⟩ := (tt.node _ _ h).resolve_left (nz _)
    refine (co 1 _ _ e).imp (fun e => ?_) fun c => ⟨j, x, p, c⟩
    rw [pick, inj _ _ _ e]; split_ifs; exacts [l, r]
  have up : ∀ j : Fin (F.da + 1), T (j + 1) (F.circ (F.hp 1 (s (.inl j)))) →
      Old y' ∨ ∃ j x, Str x ∧ Coll (F.cut ∘ F.h) (F.pair 1 (s (.inl j)).1, F.pair 1 x) := fun j => by
    induction j using Fin.induction with
    | zero => exact fun h => (dn 0 h).imp_left fun t => ((tt.leaf _ (a5 ▸ a4 ▸ t)).resolve_left (a6 ▸ nz _))
    | succ j ih => exact fun h => (dn _ h).elim (fun t => ih (a1 j ▸ t)) .inr
  rw [pick] at a7
  split_ifs at a7
  · exact .inl (a5.symm.trans a7)
  · refine .inr ((co 2 _ _ (a3.symm.trans (a7.trans hy))).elim (fun e => ?_) fun c => .inr (.inl c))
    exact (up (Fin.last _) (a2 ▸ inj _ _ _ e ▸ hz)).imp_right .inr
end Fmt
end TapeTheorems.Nesting
