import Ml87.Glaze.Centred.Game.Proof.Argument.Plan
import Ml87.Glaze.Common.Hops.Proof.Eval
-- A copy of `Glaze.Centred.Game.Proof.Argument.Trees` at the constants of ML-DSA-87.
/-! # Trees on a fixed table -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Hop
variable {Z δ : Type} {V : Z → Type} (g : (z : Z) → V z) {node : δ → δ → Prog Z V δ}

theorem noDraw_grow (h : ∀ l r, NoDraw (node l r)) : ∀ d x, NoDraw (HashTree.grow node d x)
  | 0, _ => trivial
  | d + 1, _ => noDraw_bind (noDraw_grow h d _) fun _ => noDraw_bind (noDraw_grow h d _) fun _ => noDraw_bind (h _ _) fun _ => trivial
theorem noDraw_climb (h : ∀ l r, NoDraw (node l r)) : ∀ d p x s, NoDraw (HashTree.climb node d p x s)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, [] => trivial
  | d + 1, p, _, _ :: s => noDraw_bind (noDraw_climb h d _ _ s) fun
    | none => trivial
    | some _ => noDraw_map _ (by split_ifs <;> exact h _ _)

/-- A leaf with its path leads to the top of the tree. -/
theorem climb_path : ∀ d (x : ℕ → δ) p, p < 2 ^ d →
    eval g (HashTree.climb node d p (x p) ((eval g (HashTree.grow node d x)).path d p)) = some (eval g (HashTree.grow node d x)).top
  | 0, x, p, h => by obtain rfl : p = 0 := by simpa using h
                     simp [HashTree.climb, HashTree.grow, HashTree.path, HashTree.top]
  | d + 1, x, p, h => by
    simp only [HashTree.grow, eval_bind, eval_pure, HashTree.path, HashTree.top]
    split_ifs with c
    · simp only [HashTree.climb, if_pos c, eval_bind, climb_path d x p c, Option.elim, eval_map]
      rfl
    · have e := climb_path d (fun i => x (2 ^ d + i)) (p - 2 ^ d) (by rw [pow_succ] at h; omega)
      rw [show 2 ^ d + (p - 2 ^ d) = p by omega] at e
      simp only [HashTree.climb, if_neg c, eval_bind, e, Option.elim, eval_map]
      rfl

end Glaze.Game.Argument
