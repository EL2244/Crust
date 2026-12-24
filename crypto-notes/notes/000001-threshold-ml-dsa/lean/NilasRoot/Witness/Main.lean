import NilasRoot.Witness.Statement
import NilasRoot.Proof.Leaf
/-! # The small models, computed -/
noncomputable section
namespace NilasRoot.Toy
open Classical Function Common Common.Ladder

theorem pr_of {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (Env.random ν).Pr p = (lazy ν p (fun _ => none) True).toReal := by rw [pr_lazy, win_lazy]
theorem witnesses : Witnesses := by
  refine ⟨fun weak => ⟨?_, ?_, ?_, fun _ => rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro x (_ | _) m <;> simp +contextual [Leaves, pure_def]
  · simp +contextual
  · intro c; simp [NoDraw, pure_def]
  all_goals simp [Join.broken, Join.rootTerm, Join.leafTerm, Root.forge, Leaf.forge, Challenger.adv, pr_of, Layer.run, aside, plays,
    Challenger.answer, desk, approves, both, onRoot, onLeaf, above, playLeaf, accepted, Certified, Root.asked, Forged, Pass.For, bind_def, map_def,
    pure_def, call, Prog.bind, Prog.serve, Prog.via, keeps, lazy]
theorem controls : Controls := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp +contextual
  · intro c; simp [NoDraw, pure_def]
  rotate_left
  · rintro x (_ | _) m <;> simp +contextual [Leaves, pure_def]
  · intro c; simp [NoDraw, pure_def]
  rotate_left
  · rintro x (_ | _) m <;> simp +contextual [Leaves, pure_def]
  · simp +contextual
  rotate_left
  · rintro x (_ | _) m <;> simp +contextual [Leaves, pure_def]
  · simp +contextual
  · intro c; simp [NoDraw, pure_def]
  all_goals simp [Join.broken, Join.rootTerm, Join.leafTerm, Root.forge, Leaf.forge, Challenger.adv, pr_of, Layer.run, aside, plays,
    Challenger.answer, desk, approves, both, onRoot, onLeaf, above, playLeaf, playRoot, sample, fools, accepted, Certified, Root.asked, Forged, Pass.For, bind_def, map_def,
    pure_def, call, Prog.bind, Prog.serve, Prog.via, keeps, lazy]
  rw [show (2⁻¹ : ENNReal) = ((1 / 2 : NNReal) : ENNReal) by simp]
  norm_cast; norm_num
end NilasRoot.Toy
