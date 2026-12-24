import Moulin.Proof.Engine.FormStageHard
import MoulinUnaided.Carries.Proof.Engine.FormStageFormed
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.productsC Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b covers toss opening Scene.dealing Scene.carried Scene.term Scene.keeps Scene.η Scene.ct Common.Coin.unif nth Form.on Scene.pairs
attribute [local irreducible] Ops.runC Accepts flat

variable (n n' : Fin 176 → O) (b b' : Fin 4 → O) (c c' : Fin 44 → O) (loose : Inputs)
theorem whole_fromC (n : Hidden fun _ : Fin 176 => 1) (b : Hidden fun _ : Fin 4 => 1) (c : Hidden fun _ : Fin 44 => 16) :
    Ops.wholeC D ⟨id, hintFrom n, hintFrom b, hintFrom c⟩ j (n.known + (q : ℤ) • n') (b.known + b') (c.known + c') =
      OptionT.lift drawLoose >>= fromHiddenC D j n b c (hardSamples D j n' b' c') := by
  unfold Ops.wholeC fromHiddenC
  dsimp only [id]
  refine bind_congr fun loose => bind_congr fun k => bind_congr fun cuL => bind_congr fun cu => bind_congr fun _ =>
    bind_congr fun u => congrArg (Ops.runC D _ j) ?_
  have hr (i : Fin 176) : cen π0 (pos Q (D.s.a i * (sec j n.known b.known c.known loose).w .sk +
      (sec j n.known b.known c.known loose).nz i + hardSamples D j n' b' c' (.ct i))) =
      res D (sec j (n.known + (q : ℤ) • n') (b.known + b') (c.known + c') loose) i :=
    congrArg (fun y => cen π0 (pos Q y)) (upload_arg D j _ _ _ _ _ _ loose i)
  simp only [hr, first_hard, shares_hard]
  rfl
end Moulin.Engine.Hiding
