import Refine.Glaze.Carried
import Refine.Glaze.Proof.Recoded.Top
/-! # Proofs in the crate's bytes -/
namespace Refine.Glaze.Carried
open Play

theorem vetted : Play.Vetted := fun Y g H tree row h X k r s d x B => by
  intro b hb hn hw
  have e : str d = List.ofFn (Glaze.Game.narrow d) ++ (str d).drop 48 := by
    refine ((List.take_append_drop 48 (str d)).symm.trans ?_)
    refine congrArg (· ++ _) (List.ext_getElem (by rw [List.length_take, str_length, List.length_ofFn]; rfl) fun n _ _ => ?_)
    rw [List.getElem_take, List.getElem_ofFn]
    exact List.getElem_ofFn ..
  rw [e, leafList, Play.sameForm.2 Y.G _ r s _ _ x tree rfl rfl rfl rfl rfl rfl]
  exact Argument.verdict Y.G H _ (argued g) b s.shown _ x _ B row h hb hn hw
theorem recoded : Play.Recoded ∧ Play.Vetted := ⟨recoded_of handles fun Y K g pub dealt s t c hg k sim i S x hx => by
  cases x <;> first
    | exact sees_pool Y K g pub dealt s t c hg k sim i S _ rfl | exact sees_block Y K g pub dealt s t c hg k sim i S _ rfl | exact (hx rfl).elim,
  vetted⟩

end Refine.Glaze.Carried
