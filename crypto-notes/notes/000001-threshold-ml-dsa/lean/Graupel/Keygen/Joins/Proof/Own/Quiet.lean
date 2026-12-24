import Graupel.Keygen.Joins.Proof.Own.Plan
import Graupel.Keygen.Links.Proof.Own.Quiet
/-! # A move that is no call of the later rounds and no pass runs alike in both games -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Common MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
theorem quiets : Quiets := fun T N C R J loads _ F Q L n _ _ _ H S hS two s x w l k k' U v v' hx ok f => by
  rw [netP, hostP, hostP, lines_repass _ l x hx, serve_map, serve_map, serve_map, serve_map, Functor.map_map]
  rcases x with x | y
  · exact .map ((link_still _ (fun _ _ => rfl) (calls_lines _ _ hx w) f (lines_effect L hS two _ x hx w v ok) k k' U).mono
      fun _ _ ⟨a, b, c, d⟩ => ⟨congrArg (·.1) a, b, by rw [a, c], d⟩)
  · exact .map ((link_still _ (fun _ _ => rfl) (calls_lines _ _ hx w) f (lines_small L _ y w v) k k' U).mono
      fun _ _ ⟨a, b, c, d⟩ => ⟨congrArg (·.1) a, b, by rw [a, c], d⟩)
end Graupel.Keygen.Links.Joins.Own
