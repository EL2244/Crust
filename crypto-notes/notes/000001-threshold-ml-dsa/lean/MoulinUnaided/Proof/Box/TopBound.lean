import Common.Hops.Proof.Eval
import Common.Hops.Proof.SolverShape
import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Proof.Signer.G.TopCalls
noncomputable section
namespace MoulinUnaided.Box
open Classical Shared.Games Common Moulin.Proof.Chain
open Common.Hop (Lasts)

theorem leads_sim (G : Setup) (j adds) :
    Hop.ShapedAbove (sim G) Call.isOra Moulin.Proof.Box.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 j adds := by
  obtain ⟨-, a, b⟩ := profiles G
  refine ⟨_, _, reads_sim, a, b, fun _ _ => trivial, fun _ => ⟨fun _ _ code => ⟨fun z => z.elim, fun _ z => z.elim,
    fun t x hx => ?_⟩, fun y hy => ?_⟩⟩
  · cases x with
    | ora z => exact .inl ⟨.ora z, id, rfl, rfl, fun _ => rfl⟩
    | _ => cases hx
  · cases y with
    | ora z => exact ⟨.ora z, rfl, rfl⟩
    | _ => cases hy
end MoulinUnaided.Box
