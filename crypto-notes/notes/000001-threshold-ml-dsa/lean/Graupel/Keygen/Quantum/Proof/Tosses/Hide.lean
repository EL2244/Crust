import Graupel.Keygen.Quantum.Proof.Tosses.HideReal
/-! # Late openings are hidden -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical
open Graupel.Keygen.Quantum (Opens)

theorem hides (h : Opens) : Hides := fun P Φ A q d k n u few => by
  obtain ⟨B, gain, same⟩ := acts_layer (o' := (· matches .ask ..)) (strict := False) (fun _ => unif _) (boxed Φ) u few
    (fun _ => ⟨rfl, fun _ => ⟨_, rfl⟩⟩) (fun _ => ⟨two_pos, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
    fun _ _ _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have near := h P.Rnd (Lab P) (Pairs P (Lab P)) (fun _ => unif _) B (gains P q d k n)
    (cast (congrArg (Gains.Bounds _ · B) (funext fun x => by cases x <;> rfl)) gain)
  rw [← same, ← same] at near
  exact (Real.sqrt_le_sqrt (real_le.trans named_le)).trans (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left late_le _) le_rfl near)
end MoulinUnaided.EngineWire.Tosses.Lifted
