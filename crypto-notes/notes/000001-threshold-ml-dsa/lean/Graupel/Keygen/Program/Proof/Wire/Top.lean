import Graupel.Keygen.Program.Proof.Wire.Parts
import Graupel.Keygen.Program.Proof.Wire.Calls
import Graupel.Keygen.Program.Proof.Joined
/-! # Real messages with no dealing: the proofs -/
noncomputable section
namespace Graupel.Keygen.Program.Fixed
open Classical Common MoulinUnaided.EngineWire

/-- The adversary draws the pads, hashed inputs do not collide, tables by parts act as whole tables, and three steps lead to the network. -/
theorem compiles : Compiles := fun G α K ρ Γ Φ L A n q hG hρ hK hA => by
  intro P
  have hB := (hA.drawing Φ).bounded
  have pads := (whole_pads Φ ρ L P A).trans (hashed_le P _)
  have parts := (((open_same ρ L P (drawingParts Φ A)).serve (keeps fun _ => unif _) fun _ => none).map Prod.fst).pr (.random P.ν)
  have steps := (reals ρ P _ (calls_wired L hB)).trans (add_le_add_left ((middle ρ L K hG hρ hK hB).trans (ideals ρ L P _ hG hρ)) _)
  rw [chance_same _ (compile_same L _), wholeChance, wholeCost, Channels.prfMany]
  unfold aside at *
  linarith
theorem onWire (hF : Fits) (hG : Gives) : OnWire := fun α H T N C R n Γ Φ L A m q h hA => by
  have hρ : (rules T N C R n).Ok := fun t _ => hF _ t
  refine ((compiles _ _ _ _ Γ Φ L A m q (setup_ok h) hρ (fun _ _ _ _ => rfl) hA).trans (add_le_add_left
    (MoulinUnaided.engine_realizes_shared_drawn _ _ _ (draw H T N C R) _ _ _ (setup_ok h) (MoulinUnaided.matrix_names _ L (setup_ok h)) hρ
      (draw_right hG h.2.2.1)) _)).trans_eq ?_
  rw [reduce, ← translates]; rfl
attribute [local irreducible] Law.Calls parted drawingParts in
theorem counted : Counted := fun α H T N C R n Γ Φ L A c b k hA => by
  rw [wireMark_eq] at hA
  exact calls_shared fun x => Passes.calls_parts L _ _ _ _ (calls_drawing Φ (fun _ _ _ _ _ _ => rfl) hA _)
end Graupel.Keygen.Program.Fixed
