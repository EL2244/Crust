import Graupel.Keygen.Links.Proof.Cut.One
import Graupel.Keygen.Links.Proof.Cut.Two
import Graupel.Keygen.Links.Proof.Cut.Three
import Graupel.Keygen.Links.Proof.Cut.Calls
import Graupel.Keygen.Links.Proof.Cut.Guard
import Graupel.Keygen.Program.Proof.Wire.Calls
/-! # An adversary that cuts sides by session gives one in the engine's network

This follows MoulinUnaided.Proof.Active.EngineTop, with a side named by its session and the fixed matrices at the start. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.BySession
open Common Common.Channels Moulin.Engine Classical Function Graupel.Keygen.Program
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {Γ : Suite G}

/-- On a random function of plain inputs, the game by parts is below the engine's network, but for the guesses. -/
theorem toNetwork (K : Rest G α) (ρ : Rules G) (L : Limits) {B : Asker K.face Γ α} {n q} (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K)
    (hB : EngineWire.Asks B n q) : (Env.random (K.after ρ.lay).ν).Pr (aside (fun _ => unif _) (openParts ρ L (K.after ρ.lay) B)) ≤
      (Engine.Shared.game (naming L G) ρ (K.after ρ.lay)).chance (compileParts L B) + guesses Γ n q := by
  rw [aside, (((Fixed.open_same ρ L _ B).serve _ _).map _).pr _, chance_same _ (Fixed.compile_same L B)]
  exact (Fixed.reals ρ _ _ (Fixed.calls_wired L hB.bounded)).trans (add_le_add_left
    ((Fixed.middle ρ L K hG hρ hK hB.bounded).trans (Fixed.ideals ρ L (K.after ρ.lay) _ hG hρ)) _)
theorem asks_guarded {F : Face G} (Φ : Wider Γ) {A : Cutter F Γ α} {n q} (h : Asks A n q) : EngineWire.Asks (guarded Φ A) n q :=
  ⟨calls_guarded Φ (fun _ _ _ _ _ _ => rfl) fun x => (h.messages x).of_le fun y => by
      rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
    calls_guarded Φ (fun _ _ _ _ _ _ => rfl) fun x => (h.hashes x).of_le fun y => by
      rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id, h.tosses⟩
end MoulinUnaided.EngineWire.Apart.BySession
namespace Graupel.Keygen.Links.Cut
open Common Common.Channels MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Apart.BySession
attribute [local irreducible] game gameOne gameTwo gameThree Program.Fixed.openParts guarded Program.Fixed.compileParts
  EngineWire.guesses Prog.Below Prog.Calls aside Env.Pr in
theorem compiles : Compiles := fun G α K ρ Γ Φ L A n q hG hρ hK hA => by
  intro P
  let E := Env.random P.ν
  have b := Apart.guess _ _ _ _ (OneKey.tabled E (Handle G × In G) (Γ.Tag × Moulin.Engine.Dealt)) _ _ (fewTests Φ ρ L P hA)
  rw [OneKey.pr_tabled, OneKey.pr_tabled, Nat.cast_mul, Nat.cast_ofNat] at b
  have c := (Apart.fixed _ _ _ _ E ((gameTwo Φ ρ L P A).via Apart.refuse) (gameThree Φ ρ L P A) fun _ => follows Φ hρ A).trans
    ((Apart.below_aside E (fromThree Φ ρ L P A)).trans (toNetwork K ρ L hG hρ hK (asks_guarded Φ hA)))
  exact ((Apart.below_aside E (toOne Φ ρ L P A)).trans (toTwo ρ L P E Φ A)).trans (b.trans (add_le_add_left c _))
theorem sameMoves : SameMoves := fun _ _ _ _ Φ _ _ _ ho h => law_guarded Φ ho h
end Graupel.Keygen.Links.Cut
