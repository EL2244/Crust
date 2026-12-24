import Moulin.Proof.Engine.FormHopB
import MoulinUnaided.Carries.Proof.Engine.FormHopA
open Common
noncomputable section
namespace Moulin.Engine.Hiding.Hop
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] family elt hidden each poly drawYm drawCu drawGa drawGm drawCover

attribute [local irreducible] co onCo Scene.exchange Scene.productsC Scene.middle last toss pos Coin.unif flat

theorem midB_drawC {pad : O} (x : FirstDraws G) {q : PartyProg G (Fin 3 → Fin 256 → ℤ)} (hq : Quiet q) :
    Alike (midBC D j pad x (.lift q)) (OptionT.lift q >>= fun ym => midBC D j pad x (pure ym)) := by
  unfold midBC
  simp only [pure_bind]
  have h := quiet_lift hq
  exact Alike.pull h _ fun g => Alike.pull h _ fun c => Alike.pull h _ fun r => Alike.pull h _ fun _ => .refl _
def tailMC (x : FirstDraws G) (k : Hidden strides) (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O)
    (m : Field G → O) : Steps G (Kept G) :=
  D.exchange j 1 { body.ring := m } >>= fun r => midBC r.2 j (Engine.padOf r.1.held) x (pure ym) >>= fun t =>
    toss >>= last j x m t k cu gm
attribute [local irreducible] midBC
theorem late_drawsC (a : Draws G) (m : Field G → O) : Alike (OptionT.lift drawYm >>= fun ym => OptionT.lift drawCu >>= fun cu =>
    OptionT.lift drawGa >>= fun ga => OptionT.lift drawGm >>= fun uG => tailMC D j (a.sec j) a.k ym cu (masks cu ga uG) m)
    (D.exchange j 1 { body.ring := m } >>= fun r => tailBC r.2 j (Engine.padOf r.1.held) a m) := by
  have hY := quiet_lift (quiet_drawYm (G := G)); have hC := quiet_lift (quiet_drawCu (G := G))
  have hA := quiet_lift (quiet_drawGa (G := G)); have hM := quiet_lift (quiet_drawGm (G := G))
  unfold tailMC tailBC lastB
  refine Alike.symm ?_
  refine (Alike.pull hY _ fun r : Got G × Scene G =>
    ((midB_drawC r.2 j _ quiet_drawYm).bind fun _ => .refl _).trans (.of_eq (bind_assoc _ _ _))).trans ?_
  refine (Alike.refl _).bind fun ym => ?_
  refine (Alike.pull hC _ fun r => Alike.pull hC _ fun t => Alike.pull hC _ fun c => .refl _).trans ((Alike.refl _).bind fun cu => ?_)
  refine (Alike.pull hA _ fun r => Alike.pull hA _ fun t => Alike.pull hA _ fun c => .refl _).trans ((Alike.refl _).bind fun ga => ?_)
  exact Alike.pull hM _ fun r => Alike.pull hM _ fun t => Alike.pull hM _ fun c => .refl _
theorem form_bC : Alike (formAC D j) (formBC D j) := by
  simp only [formA_eqC, formBC, draws, bind_assoc, pure_bind]
  refine Alike.bind (.refl _) fun n => Alike.bind (.refl _) fun b => Alike.bind (.refl _) fun c =>
    Alike.bind (.refl _) fun loose => Alike.bind_of ends_covers fun k hk => ?_
  have hf := quiet_lift (quiet_flat (G := G))
  have inside : ∀ T : (Field G → O) → _ → _ → _ → _ → Steps G (Kept G), Alike (OptionT.lift flat >>= fun u =>
      OptionT.lift drawYm >>= fun ym => OptionT.lift drawCu >>= fun cu => OptionT.lift drawGa >>= fun ga =>
        OptionT.lift drawGm >>= fun uG => T u ym cu ga uG) (OptionT.lift drawYm >>= fun ym => OptionT.lift drawCu >>= fun cu =>
      OptionT.lift drawGa >>= fun ga => OptionT.lift drawGm >>= fun uG => OptionT.lift flat >>= fun u => T u ym cu ga uG) :=
    fun T => (Alike.swap hf _ _).trans <| (Alike.refl _).bind fun ym => (Alike.swap hf _ _).trans <|
      (Alike.refl _).bind fun cu => (Alike.swap hf _ _).trans <| (Alike.refl _).bind fun ga => Alike.swap hf _ _
  refine (inside _).trans (Alike.trans ?_ ((inside fun u ym cu ga uG => tailMC D j (sec j n b c loose) k ym cu
    (masks cu ga uG) (D.first (sec j n b c loose) (padded u 0))).symm.trans ((Alike.refl _).bind fun u =>
      late_drawsC D j ⟨n, b, c, loose, k, u⟩ _)))
  refine (Alike.refl _).bind fun ym => (Alike.refl _).bind fun cu => (Alike.refl _).bind fun ga =>
    Alike.bind_of ends_drawGm fun uG hu => ?_
  refine Alike.trans (.of_eq (bind_congr fun u => ?_)) (Alike.law quiet_flat quiet_flat _
    (flat_shift _ (In_padOf D (sec j n b c loose) hk ym cu ga hu) (funext fun f => by
      rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)) _)
  rw [← first_pad]
  rfl
end Moulin.Engine.Hiding.Hop
