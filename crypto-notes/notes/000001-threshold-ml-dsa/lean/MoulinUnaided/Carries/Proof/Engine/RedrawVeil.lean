import Moulin.Proof.Engine.RedrawVeil
import MoulinUnaided.Carries.Proof.Engine.RedrawVeilStep
import MoulinUnaided.Carries.Proof.Model.Rules
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
section
variable {σ : Type} (h : Network G σ) (g : Option (Kept G) × σ → ℝ≥0∞) (s : σ)
attribute [local irreducible] flat
theorem pays_stagedC (x : FirstDraws G) : pays h g (stagedC 3 D j x) s = mean (lawD (G := G) true flat) fun u =>
    overLists (g (none, s)) fun a =>
      afterC (h := h) D j g s x.loose (fun res _ => cellsOf a.n.known - cellsOf res) a u := by
  have e : stagedC 3 D j x = OptionT.lift (secrets j (.around 3.2 0)) >>= fun _ =>
      OptionT.lift (family fun _ : Fin 1 => hard (G := G) 1) >>= fun _ =>
      OptionT.lift (family fun _ : Fin 1 => hard (G := G) 1) >>= fun _ =>
      OptionT.lift (family fun _ : Fin 176 => hard (G := G) 1) >>= fun _ =>
      OptionT.lift (flat : PartyProg G _) >>= fun u => D.formedC (samples3 j u) j x := by
    unfold stagedC
    simp only [show ¬ (3 : ℕ) < 1 by decide, show ¬ (3 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 3 by decide, if_false]
    congr 1
  have hard : Quiet (hard (G := G) 1) := .elt _ (.draw _)
  rw [e]
  simp only [pays_lift h g (.secrets ..), pays_lift h g (.family fun _ => hard), pays_lift h g .flat, Base.mean_const]
  refine Hop.mean_ext _ fun u => ?_
  rw [formed_eqC, pays_lists]
  refine congrArg (overLists _) (funext fun a => ?_)
  exact congrArg (fun z => pays h g (rearC D j a (a.msg D j (samples3 j u)) (a.rem D (samples3 j u)) (fun _ => z) x.loose) s)
    (funext fun v : Spot => cell_sub _ _ v.2)
theorem pays_veilC (u : Secrets) (x : FirstDraws G) : pays h g (veilC u D j x) s = mean (lawD (G := G) true flat) fun y =>
    overLists (g (none, s)) fun a =>
      afterC (h := h) D j g s u.2 (fun _ R v => u.1 v - cell (R (.ph v.1)) v.2) a y :=
  (pays_lift h g .flat _ s).trans (Hop.mean_ext _ fun _ => pays_lists h g _ s)
theorem staged_veilC (l : Inputs) :
    mean (lawD (G := G) true flat) (fun u => overLists (g (none, s)) fun a =>
      afterC (h := h) D j g s l (fun res _ => cellsOf a.n.known - cellsOf res) a u) =
    mean (unif (Spot → Fq)) fun z => mean (lawD (G := G) true flat) fun y => overLists (g (none, s)) fun a =>
      afterC (h := h) D j g s l (fun _ R v => z v - cell (R (.ph v.1)) v.2) a y := by
  simp only [overLists_mean]
  refine (congrArg (overLists _) (funext fun a => after_bareC D j a g s l _)).trans ?_
  refine (overLists_cells _ fun a z => mean (lawD (G := G) true flat)
    (afterC (h := h) D j g s l (fun res _ => z - cellsOf res) a)).trans ?_
  refine congrArg (overLists _) (funext fun a => ?_)
  refine Eq.trans ?_ (Hop.mean_ext _ fun z => (after_bareC D j a g s l _).symm)
  refine (Base.mean_comm ..).trans (Eq.trans ?_ (Base.mean_comm ..))
  refine Hop.mean_ext _ fun u => Eq.trans ?_ (rear_shiftC D j a.bare g s l _ _)
  refine Eq.trans (mean_flat_add (cellsOf (a.bare.rem D (samples3 j u))) _).symm ?_
  simp only [afterC, add_sub_cancel_right]
end
attribute [local irreducible] drawHid drawLoose prior
theorem same_veilC : Same true (OptionT.lift (drawn j) >>= stagedC 3 D j).run
    (OptionT.lift drawHid >>= fun u => OptionT.lift (drawn j) >>= veilC u D j).run := fun _ h s => Base.ext_mean fun g => by
  refine (pays_lift h g (.drawn j) _ s).trans (Eq.trans ?_ (pays_lift h g quiet_drawHid _ s).symm)
  simp only [pays_lift h g (.drawn j), pays_stagedC, pays_veilC, Base.mean_const]
  rw [mean_loose j fun l => mean (lawD (G := G) true flat) fun u => overLists (g (none, s)) fun a =>
    afterC (h := h) D j g s l (fun res _ => cellsOf a.n.known - cellsOf res) a u, mean_drawHid,
    Base.mean_comm (unif (Spot → Fq))]
  exact Hop.mean_ext _ fun l => staged_veilC D j h g s l
theorem worth_veilC {σ : Type} (h : Network G σ) (s : σ) (g : Kept G → σ → ℝ≥0∞) : worth true h (D.run j (stagedC 3)) s g =
    mean prior fun u => worth true h (D.run j (veilC u)) s g := by
  simp only [worth_scene_run]
  rw [(same_veilC D j).worth, worth_quiet_bind _ _ _ quiet_drawHid, law_drawHid]
end Moulin.Engine.Redraw
