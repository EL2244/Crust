import Block.Engine.Proof.BaseSame
import Block.Engine.Proof.RedrawVeilStep
open Common Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.ext_mean)
export Moulin.Engine (cell_sub)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
section
variable {σ : Type} (h : Network G σ) (g : Option (Kept G) × σ → ℝ≥0∞) (s : σ)
attribute [local irreducible] flat
theorem pays_staged (x : FirstDraws G) : pays h g (staged 3 D j x) s = mean (lawD (G := G) true flat) fun u =>
    overLists D.L.block (g (none, s)) fun a =>
      after (h := h) D j g s x.loose (fun res _ => cellsOf a.n.known - cellsOf res) a u := by
  have e : staged 3 D j x = OptionT.lift (secrets j (.around 3.2 0)) >>= fun _ =>
      OptionT.lift (family fun _ : Fin 1 => hard (G := G) 1) >>= fun _ =>
      OptionT.lift (family fun _ : Fin 1 => hard (G := G) 1) >>= fun _ =>
      OptionT.lift (family fun _ : Fin 656 => hard (G := G) 1) >>= fun _ =>
      OptionT.lift (flat : PartyProg G _) >>= fun u => D.formed (samples3 j u) j x := by
    unfold staged
    simp only [show ¬ (3 : ℕ) < 1 by decide, show ¬ (3 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 3 by decide, if_false]
    congr 1
  have hard : Quiet (hard (G := G) 1) := .elt _ (.draw _)
  rw [e]
  simp only [pays_lift h g (.secrets ..), pays_lift h g (.family fun _ => hard), pays_lift h g .flat, Base.mean_const]
  refine Hop.mean_ext _ fun u => ?_
  rw [formed_eq, pays_lists]
  refine congrArg (overLists _ _) (funext fun a => ?_)
  exact congrArg (fun z => pays h g (rear D j a (a.msg D j (samples3 j u)) (a.rem D (samples3 j u)) (fun _ => z) x.loose) s)
    (funext fun v : Spot => cell_sub _ _ v.2)
theorem pays_veil (u : Secrets) (x : FirstDraws G) : pays h g (veil u D j x) s = mean (lawD (G := G) true flat) fun y =>
    overLists D.L.block (g (none, s)) fun a =>
      after (h := h) D j g s u.2 (fun _ R v => u.1 v - cell (R (.ph v.1)) v.2) a y :=
  (pays_lift h g .flat _ s).trans (Hop.mean_ext _ fun _ => pays_lists h g _ s)
theorem staged_veil (l : Inputs) :
    mean (lawD (G := G) true flat) (fun u => overLists D.L.block (g (none, s)) fun a =>
      after (h := h) D j g s l (fun res _ => cellsOf a.n.known - cellsOf res) a u) =
    mean (unif (Spot → Fq)) fun z => mean (lawD (G := G) true flat) fun y => overLists D.L.block (g (none, s)) fun a =>
      after (h := h) D j g s l (fun _ R v => z v - cell (R (.ph v.1)) v.2) a y := by
  simp only [overLists_mean]
  refine (congrArg (overLists _ _) (funext fun a => after_bare D j a g s l _)).trans ?_
  refine (overLists_cells _ fun a z => mean (lawD (G := G) true flat)
    (after (h := h) D j g s l (fun res _ => z - cellsOf res) a)).trans ?_
  refine congrArg (overLists _ _) (funext fun a => ?_)
  refine Eq.trans ?_ (Hop.mean_ext _ fun z => (after_bare D j a g s l _).symm)
  refine (Base.mean_comm ..).trans (Eq.trans ?_ (Base.mean_comm ..))
  refine Hop.mean_ext _ fun u => Eq.trans ?_ (rear_shift D j a.bare g s l _ _)
  refine Eq.trans (mean_flat_add (cellsOf (a.bare.rem D (samples3 j u))) _).symm ?_
  simp only [after, add_sub_cancel_right]
end
def drawHid : PartyProg G Secrets := do pure (← Coin.unif (Spot → Fq), ← drawLoose)
attribute [local irreducible] drawLoose Quiet in
theorem quiet_drawHid : Quiet (drawHid (G := G)) := (Quiet.unif _).bind fun _ => quiet_drawLoose.bind fun _ => .pure _
theorem mean_drawHid (φ : Secrets → ℝ≥0∞) : mean (lawD (G := G) true drawHid) φ =
    mean (unif (Spot → Fq)) fun z => mean (lawD (G := G) true drawLoose) fun l => φ (z, l) := by
  simp only [drawHid, lawD_bind, Base.mean_bind, lawD_pure, Base.mean_pure, lawD_unif]
theorem law_drawHid : lawD (G := G) true drawHid = prior := Base.ext_mean fun φ => by
  rw [mean_drawHid, mean_prior (G := G)]
attribute [local irreducible] drawHid drawLoose prior
theorem same_veil : Same true (OptionT.lift (drawn j D.L.block) >>= staged 3 D j).run
    (OptionT.lift drawHid >>= fun u => OptionT.lift (drawn j D.L.block) >>= veil u D j).run := fun _ h s => Base.ext_mean fun g => by
  refine (pays_lift h g (.drawn j) _ s).trans (Eq.trans ?_ (pays_lift h g quiet_drawHid _ s).symm)
  simp only [pays_lift h g (.drawn j), pays_staged, pays_veil, Base.mean_const]
  rw [mean_loose j fun l => mean (lawD (G := G) true flat) fun u => overLists D.L.block (g (none, s)) fun a =>
    after (h := h) D j g s l (fun res _ => cellsOf a.n.known - cellsOf res) a u, mean_drawHid,
    Base.mean_comm (unif (Spot → Fq))]
  exact Hop.mean_ext _ fun l => staged_veil D j h g s l
theorem worth_veil {σ : Type} (h : Network G σ) (s : σ) (g : Kept G → σ → ℝ≥0∞) : worth true h (D.run j (staged 3)) s g =
    mean prior fun u => worth true h (D.run j (veil u)) s g := by
  simp only [worth_scene_run]
  rw [(same_veil D j).worth, worth_quiet_bind _ _ _ quiet_drawHid, law_drawHid]
end MoulinBlock.Engine.Redraw
