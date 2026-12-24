import Ml87.Glaze.Moulin.Proof.Engine.FormCube
import Ml87.Glaze.Moulin.Proof.Engine.FormLastAid
import Ml87.Glaze.Moulin.Proof.Engine.FormNorm
-- A copy of `Moulin.Proof.Engine.FormLast`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (j : Party G)

attribute [local irreducible] poly co family elt Scene.weigh challenge ow own Hidden.times drawGa drawGm drawCu drawCube secrets
  closing afterCubes Nat.decidableBallLT Inner
variable {a : Draws G} {m : Field G → O} {R : Slot G → O} {t : Mid G}
theorem lastB_eq (h : Read t.D j a m R) (hl : Lanes t.D) (c : Coins G) : Alike (lastB j a m t c) (do
    let cu ← .lift drawCu
    guard (∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (cu l d + co (t.D.weigh l d (ow t.D (a.sec j)) 0) 0))
    let cb ← .lift drawCube
    guard (∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cb i - challenge c.2.2 * own (a.sec j) i) n))
    afterCubes j a m R (t.hinted j a R) c (cu + fun (l : Fin 3) (d : Fin 8) => co (t.D.weigh l d (ow t.D (a.sec j)) 0) 0)
      (cb - fun i => challenge c.2.2 * own (a.sec j) i)) := by
  unfold lastB last
  dsimp only
  refine (Alike.refl _).bind fun cu => ?_
  refine .trans (.pull (quiet_guard _) _ fun ga => .pull (quiet_guard _) _ fun u => .pull (quiet_guard _) _ fun zk =>
    .pull (quiet_guard _) _ fun r => .refl _) ((Alike.refl _).bind fun _ => ?_)
  have hc := quiet_lift (quiet_drawCube (G := G))
  refine .trans (.pull hc _ fun ga => .pull hc _ fun u => .pull hc _ fun zk => .pull hc _ fun r => .refl _)
    ((Alike.refl _).bind fun cb => ?_)
  refine .trans (.pull (quiet_guard _) _ fun ga => .pull (quiet_guard _) _ fun u => .pull (quiet_guard _) _ fun zk =>
    .pull (quiet_guard _) _ fun r => .pull (quiet_guard _) _ fun g => .refl _) ((Alike.refl _).bind fun _ => ?_)
  exact rest_eq j a m R t c h hl cu cb
theorem last_below (h : Read t.D j a m R) (hl : Lanes t.D) (c : Coins G) :
    Below (lastB j a m t c) (lastC j a m R (t.hinted j a R) c) := by
  refine (lastB_eq j h hl c).below.trans (.trans ?_ (lastC_cubes j a m R _ c).symm.below)
  refine .trans ((Below.refl _).bind fun cu => (Below.refl _).bind fun _ => ?_)
    (Below.tested quiet_drawCu quiet_drawCu _ _ _ (fun W => by convert cu_le (G := G) _ W) _)
  exact Below.tested quiet_drawCube quiet_drawCube (· - fun i => challenge c.2.2 * own (a.sec j) i) _ _
    (cube_le (G := G) _) (afterCubes j a m R (t.hinted j a R) c _)
theorem last_above (h : Read t.D j a m R) (hl : Lanes t.D) (c : Coins G) (hc : Calm t.D (a.sec j) c) :
    Below (lastC j a m R (t.hinted j a R) c) (lastB j a m t c) := by
  refine (lastC_cubes j a m R _ c).below.trans (.trans ?_ (lastB_eq j h hl c).symm.below)
  refine .trans (Below.tested' quiet_drawCu quiet_drawCu _ _ _ (fun W => by
    convert cu_ge (G := G) _ (fun l d => own_le t.D h.fits _ hc.1 l d) W) _)
    ((Below.refl _).bind fun cu => (Below.refl _).bind fun _ => ?_)
  exact Below.tested' quiet_drawCube quiet_drawCube (· - fun i => challenge c.2.2 * own (a.sec j) i) _ _
    (cube_ge (G := G) _ hc.2) (afterCubes j a m R (t.hinted j a R) c _)
end Moulin.Engine.Hiding
