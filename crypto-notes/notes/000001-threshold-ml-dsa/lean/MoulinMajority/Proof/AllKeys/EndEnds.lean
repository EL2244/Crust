import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.AllKeys.EndRun
import MoulinMajority.Proof.AllKeys.EndWin
open Common.Hop Moulin.Proof.OneKey MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Box.Caps)

def routeE : Empty ⊕ Ora → Ora ⊕ Bytes | .inl e => e.elim | .inr z => spot z
def routeM : (z : Empty ⊕ Ora) → OnBytes.Cells (routeE z) → Two Nothing Ora.Ans z
  | .inl e, _ => e.elim
  | .inr z, v => OnBytes.spotted z v
theorem lazy_route (p : Prog (Empty ⊕ Ora) (Two Nothing Ora.Ans) Bool) :
    lazy OnBytes.cellLaw (p.via fun z => routeM z <$> call (routeE z)) (fun _ => none) =
      lazy (laws (toBare C).ν Ora.law) p fun _ => none :=
  tools.tables.1 _ _ _ _ _ _ _ routeE routeM p
    (by rintro (a | (a | a | a)) (b | (b | b | b)) h <;> first | exact a.elim | exact b.elim | simp_all [routeE, spot])
    (by rintro (e | (a | a | a)); exacts [e.elim, PMF.map_id _, PMF.map_id _, PMF.map_id _])
theorem ends_le : Ends := by
  intro C B
  show (Game.on (fun _ : Bytes => unif Out) (pure ((), [], fun _ => none)) (reply C fun _ => .first) ending).chance
      ((toKeys C).run B) ≤
    (Game.on Ora.law (pure ((), [])) (IdealSigner.answer (bare C) (step (bare C))) verdict).chance
      ((toBare C).run B)
  rw [comp_on, comp_on, chance_on, chance_on]
  refine le_of_le_of_eq ?_ (congrArg (fun p : PMF Bool => (p true).toReal) (lazy_route C _))
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover OnBytes.cellLaw fun G => ?_)
  refine le_of_le_of_eq ?_ (congrArg (· true) (fixed_via' G (rightOf G) (r := fun z => routeM z <$> call (routeE z))
    (fun z => by rcases z with e | z; exacts [e.elim, rfl]) _)).symm
  refine (fixed_play ..).trans_le (le_of_le_of_eq ?_ (fixed_play ..).symm)
  change avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
  rw [avg_pure, avg_pure]
  exact OneKey.val_le_lost (Fits) (Lost) (stay C G) (fun a s h => lost_fin C G a s h) (fun a s t h => last_fin C G a s t h)
    (fun x s t F F' h zero hF => step_le C G x s t F F' h zero hF) (B ()) _ _ ⟨rfl, rfl, rfl, fit_nil⟩
end MoulinMajority.AllKeys.End
