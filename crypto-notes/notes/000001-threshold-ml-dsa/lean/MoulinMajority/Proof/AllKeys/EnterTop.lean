import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.AllKeys.EnterEnd
import MoulinMajority.Proof.AllKeys.EnterLast
import MoulinMajority.Proof.AllKeys.EnterOpen
import MoulinMajority.Proof.AllKeys.EnterUse
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
open Common.Hop (fixed_bind fixed_map fixed_pure chance_on comp_on)
open Moulin.Proof.OneKey (spot spotted Cells cellLaw lazy_spot lazy_le_cover fixed_via' fixed_play val_le_lost)
open scoped ENNReal
variable (C : Caps)

theorem enter_step (G : (z : Ora ⊕ Bytes) → Cells z) (x : Call) (l : List KeyState) (t : (toKeys C).σ × Store)
    (h : Rel l t) : StepLe C G x l t := by
  rcases x with z | cls | ⟨κ, y⟩
  · exact step_ora C G z l t h
  · exact step_key C G cls l t h
  · cases y with
    | use u => exact step_use C G κ u l t h
    | publish => exact step_opens C G κ l t h
    | mask j rid => exact step_move C G κ (by intro e; cases e) (by intro _ e; cases e) l t h
    | seed j => exact step_move C G κ (by intro e; cases e) (by intro _ e; cases e) l t h
    | sums j => exact step_move C G κ (by intro e; cases e) (by intro _ e; cases e) l t h
theorem rel_start : Rel [] (([], [], false), ([], fun _ => none)) :=
  ⟨rfl, rfl, rfl, List.nodup_nil, rfl, fun _ _ _ e => by simp at e, fun _ _ e => by simp at e, fun _ m => by simp at m,
    fun _ m => by simp at m⟩

theorem enters' : Enters := by
  intro C B
  rw [pooledBy_eq, core, comp_on, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← lazy_spot Hop.tools]
  refine lazy_le_cover cellLaw fun G => ?_
  show fixed G _ true ≤ fixed G _ true
  rw [fixed_via' G (seen G) (fun _ => rfl), fixed_play, fixed_pure, avg_pure]
  refine le_of_le_of_eq ?_ (fixed_play G _ _ _ B).symm
  show _ ≤ avg ((PMF.pure ((), (([], [], false), ([], fun _ => none))) : PMF (Unit × (toKeys C).σ × Store))) _
  rw [avg_pure]
  exact val_le_lost Rel Lost (fun x s hl => stays C (seen G) x s hl) (fun a s hl => strict_lost (seen G) a s hl)
    (fun a s t h => strict_le C G a s t h) (fun x s t F F' h z hF => enter_step C G x s t h F F' z hF) _ _ _ rel_start
end MoulinMajority.AllKeys
