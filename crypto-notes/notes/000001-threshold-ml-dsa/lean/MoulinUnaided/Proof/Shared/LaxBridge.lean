import MoulinUnaided.Proof.Shared.Bridge
import MoulinUnaided.Proof.Shared.Lax
import MoulinUnaided.Proof.Shared.LaxPlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Lax
open Classical Finset
open Moulin.Engine.Bridge
open Moulin.Engine.Maj (cleaned)
variable {G : Setup} {F : Face G} {α β : Type} {K : After F α} (ν : Naming G) (ρ : Rules G)

theorem cleaned_keep (clean : K.upper.σ → K.upper.σ) (b : Bool) {p : M (β × Bridge.St K)} {q : M (β × K.upper.σ)}
    (h : distM 0 p = (distM 0 q).map fun r => (r.1, r.2, b)) :
    cleaned 0 (fun w : Bridge.St K => (clean w.1, w.2)) p = (cleaned 0 clean q).map fun r => (r.1, r.2, b) := by
  rw [cleaned, cleaned, h]; refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm); rfl
theorem law_box {γ : Type} (p : Common.Coin.Prog F.Q F.R γ) (w : Bridge.St K) : distM 0 ((rename p).serve (lifted K).answer w) =
    (distM 0 (p.serve K.upper.answer w.1)).map fun r => (r.1, r.2, w.2) := by
  induction p generalizing w with
  | ret b => exact (PMF.pure_map (fun r : γ × K.upper.σ => (r.1, r.2, w.2)) (b, w.1)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i w)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    refine (lawM_bind _ _ _).trans (Eq.trans ?_ (congrArg _ (lawM_bind _ _ _)).symm)
    rw [show distM 0 ((lifted K).answer (.inl x) w) = _ from lawM_map _ _ _, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih _ _)
theorem setting (hG : G.Ok) (hν : ν.Ok) (hρ : ρ.Ok) (hK : Maj.Relaxed K ρ.lay True) :
    Setting ν 0 ρ (lifted K) Bridge.wins := by
  obtain ⟨clean, takes, L, hl, hc⟩ := hK
  have ent (v e w) : distM 0 ((lifted K).enter v e w) = (distM 0 (K.upper.enter v e w.1)).map fun r => (r.1, r.2, w.2) :=
    lawM_map _ _ _
  let clean' (w : K.upper.σ) : K.upper.σ := (clean w.1, w.2)
  refine ⟨hν, hG, hρ, fun w => (clean' w.1, w.2), (takes · ·.1.1), ⟨fun w => ?_, fun x w hx => ?_, fun v e w => ?_,
    fun v e w => ?_, fun v a u out w h1 h2 h3 h4 h5 => ?_, fun v a u out w ht => ?_, fun v w e e' h1 h2 h3 h4 => ?_⟩,
    fun _ _ => .rfl, fun r v v' w => ?_⟩
  · exact ⟨congrArg (·, w.2) (L.same w.1).1, (L.same w.1).2⟩
  · rcases x with x | μ | a
    · exact (cleaned_keep clean' w.2 (lawM_map _ _ _)).trans
        ((congrArg _ (L.outer x w.1 hx)).trans (cleaned_keep clean' w.2 (lawM_map _ _ _)).symm)
    · rw [cleaned, cleaned, show distM 0 ((lifted K).answer (.inr (.inl μ)) w) = _ from lawM_map _ _ _,
        show distM 0 ((lifted K).answer (.inr (.inl μ)) (clean' w.1, w.2)) = _ from lawM_map _ _ _, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun n => congrArg (fun z => (n, z, w.2)) (L.same w.1).1.symm)
    · rw [cleaned, cleaned, show distM 0 ((lifted K).answer (.inr (.inr a)) w) = _ from lawM_map _ _ _,
        show distM 0 ((lifted K).answer (.inr (.inr a)) (clean' w.1, w.2)) = _ from lawM_map _ _ _, PMF.map_comp, PMF.map_comp]
      rw [show K.last a (clean' w.1, w.2).1.1 = _ from hl a w.1.1]
      exact congrArg (PMF.map · _) (funext fun b => congrArg (fun z => ((), z, b)) (L.same w.1).1.symm)
  · exact (cleaned_keep clean' w.2 (ent v e w)).trans
      ((congrArg _ (L.enter v e w.1)).trans (cleaned_keep clean' w.2 (ent v e (clean' w.1, w.2))).symm)
  · refine ⟨fun h => ?_, fun h r hr => ?_⟩
    · rw [ent, (L.fits v e w.1).1 h, PMF.pure_map]; rfl
    · rw [ent] at hr
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (L.fits v e w.1).2 h r' hr'
  · refine (cleaned_keep clean' w.2 (law_box _ w)).trans ((congrArg _ (L.gate v a u out w.1 h1 h2 h3 h4 h5)).trans ?_)
    rw [PMF.map_bind]
    exact congrArg _ (funext fun u' => (cleaned_keep clean' w.2 (ent _ _ w)).symm)
  · exact (cleaned_keep clean' w.2 (law_box _ w)).trans ((congrArg _ (L.refuse v a u out w.1 ht)).trans (PMF.pure_map _ _))
  · exact congrArg (_ <$> ·) (L.honest v w.1 e e' h1 h2 h3 h4)
  · exact (cleaned_keep clean' w.2 (law_box _ w)).trans
      ((congrArg _ (hc trivial r v v' w.1)).trans (cleaned_keep clean' w.2 (law_box _ (clean' w.1, w.2))).symm)
theorem gives (whole : Whole) : GivesLax := fun G F α ν K ρ A hG hν hρ hK => by
  rw [Bridge.game_eq, Bridge.plants_eq, Bridge.hides_eq, Bridge.boxed_eq]
  exact whole G (more F α) Unit ν 0 ρ (Bridge.att ν A) (lifted K) Bridge.wins (setting ν ρ hG hν hρ hK)
end MoulinUnaided.Engine.Shared.Lax
