import Refine.MoulinMajorityFull.Proof.LevelStopCount
import Refine.MoulinMajorityFull.Proof.LevelStopFin
import Refine.MoulinMajorityFull.Proof.LevelStopMean
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Node Paced)
open Common (onBelow)
open Common.Hop (tools)
variable {G : Setup} {β γ : Type} {w : ℕ}

theorem paced_map (f : β → γ) : ∀ (p : CoordinatorProg G β) (o m : ℕ), Paced w p o m (fun _ _ _ => True) →
    Paced w (f <$> p) o m (fun _ _ _ => True) := by
  intro p
  induction p with
  | ret a => intro _ _ _; trivial
  | draw d g ih => intro o m h b hb; exact ih b o m (h b hb)
  | ask x g ih =>
    intro o m h
    rcases x with x | (_ | q)
    · exact ⟨h.1, h.2.1, fun y => ih y _ _ (h.2.2 y)⟩
    · exact fun y => ih y o m (h y)
    · exact fun a => ih a _ _ (h a)
theorem paced_of_map (f : β → γ) : ∀ (p : CoordinatorProg G β) (o m : ℕ), Paced w (f <$> p) o m (fun _ _ _ => True) →
    Paced w p o m (fun _ _ _ => True) := by
  intro p
  induction p with
  | ret a => intro _ _ _; trivial
  | draw d g ih => intro o m h b hb; exact ih b o m (h b hb)
  | ask x g ih =>
    intro o m h
    rcases x with x | (_ | q)
    · exact ⟨h.1, h.2.1, fun y => ih y _ _ (h.2.2 y)⟩
    · exact fun y => ih y o m (h y)
    · exact fun a => ih a _ _ (h a)
theorem paced_of_logged : ∀ (p : CoordinatorProg G β) (l : List Point) (o m : ℕ), Paced w (Coordinator.logged p l) o m (fun _ _ _ => True) →
    Paced w p o m (fun _ _ _ => True) := by
  intro p
  induction p with
  | ret a => intro _ _ _ _; trivial
  | draw d g ih => intro l o m h b hb; exact ih b l o m (h b hb)
  | ask x g ih =>
    intro l o m h
    rcases x with x | (_ | q)
    · exact ⟨h.1, h.2.1, fun y => ih y _ _ _ (h.2.2 y)⟩
    · exact fun y => ih y _ o m (h y)
    · exact fun a => ih a _ _ _ (h a)
theorem paced_loggedV : ∀ (p : CoordinatorProg G β) (l : List Entry) (o m : ℕ), Paced w p o m (fun _ _ _ => True) →
    Paced w (loggedV p l) o m (fun _ _ _ => True) := by
  intro p
  induction p with
  | ret a => intro _ _ _ _; trivial
  | draw d g ih => intro l o m h b hb; exact ih b l o m (h b hb)
  | ask x g ih =>
    intro l o m h
    rcases x with x | (_ | q)
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      all_goals exact ⟨h.1, h.2.1, fun y => ih y _ _ _ (h.2.2 y)⟩
    · exact fun y => ih y _ o m (h y)
    · exact fun a => ih a _ _ _ (h a)
theorem calls_loggedV (c : ByteMove G ⊕ Option (Question G) → Bool) :
    ∀ (p : Coordinator.Play G β) (l : List Entry) (N : ℕ), Law.Calls c p N → Law.Calls c (loggedV p l) N := by
  intro p
  induction p with
  | ret a => intro _ _ _; trivial
  | draw d g ih => intro l N h b hb; exact ih b l N (h b hb)
  | ask x g ih =>
    intro l N h
    rcases x with x | x
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      all_goals exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩

variable (k : Kit G)
theorem steady_V (n : ℕ) (h : OnBytes.Steady w (modelCoordinator k n)) : OnBytes.Steady w (modelCoordinatorV k n) := by
  obtain ⟨o, m, h⟩ := h
  exact ⟨o, m, paced_map _ _ o m (paced_loggedV _ [] o m (paced_of_logged _ [] o m (paced_of_map _ _ o m h)))⟩
theorem calls_V (n K : ℕ) (h : Law.Calls coordinatorAsks (modelCoordinator k n) K) : Law.Calls coordinatorAsks (modelCoordinatorV k n) K :=
  Law.calls_map.2 (calls_loggedV coordinatorAsks _ [] K (calls_logged coordinatorAsks _ [] K (Law.calls_map.1 h)))

theorem stopOn_le {c : ℕ} (pace : ModelPace w c) (ok : k.Ok) (level n M : ℕ) (r : Rest) (A : CombinedAdversary G)
    (v : Gains) (hv : v.Bounds Play.isOra A) (hM : Common.Sends Play.isOra A M) :
    stopOn k level n A r (fun g log => ∃ z ∈ log, Bad g z) ≤ stopBound v w c M n := by
  obtain ⟨hSt, hK⟩ := pace G k n ok
  have hStV := steady_V k n hSt
  have hKV := calls_V k n _ hK
  obtain ⟨s1, s2⟩ := meetingFin_stepsK (α := OnBytes.Aim) k hStV hKV
  have Pa := tools.passes _ _ _ _ _ _ _ _ (meetingFin k (modelCoordinatorV k n) OnBytes.Aim) Play.isOra isOra id
    (meetingFin_profile k _)
  have O (c' : _) := (tools.owns _ _ _ _ _ _ _ _ (meetingFin k (modelCoordinatorV k n) OnBytes.Aim) Play.isOra c' A M hM).1
  have e : (meetingFin k (modelCoordinatorV k n) OnBytes.Aim).run A = fun pk => meetFin k (A pk) (modelCoordinatorV k n) {} :=
    meetingFin_run k _ A
  have hm : Common.Sends isOra (fun pk => meetFin k (A pk) (modelCoordinatorV k n) {}) (128 * (M + 2)) :=
    e ▸ Pa.2.1 A _ (O _ _ _ s2)
  have hv' : (v.under id (max w (c * (n + 1) ^ 2) * (M + 2))).Bounds isOra
      (fun pk => meetFin k (A pk) (modelCoordinatorV k n) {}) :=
    e ▸ Pa.1 ⟨Node.root _, {}⟩ A v _ (O _ _ _ s1) hv
  refine (stopOn_le_chance k level _ n hK A r).trans ((endChance_le k ok _ (128 * (M + 2)) _ _ hv' hm).trans ?_)
  unfold stopBound looksAt
  exact add_le_add le_rfl (le_max_right _ _)
end Refine.MoulinMajorityFull.Level
