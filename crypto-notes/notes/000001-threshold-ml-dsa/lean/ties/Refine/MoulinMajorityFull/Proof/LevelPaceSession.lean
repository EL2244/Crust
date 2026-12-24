import Refine.MoulinMajorityFull.Proof.CoordinatorModel
import Refine.MoulinMajorityFull.Proof.LevelPaceInquiry
import Refine.MoulinMajorityFull.Proof.LevelPaceJobRun
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

def SFit (h : Session G) : Prop :=
  TSmall h.t ∧ JobFit h.job ∧ h.opened ≤ 32 ∧ (h.live = false ∨ h.tape.length ≤ h.opened + 1) ∧
    (h.live = true → h.tape.length ≤ h.opened) ∧
    (∀ L, h.log = some L → L.sent.length ≤ h.opened) ∧ (∀ I, h.inquiry = some I → I.log.sent.length ≤ 32) ∧
    (∀ D p, h.ready = some (D, p) → Small D)
def jobCost (T : ℕ) : ℕ := T * lateCost + lateCost + (lateCost + 1024 + 128)
theorem jobCost_mono {T T' : ℕ} (h : T ≤ T') : jobCost T ≤ jobCost T' := by
  unfold jobCost; exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _
theorem TSmall.after {t : MoulinMajority.Task G} (h : TSmall t) : TSmall t.afterCommit :=
  ⟨(after_le t).1.trans h.1, by have := h.2.1; revert this; rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> exact id, (after_le t).2.trans h.2.2⟩
theorem mc_runOn (h : Session G) (hf : SFit h) (c : Option Cargo) : MC (h.runOn c) (jobCost 33) fun r => SFit r.2 := by
  unfold Session.runOn
  split_ifs with hl
  · have hl' : h.live = true := by simpa using hl
    have ht : (h.tape ++ c.toList).length ≤ h.opened + 1 := by
      have := hf.2.2.2.2.1 hl'
      cases c <;> simp <;> omega
    have h33 : (h.tape ++ c.toList).length ≤ 33 := by have := hf.2.2.1; omega
    refine MC.mono (Q := fun r => SFit r.2) (c := jobCost (h.tape ++ c.toList).length + 0) ?_ (by simpa using jobCost_mono h33) (fun _ e => e)
    refine (mc_onTape' (job_cost h.job hf.2.1 _) _ (by simp)).bind (c' := 0) (fun r hr => ?_)
    obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := hf
    rcases r with ⟨e, l⟩
    dsimp only
    split
    · split
      · rename_i b _
        have hT' : TSmall (if b.kept then h.t.afterCommit else h.t) := by split_ifs; exacts [hT.after, hT]
        generalize e' : (if b.kept = true then h.t.afterCommit else h.t) = t'
        split_ifs with hb
        · have h32 : h.opened < 32 := hb.2 ▸ hb.1.1
          refine mc_pure ?_
          refine ⟨hT', hJ, ?_, ?_, ?_, ?_, hI, hR⟩
          · show h.opened + 1 ≤ 32; omega
          · exact .inr (show (h.tape ++ c.toList).length ≤ h.opened + 1 + 1 by omega)
          · intro _; show (h.tape ++ c.toList).length ≤ h.opened + 1; exact ht
          · intro L eL
            show L.sent.length ≤ h.opened + 1
            simp only [Session.board] at eL
            split_ifs at eL
            · rcases e0 : h.log with _ | L₀
              · rw [e0] at eL; simp at eL
              · rw [e0] at eL
                simp only [Option.map_some, Option.some.injEq] at eL
                subst eL
                have := hLog L₀ e0
                simp [Log.open]; omega
        · exact mc_failure
      · exact mc_failure
    · refine mc_ite (mc_pure ?_) mc_failure
      refine ⟨hT, hJ, hO, .inr ht, fun h => by simp at h, hLog, hI, ?_⟩
      intro D' p' e'
      simp only [Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      obtain ⟨_, _, hs⟩ := hr _ rfl
      exact hs _ _ rfl
    · refine mc_pure ?_
      exact ⟨hT, hJ, hO, .inr ht, fun h => by simp at h, hLog, hI, hR⟩
    · split_ifs
      · refine mc_pure ?_
        exact ⟨hT, hJ, hO, .inr ht, fun h => by simp at h, hLog, hI, hR⟩
      · exact mc_failure
    · exact mc_failure
  · exact mc_pure hf
end Refine.MoulinMajorityFull.Level
