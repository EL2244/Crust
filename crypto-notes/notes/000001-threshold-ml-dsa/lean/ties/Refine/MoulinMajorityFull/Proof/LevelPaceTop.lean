import Refine.MoulinMajorityFull.Proof.LevelPaceCount
import Refine.MoulinMajorityFull.Proof.LevelPacePlan
import Refine.MoulinMajorityFull.Proof.LevelStop
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Paced Tri Costs paced_bind Sized Steady)
variable {G : Setup} {α β : Type} {w : ℕ}

def paceW : ℕ := segE + 1
theorem paced_logged {P : α → ℕ → ℕ → Prop} : ∀ (p : Coordinator.Play G α) (log : List Point) {o m : ℕ}, Paced w p o m P →
    Paced w (logged p log) o m fun r o' m' => P r.1 o' m' := by
  intro p
  induction p with
  | ret a => intro log o m h; exact h
  | draw d k ih => intro log o m h; exact fun b hb => ih b _ (h b hb)
  | ask x k ih =>
    intro log o m h
    rcases x with x | _ | q
    · exact ⟨h.1, h.2.1, fun y => ih y _ (h.2.2 y)⟩
    · exact fun y => ih y _ (h y)
    · exact fun y => ih y _ (h y)
theorem calls_logged_pace {c : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G) → Bool} :
    ∀ (p : Coordinator.Play G α) (log : List Point) {n : ℕ}, Law.Calls c p n → Law.Calls c (logged p log) n := by
  intro p
  induction p with
  | ret a => intro _ _ _; trivial
  | draw d k ih => intro log n h; exact fun b hb => ih b _ (h b hb)
  | ask x k ih => intro log n h; exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem calls_of_paced {P : α → ℕ → ℕ → Prop} : ∀ (p : CoordinatorProg G α) {o m Q : ℕ}, Paced w p o m P →
    Law.Calls isQuestion p Q → Law.Calls coordinatorAsks p (o + w * Q) := by
  intro p
  induction p with
  | ret a => intro _ _ _ _ _; trivial
  | draw d k ih => intro o m Q h hq; exact fun b hb => ih b (h b hb) (hq b hb)
  | ask x k ih =>
    intro o m Q h hq
    rcases x with x | _ | q
    · have e : (coordinatorAsks (.inl x : ByteMove G ⊕ Option (Question G))) = x.isOra := by cases x <;> rfl
      refine ⟨by rw [e]; have := h.1; omega, fun r => ?_⟩
      rw [e]
      have h1 := h.1
      have := ih r (h.2.2 r) (by simpa [isQuestion] using hq.2 r)
      exact Law.calls_mono this (by omega)
    · exact ⟨by simp [coordinatorAsks], fun r => by simpa [coordinatorAsks] using ih r (h r) (by simpa [isQuestion] using hq.2 r)⟩
    · have hQ : 1 ≤ Q := by simpa [isQuestion] using hq.1
      refine ⟨by simp [coordinatorAsks], fun r => ?_⟩
      have := ih r (h r) (by simpa [isQuestion] using hq.2 r)
      simp only [coordinatorAsks, Bool.toNat_false, Nat.sub_zero]
      refine Law.calls_mono this ?_
      have : w * Q = w * (Q - 1) + w := by rw [← Nat.mul_succ]; congr 1; omega
      omega
theorem modelPace : ModelPace paceW (33 * paceW) := by
  intro G k n ok
  have hE1 : segE + 1 ≤ paceW := le_rfl
  have hc : 4 + jobCost 33 ≤ segE := by unfold segE; omega
  have hp : Paced paceW (modelled k n) paceW 128 fun _ _ _ => True :=
    ((ht_drive k.K ok.1 k.K.key (fun _ _ _ _ _ _ => throw Quit.broke) n hE1 hc paceW) ([], ∅)).mono le_rfl le_rfl
      fun _ _ _ _ _ _ _ _ => trivial
  have hh : Paced paceW (modelCoordinator k n) paceW 128 fun _ _ _ => True := by
    unfold modelCoordinator
    exact paced_bind ((paced_logged (P := fun _ _ _ => True) _ [] hp).mono le_rfl le_rfl fun _ _ _ _ _ _ _ _ => trivial)
  refine ⟨⟨paceW, 128, hh⟩, ?_⟩
  have hq : Law.Calls isQuestion (modelCoordinator k n) (32 * (n + 1) ^ 2) := by
    unfold modelCoordinator
    exact Law.calls_map.2 (calls_logged_pace _ [] (questions_modelled k n))
  refine Law.calls_mono (calls_of_paced _ hh hq) ?_
  have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  nlinarith
theorem paceW_le : paceW ≤ 2 ^ 35 := by
  unfold paceW segE jobCost findingCost replayCost
  rw [lateCost_def, roundCost_def]
  norm_num
end Refine.MoulinMajorityFull.Level
