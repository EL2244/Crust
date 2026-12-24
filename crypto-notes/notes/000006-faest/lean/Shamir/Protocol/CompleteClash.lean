import Shamir.Protocol.CompleteDefs
import Faest.Proof.ProbBasic
/-! If nobody is corrupt, the collision finder finds nothing. -/
namespace Faest.Shamir
open Prog hiding pure bind

theorem clash_honest {n} {G : Committee n} {F : Full G} (h : ∀ r i j, (F.state r i).published = (F.state r j).published) :
    F.clash = ([], []) := by
  unfold Full.clash
  dsimp only
  rw [List.find?_eq_none.2]
  · rfl
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨r, -, i, -, j, -, rfl⟩ := hx
  simp [h r i j]

theorem honestNeverClash_of (hs : StateStep) : HonestNeverClash := fun n G P choice B laws valid E Z a => by
  have key (σ h out) : (G.frame B).collides ((simulator G P.inputs choice E σ).pair h out) = false := by
    have : (simulator G P.inputs choice E σ).pair h out = ([], []) := by
      refine clash_honest fun r => (hs n G _ (choice (identOf E.corrupt h)) P B ⟨laws, valid _, ?_, rfl, fun s e i j => ?_⟩ (by exact a) r).published
      · simp [Members.size, List.countP_eq_zero.2, a]
      · simp only [streamsAfter, Setting.streams] at e ⊢; simp [e]
    rw [this]; simp [Frame.collides]
  simp only [Frame.collisionProb, Frame.idealRun, key, prob_eq, bind_eq, expect_bind]
  simp [ind]

end Faest.Shamir
