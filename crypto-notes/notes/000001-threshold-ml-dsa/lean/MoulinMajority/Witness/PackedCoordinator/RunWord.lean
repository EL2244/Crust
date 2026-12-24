import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Packed.Build
import MoulinMajority.Witness.Runs.Pass
open Common
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Moulin.Proof
variable {G : Setup} (t : Task G)

def worded (γ : ℕ → Broadcast G) (W : Vals) : ℕ → Broadcast G := update γ 7 { γ 7 with word := W }

theorem course_worded (γ : ℕ → Broadcast G) (W : Vals) : course t (worded γ W) = course t γ := by
  simp only [course, checked, spent, listed, worded, update_apply]
  rfl

theorem sentAt_worded (γ : ℕ → Broadcast G) (W : Vals) (i : Party G) (n : ℕ) : sentAt t (worded γ W) i n = sentAt t γ i n := by
  unfold sentAt
  rw [course_worded]
  simp only [worded, update_apply]
  rfl

theorem said_worded (γ : ℕ → Broadcast G) (W : Vals) (o : Party G → PartyState G) (n : ℕ) :
    said t (worded γ W) o n = said t γ o n := funext fun j => by simp only [said, sentAt_worded]

theorem past_worded (γ : ℕ → Broadcast G) (W : Vals) (o : Party G → PartyState G) : past t (worded γ W) o = past t γ o := by
  simp only [past, worded, List.map_cons, List.map_nil]
  rfl

theorem due_worded (γ : ℕ → Broadcast G) (W : Vals) (o : Party G → PartyState G) (n : ℕ) :
    due t (worded γ W) o n = due t γ o n := by
  funext b j; simp only [due, past_worded, said_worded]

theorem worded_update (γ : ℕ → Broadcast G) (W : Vals) {n : ℕ} (hn : n ≠ 7) (c : Broadcast G) :
    update (worded γ W) n c = worded (update γ n c) W := by
  funext e
  simp only [worded, update_apply]
  by_cases h7 : e = 7
  · subst h7; simp [Ne.symm hn]
  · simp [h7]

theorem worded_update7 (γ : ℕ → Broadcast G) (W : Vals) (c : Broadcast G) :
    update (worded γ W) 7 { c with word := W } = worded (update γ 7 c) W := by
  funext e
  simp only [worded, update_apply]
  by_cases h7 : e = 7 <;> simp [h7]

variable (r : ℕ → Broadcast G) (T : Table G) (δ : Party G → ℕ → Pair) (W : Vals)

theorem build_worded : ∀ n, (build t (worded r W) T δ n).2 = (build t r T δ n).2 ∧
    (build t (worded r W) T δ n).1 = worded (build t r T δ n).1 W
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h2, h1⟩ := build_worded n
    have hrep : replyOf t (worded r W) (build t (worded r W) T δ n).1 (build t (worded r W) T δ n).2 (n + 1) =
        if n + 1 = 7 then { replyOf t r (build t r T δ n).1 (build t r T δ n).2 (n + 1) with word := W }
        else replyOf t r (build t r T δ n).1 (build t r T δ n).2 (n + 1) := by
      rw [h1, h2]
      simp only [replyOf, said_worded, past_worded]
      by_cases h7 : n + 1 = 7
      · rw [if_pos h7]; simp only [worded, h7, update_self]; rfl
      · rw [if_neg h7]; simp only [worded, update_of_ne h7]
    have hγ : update (build t (worded r W) T δ n).1 (n + 1)
        (replyOf t (worded r W) (build t (worded r W) T δ n).1 (build t (worded r W) T δ n).2 (n + 1)) =
        worded (update (build t r T δ n).1 (n + 1) (replyOf t r (build t r T δ n).1 (build t r T δ n).2 (n + 1))) W := by
      rw [hrep, h1]
      by_cases h7 : n + 1 = 7
      · rw [if_pos h7]; rw [h7]; exact worded_update7 _ _ _
      · rw [if_neg h7]; exact worded_update _ _ h7 _
    refine ⟨?_, ?_⟩
    · show fillOf t _ (build t (worded r W) T δ n).2 (n + 1) = fillOf t _ (build t r T δ n).2 (n + 1)
      rw [hγ, h2]
      funext j
      simp only [fillOf, due_worded]
    · show update _ _ _ = _
      exact hγ
end MoulinMajority.Packed.CoordinatorWitness.Run
