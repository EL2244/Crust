import Refine.Graupel.Witness.Statement
import Refine.Graupel.Main
import Graupel.Witness.Correct
/-! # The premises of Matches can be met -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Common Common.Threshold _root_.Graupel
namespace Matching

/-- A table of the oracles, and a task for two signers. -/
def table₀ : (z : Oracle) → z.Ans := fun z => (Oracle.dist z).support_nonempty.some
def task₀ : Task := ⟨{0, 1}, 0⟩
/-- Each signer commits with the opener 0, and sends it for attempt 0 under the mask of the key 0. -/
def committed (j : Party) : ByAttempt (Digest × Rounded) := fun a =>
  if task₀.Has a then some ((table₀ (.wCommit 0 a j 0)).1, 0) else none
def masked (j : Party) : ByAttempt Opener × ByParty Key :=
  (fun a => if a ∈ ({0} : Finset Attempt) then some (table₀ (.gate 0 j 0 a)) else none, fun _ => none)
def answerOf (j : Party) : Command types ⊕ Input → Output
  | .inl (.sign _) => .openers 0 (masked j).1 (masked j).2
  | .inl _ => .coinCommitment 0
  | .inr (.coinCommitments _) => .coinOpener 0
  | .inr (.coinOpeners _) => .commitments 0 (committed j)
  | .inr (.openers _) => .valueShares fun _ => none
  | .inr (.values _) => .responseShares fun _ => none
  | .inr _ => .done
def replies (E : Evaluator) : Answers (E := E) ⟨fun _ => 0, Hash.standardPrf⟩ 2 3
  | .oracle z => table₀ z
  | .step j _ x => some (answerOf j x, [])
  | .corrupt _ => none
  | .ideal _ x => x.elim

theorem shaped : Shaped task₀ (collected task₀ committed) := fun a => by
  refine ⟨fun j => ?_, fun h => by simp [collected, committed, h]⟩
  by_cases hj : j ∈ task₀.signers <;> by_cases h : task₀.Has a <;> simp [collected, committed, hj, h]
theorem opened (a : Attempt) (j : Party) : ∀ r ∈ unmasked table₀ task₀ 0 masked a j,
    (collected task₀ committed a).2 j = some (table₀ (.wCommit 0 a j r)).1 := by
  intro r hr
  have e : (entries fun i => if i ∈ task₀.signers then (masked i).2 j else none) = [] := by simp [masked, entries]
  have x (m : Opener) : _root_.Graupel.xor m m = 0 := funext fun i => by simp [_root_.Graupel.xor]
  unfold unmasked at hr
  rw [e, List.foldl_nil] at hr
  by_cases hj : j ∈ task₀.signers
  · by_cases h : a = 0
    · subst h
      have : task₀.Has 0 := by unfold Task.Has; decide
      obtain rfl : 0 = r := by simpa [hj, masked, x] using hr
      simp [collected, committed, hj, this]
    · simp [hj, masked, h] at hr
  · simp [hj] at hr
end Matching
open Matching

theorem matchesMet : MatchesMet := by
  obtain ⟨E, -⟩ := _root_.Graupel.Evaluator.witnesses.2.1
  have ne : task₀.signers.Nonempty := ⟨0, by simp [task₀]⟩
  refine ⟨E, _, table₀, task₀, replies E, fun _ => 0, fun _ => 0, 0, 0, committed, ⟨0, table₀ (.expandA 0), 0⟩, {0}, [], masked,
    fun _ _ => none, fun _ _ => none, fun _ => rfl, ne, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    (Main.matching.1 E _ 2 3 table₀ task₀ (replies E) fun _ => rfl).1 _ _ _ _ ne (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    shaped, by simp, fun a ha => ?_, fun j a => ?_, fun _ _ => rfl, opened, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · obtain rfl := Finset.mem_singleton.1 ha
    unfold Task.Has; decide
  · by_cases h : a = 0 <;> simp [masked, h]
end Refine.Graupel.Witness
