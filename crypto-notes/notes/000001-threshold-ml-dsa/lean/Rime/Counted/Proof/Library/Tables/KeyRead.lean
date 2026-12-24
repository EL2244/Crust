import Rime.Counted.Proof.Library.Programs.BoxLeast
import Rime.Counted.Proof.Library.Tables.Plan
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Library.Tables.Lat
open Classical Finset Shared.Games Shared.GamesRime Cost.Val Common Rime.Counted.Library.Programs Rime.Counted.Library.Programs.Box
open Cost.Data (code)
variable {v t a : Val} {b m m' n B f κ : ℕ}

theorem since_put {k x : Val} (h : Since κ a t) (hk : k.size ≤ κ) : Since κ a (pair (num (t.fst.nat + 1)) (t.snd.put k.path x)) := by
  obtain ⟨l, K, h1, h2, h3⟩ := h
  refine ⟨Nat.le_succ_of_le l, insert k K, (card_insert_le _ _).trans ?_, fun z hz => ?_, fun z hz => ?_⟩
  · change _ ≤ t.fst.nat + 1 - _; omega
  · rcases mem_insert.1 hz with rfl | hz; exacts [hk, h2 z hz]
  · rw [mem_insert, not_or] at hz
    change _ = (t.snd.put k.path x).get _
    rw [get_put, if_neg hz.1]; exact h3 z hz.2

theorem since_zero : Since κ (num 0) (num 0) := ⟨le_rfl, ∅, by simp, by simp, fun _ _ => rfl⟩

end Rime.Counted.Library.Tables.Lat
