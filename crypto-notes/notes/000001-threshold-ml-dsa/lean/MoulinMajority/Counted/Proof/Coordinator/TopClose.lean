import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Counted.Cheaters
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.SeatTask
import MoulinMajority.Counted.Proof.Programs.TopStub
import MoulinMajority.Proof.Packed.SizeForms
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Cheaters
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open MoulinMajority.OnBytes (Play Aim Question)
open scoped ENNReal
variable {G : Setup} {α I' Q' α' : Type}

instance : Inj (Question G) := ⟨fun ⟨⟨a, b⟩, ⟨c, d, e⟩⟩ ⟨⟨a', b'⟩, ⟨c', d', e'⟩⟩ h => by
  let _ : Inj (Finset (Party G)) := ⟨fun s t e => by
    have : s.sort (· ≤ ·) = t.sort (· ≤ ·) := Inj.out e
    rw [← Finset.sort_toFinset s (· ≤ ·), this, Finset.sort_toFinset]⟩
  have := Inj.out (α := List ℕ × Finset (Party G) × Bytes × (Party G → Bytes) × (Party G → Option Bytes)) h
  simp only [Prod.mk.injEq, List.reverse_inj] at this
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this; rfl⟩
end MoulinMajority.Counted.Cheaters
