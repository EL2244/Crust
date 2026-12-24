import Graupel.Keygen.Links.Proof.Sim.Run
import Graupel.Keygen.Links.Proof.Sim.Hear
import Graupel.Keygen.Links.Proof.Sim.Stores
import Graupel.Keygen.Links.Proof.Sim.Pad
import Graupel.Keygen.Links.Proof.Sim.Vow
import Graupel.Keygen.Links.Proof.Sim.Deal
/-! # The last store gives no more than the simulator in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Links
open Common Common.Threshold Whole

theorem rounds : Rounds := ⟨hashes, hears, gathers, readies, fun κ l l' => by
  by_cases a : κ = 24
  · exact a ▸ speaks_deal
  by_cases b : κ = 30
  · exact b ▸ speaks_vow
  by_cases c : κ = 31
  · exact c ▸ speaks_opening
  exact speaks_pad κ (by unfold PadRound; omega), stores⟩
/-- The runs of an adversary under the two hosts are coupled: two fingerprints have met on the left, or the results are equal and the
relation holds. -/
theorem tied_run (h : Spare) {Λ : Tools} {T N : ℕ} (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (v : Early)
    (le : T ≤ N) : ∃ Within : Config (scheme F T N) → Prop,
    (∀ g, Within g → ∀ l f, Graupel.Release.goal F T N l f (trim T N F g) = Graupel.Release.goal F T N l f g) ∧
    ∀ {α : Type} (A : Prog (Call Λ T N F ⊕ Names) (Tamper.Named (Call.Ans Λ T N F) Names) α),
      Coupled (fun r r' => r.2.2.2.lost ∨ r.1 = r'.1 ∧ Tie T N C F v Within r.2 r'.2) 1 0
        (lawWith (left T N C loads F v) A (firstLeft T N C F v)) (lawWith (right T N C loads F) A (firstRight T N C F v)) :=
  run_of rounds h le
theorem simulates (h : Spare) : Simulates := simulates_of rounds h
end Graupel.Keygen.Links
