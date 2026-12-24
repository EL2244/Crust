import Graupel.Keygen.Program.Statement.Dealerless
import Graupel.Keygen.Whole.Refused.Statement
/-! # Graupel with no dealer, on the lattice engine: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together
with the corrupt parties. Here the goal is read on the log in which each command to reshare names, as its old committee,
one with no party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born
and its first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds have the form
of those of the game as it stands. The engine's terms are read at the adversary itself, in the game with the stricter goal.
Only the last bound is read behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state and makes
one call for each call. Each such command still uses its run number and counts as a message. No witness in this
folder plays the loss or a win of the stricter game.

The later protocol is Whole.Refused.strictHost. The swap stands below the reduction to the ideal engine, where
Whole.Refused.Stricter says that the win is stricter. No claim compares the two chances on the engine itself. The forms with
standard problems are not restated. -/
noncomputable section
namespace Graupel.Keygen.Program.Dealerless.Refused
open Classical Finset Common Whole MoulinUnaided.EngineWire
open Moulin.Engine (soundnessError)
open MoulinUnaided.Engine.Shared (trapdoorTerms hidingTerms)
open Whole.Refused (strictHost swapped)
/-- The bound of Whole.Unforgeable, at the adversary behind the swap. -/
def behind : Bound := fun T N C loads _ F ε A qH M => plain T N C loads F ε (swapped T N C loads F A) qH M
/-- The bound of Graupel.Keygen.Program.Dealerless.Main.on_network. -/
def OnNetwork : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) R n
  (A : Attacker (single (strictHost T N C loads F)) T N C R) (qH M : ℕ), Sized T N C → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  (∀ i, Law.Calls (netMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
  (∀ i, Law.Calls (netMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
  let H := single (strictHost T N C loads F); let ρ := rules T N C R n; let P := (draw H T N C R).after layout
  (((rest H T N C R).after layout).real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError n +
    Moulin.Engine.factor n * (P.hidingTerms ρ A + behind T N C loads F ε (reduce H T N C R n A) qH M)
/-- The bound of Graupel.Keygen.Program.Dealerless.Main.on_wire. -/
def OnWire : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Asker (rest (single (strictHost T N C loads F)) T N C R).face Γ _) (qH M m q : ℕ), Sized T N C → 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → MoulinUnaided.EngineWire.Asks A m q →
  (∀ i, Law.Calls (wireMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
  (∀ i, Law.Calls (wireMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
  let H := single (strictHost T N C loads F); let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let B := Fixed.compileParts L (drawingParts Φ A)
  Fixed.wholeChance Φ ρ L K A ≤ trapdoorTerms ν ρ P B + soundnessError n + Moulin.Engine.factor n *
    (hidingTerms ν ρ P B + behind T N C loads F ε (Fixed.reduce H T N C R n Φ L A) qH M) + Fixed.wholeCost Φ ρ L K A m q
/-- The adversaries over the ideal engine, behind the swap, keep the counts qH and M. -/
def Counts : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) R n (qH M : ℕ), let H := single (strictHost T N C loads F)
  (∀ A : Attacker H T N C R, (∀ i, Law.Calls (netMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
    (∀ i, Law.Calls (netMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
    Whole.Counted T N C loads F (swapped T N C loads F (reduce H T N C R n A)) qH M) ∧
  ∀ (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits) (A : Asker (rest H T N C R).face Γ _),
    (∀ i, Law.Calls (wireMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
    (∀ i, Law.Calls (wireMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
    Whole.Counted T N C loads F (swapped T N C loads F (Fixed.reduce H T N C R n Φ L A)) qH M
end Graupel.Keygen.Program.Dealerless.Refused
