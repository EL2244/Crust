import MoulinMajority.Counted.Proof.Coordinator.JudgeEnds
open Cost MoulinMajority.ByteBlame
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Cheaters.Judge
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {c c' c'' d : Code} {m m' m'' j β π b ψ ρ N : ℕ} {z : ℕ → Search G}

def Ended (bad : RunSummary G → Prop) (y : Account G) (s : State G) : Prop := bad y.1 ∧ ∀ a ∈ s.runs,
  List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports
theorem ends_eq (bad : RunSummary G → Prop) (y : Account G) (s : State G) : ends bad y s = pure (decide (Ended bad y s)) := by
  unfold ends Ended; congr
theorem ended_made (k : Kit G) (level : ℕ) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] (z : ℕ → Search G) b ψ [Searches E z b ψ] N j
    (y : Account G) (s : State G) u w, 1 ≤ b → j + N < 2 ^ 299 → account N y u → state β j s w →
    Ev E (pair u w) (Ended (OnBytes.BlameFails level) y s) (sized 2) c
      (2 ^ 42 + 2 ^ 15 * π + 2 ^ 9 * ψ + N * (7 * 2 ^ 47 + 2 ^ 21 + 2 ^ 11 * π) + j * 2 ^ 20) := ended_code k level
end MoulinMajority.Counted.Cheaters
