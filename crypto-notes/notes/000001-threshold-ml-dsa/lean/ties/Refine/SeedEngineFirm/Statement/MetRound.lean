import Refine.SeedEngineFirm.Statement.Met
import Refine.SeedEngineFirm.Statement.HonestRound
/-! # The premises on a round can be met -/
noncomputable section
namespace Refine.SeedEngineFirm.Met
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Honest

/-- **Rounds have values.** All preparers of a built batch hold crews, where keys for covers exist, and the points that their keys give.
They send a round with a packed place, and each place has a value. So do all parties of a built run in a round with words. The states
are set by hand. -/
def RoundsMet : Prop := ∀ aes, let Round (P k x) := ∃ z m, ∃ e : ℕ → Vec, AllSend aes P k 1 x z m ∧ ∀ p ∈ places P 1, Worth P z p (e p)
  (∃ P k x rid y, Finished P ∧ Round P k x ∧ (∃ p ∈ places P 1, (step P p).packed.isSome) ∧ crewSets P.terms (preparers P) ≠ [] ∧
    ∀ j ∈ members (preparers P), (x j).crew.isSome ∧ (x j).mem = Batch.drawn aes P (k j) .Mask rid (Batch.drawn aes P (k j) .Source rid y)) ∧
  ∃ P k x, Grew P ∧ Round P k x ∧ ∃ l ∈ loads P 1, l.word.isSome

end Refine.SeedEngineFirm.Met
