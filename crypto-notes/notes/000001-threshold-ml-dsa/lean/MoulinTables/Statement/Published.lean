import MoulinTables.Statement.Fine
import Common.Ladder.Statement.OnSupport

/-! # Frazil: the step to the published form of SelfTargetMSIS

Each bound ends at the advantage of a written key-only forger. With a count of its calls (`Fine`, `Two/Fine`) this advantage is at most those of two written solvers, against ML-DSA-65's MLWE and
against SelfTargetMSIS with one oracle, plus `oracleLoss`. At `2^128` calls of the hash and `2^100` signing moves this term is under `1.001 · 2^-128`. The limits of
`Common/Ladder/Statement/OnSupport` hold. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Common.Ladder

/-- **The end term from the published problems.** -/
def ToPublished : Prop := (∀ (B : Public → P (Bytes × Sig)) (n : ℕ), Asks B n → World.rom.nma65 true B ≤
    World.rom.mlwe65 (toMlwe .rom true 55 B) + stmsisPublished (toOne (toStmsis .rom true B)) + oracleLoss (n + 3)) ∧
  oracleLoss (2 ^ 128 + 1632 * 2 ^ 100 + 3) ≤ 1.001 / 2 ^ 128

end MoulinTables
