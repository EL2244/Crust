import Graupel.Flat.Statement.Game
/-! # Flat Graupel: counts that read the public log alone

The count at the release reads the gate key, v and the accept bit with the dealer's keys, so no party and no public log
tells which messages are signed. The counts below read the log alone. Each excuses at least the messages that the release
excuses. -/
noncomputable section
namespace Graupel.Flat
open Common Common.Threshold

/-- A forgery in TS-UF-4, counted at last messages with one mark, at last messages, or at approval, is a forgery at the
release. So each bound on forge holds for these counts. -/
def PublicCounts : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  let chance (win : Goal (scheme F T N) (Forgery types)) := (model F T N).adv (.random Oracle.dist) C win A
  chance ((model F T N).unreleased 4) ≤ forge F T N C A ∧ chance ((model F T N).unanswered 4) ≤ forge F T N C A ∧
    chance ((model F T N).unapproved 4) ≤ forge F T N C A
end Graupel.Flat
