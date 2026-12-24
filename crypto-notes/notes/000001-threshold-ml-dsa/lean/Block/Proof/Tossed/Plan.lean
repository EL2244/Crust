import Block.Statement.Tossed
/-! # The step from ideal tosses to the trusted coin, as a proposition -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Moulin MoulinUnaided.EngineWire
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)

/-- On ideal tosses a forger wins no more often than the reduction does on trusted coins. -/
def Ideal : Prop := ∀ [Kit] Q C A q n M, Plays Q C A q n M → let m := capped (tossed Q C) Q
  wins (Tosses.host false) (.init _) (aside Oracle.law (m.game C (m.unanswered 4) A)) ≤
    (Env.random Oracle.law).law ((model Q).game C ((model Q).unanswered 4) (toTrusted Q C A)) True
end Block.Tossed
