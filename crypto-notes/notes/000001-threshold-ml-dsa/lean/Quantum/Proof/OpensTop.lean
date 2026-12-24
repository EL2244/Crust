import Quantum.Proof.OpensAtTop
import Quantum.Proof.OpensAddress
import Quantum.Proof.OpensKeeps
import Quantum.Proof.OpensTwin
import Quantum.Proof.OpensGameTie
import Quantum.Proof.OpensGameRule
import Quantum.Proof.OpensGameTells
import Quantum.Witness.OpensGame
/-! # The rules Opens and Tells for quantum adversaries, with no hypothesis -/
namespace Quantum
open Opened
theorem Opened.atZ : AtZ := atZ_of orth address keeps twinned
theorem opensRule : OpensRule := Game.opensRule_of (Game.gameOpens_of atZ)
theorem tellsRule : TellsRule := Game.tellsRule_of opensRule
theorem opens_all : OpensRule ∧ TellsRule ∧ OpensGains := ⟨opensRule, tellsRule, Game.opensGains⟩
end Quantum
