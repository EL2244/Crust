import Ml87.Quantum.Proof.OpensAtTop
import Ml87.Quantum.Proof.OpensAddress
import Ml87.Quantum.Proof.OpensKeeps
import Ml87.Quantum.Proof.OpensTwin
import Ml87.Quantum.Proof.OpensGameTie
import Ml87.Quantum.Proof.OpensGameRule
import Ml87.Quantum.Proof.OpensGameTells
import Ml87.Quantum.Witness.OpensGame
-- A copy of `Quantum.Proof.OpensTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rules Opens and Tells for quantum adversaries, with no hypothesis -/
namespace Quantum
open Opened
theorem Opened.atZ : AtZ := atZ_of orth address keeps twinned
theorem opensRule : OpensRule := Game.opensRule_of (Game.gameOpens_of atZ)
theorem tellsRule : TellsRule := Game.tellsRule_of opensRule
theorem opens_all : OpensRule ∧ TellsRule ∧ OpensGains := ⟨opensRule, tellsRule, Game.opensGains⟩
end Quantum
