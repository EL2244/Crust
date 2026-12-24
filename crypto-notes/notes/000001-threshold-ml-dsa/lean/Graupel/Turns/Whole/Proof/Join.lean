import Graupel.Turns.Whole.Proof.CountShares
import Graupel.Turns.Whole.Proof.HeldCount
import Graupel.Turns.Whole.Proof.HeldRelayed
import Graupel.Turns.Whole.Proof.JoinTop
import Graupel.Turns.Whole.Proof.MoreCount
import Graupel.Turns.Whole.Proof.Name
import Graupel.Turns.Whole.Proof.NumJoin
import Graupel.Turns.Whole.Proof.OutCoins
import Graupel.Turns.Whole.Proof.OutMu
import Graupel.Turns.Whole.Proof.Silent
import Graupel.Turns.Whole.Proof.SmudgeKnown
import Graupel.Turns.Whole.Proof.Split
import Graupel.Turns.Whole.Proof.Through
import Graupel.Turns.Whole.Proof.TokenCarried
import Graupel.Turns.Whole.Proof.TokenLayer
import Graupel.Turns.Whole.Proof.TokenRaised
import Graupel.Turns.Whole.Proof.WaitAll
/-! # Graupel with tokens: all hops -/
namespace Graupel.Turns.Whole
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide Graupel.Proof.Commit
theorem simulated : Tokens.Simulated :=
  Tokens.chain Commit.bound parted Tokens.upward Tokens.waits Tokens.names Up.Pad.uniform Tokens.agrees Tokens.fresh
theorem hops_of (m : Mirrors) : Hops :=
  ⟨split, outer_holds, mus, m, through, silent, simulated, Tokens.through, Up.Tokens.Held.relayed,
    Up.Tokens.Held.simulated, Up.Tokens.Held.through, Sign.Tokens.carried, Sign.Tokens.flagged, Sign.Tokens.through⟩
end Graupel.Turns.Whole
