import Refine.Gyre.Statement.Bound
import Refine.Gyre.Statement.Circuit
import Refine.Gyre.Statement.Coordinator
import Refine.Gyre.Statement.Game
import Refine.Gyre.Statement.Hash
import Refine.Gyre.Statement.Many
import Refine.Gyre.Statement.Naming
import Refine.Gyre.Statement.Quantum
import Refine.Gyre.Statement.Run
import Refine.Gyre.Statement.Standard
/-! # The crate gyre refines its model

The parts: `Circuit` ties the circuits to `Gyre.Circuit` and `Gyre.Band.Circuit`. `Member` and `Coordinator` tie parties, newcomers,
records and the coordinator to `Gyre.Party`, which runs the programs of `Gyre.Engine` on bytes. `Game` plays the forgery game of
`Gyre.Party` on the code, and `Bound` carries its bound there. `Standard` ends that bound in FIPS 204 as written, and `Quantum` gives it
against quantum queries. `Many` plays the game with many records and resharing on the code. `Run` plays an honest run on the code, `Naming` keeps honest parties from blame there, and `Hash` ties the
hashes to cSHAKE256. ML-KEM, timing and the wiping of secrets are outside. -/
namespace Refine.Gyre
/-- A claim for all calls out of the code and all oracles by which they answer, on 64-bit words. -/
def Always (P : ∀ [gyre.Ext], _root_.Gyre.Party.Oracles → Prop) : Prop := ∀ [gyre.Ext] O, Words64 → Answers O → P O
/-- All claims on the crate, in closed form. -/
def Claim : Prop :=
  (Sizes ∧ Prepares ∧ Generates ∧ Expands ∧ Finishes ∧ FinishesWide ∧ Signs) ∧
  Always (fun O => Members O ∧ Newcomers O ∧ Records O ∧ Coordinates O ∧ Books ∧ Run.Runs O ∧ Run.Generates O ∧ Run.Signs O ∧ Run.Reshares O ∧
    Naming.Names O) ∧
  (Hash.Values ∧ Hash.Hashes ∧ Hash.Within ∧ Hash.LinkSeed) ∧ Played ∧ PlayedOnBytes ∧ Unforgeable ∧ ToStandard ∧ WideUnforgeable ∧
  WideToStandard ∧ LinkedUnforgeable ∧ LinkSeedIs ∧ AgainstQuantum ∧ WithPrfs ∧ Tables ∧ Many.Decodes ∧ Always Many.Receives ∧ Many.Played ∧
  Many.Unforgeable ∧ Many.HighBits ∧ Many.ToStandard
end Refine.Gyre
