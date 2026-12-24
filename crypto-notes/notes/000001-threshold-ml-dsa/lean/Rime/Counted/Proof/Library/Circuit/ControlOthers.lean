import Cost.Statement.Terms
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Claim
import Rime.Counted.Proof.Library.Circuit.ControlLends
import Rime.Counted.Proof.Library.Field.Prime
import Rime.Counted.Proof.Library.Run.Lawful
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Witness.Live.KeyEval
open Rime.Counted
noncomputable section
namespace Cost.Circuit
theorem rime_full (x : Caps) (i : ℕ) : (lends x i).Full := fun j t u h => by
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rcases k with _ | _ | _
  exacts [bits_full 10753, bits_full (8 * x.L + 1), bits_full 2049]
end Cost.Circuit
