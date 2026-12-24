import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.SpecWide
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Whole.Steps
open Common.Hop Shared.Gauss.Core MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.Part
open Classical Function Shared.Games Common MoulinUnaided.Box
open Common (Game Sends)
open Shared.Gauss.Core (calls_map calls_if leaves_any support_fixed)
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Chain.Wide (isA)
attribute [local irreducible] least moved first

theorem none_hash (y : Bytes) : Law.Calls isA (MoulinUnaided.Box.hash y) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem none_digest (k m) : Law.Calls isA (digest MoulinUnaided.Box.hash k m) 0 :=
  calls_add (n := 0) (m := 0) (none_hash _) fun _ => calls_add (m := 0) (none_hash _) fun _ => trivial
theorem none_steer (r A mu wt) : Law.Calls isA (pickOffset r MoulinUnaided.Box.hash A mu wt) 0 :=
  calls_add (n := 16 * 0) (m := 16 * 0) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (none_hash _)) fun _ =>
    calls_add (m := 0) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (none_hash _)) fun _ => trivial
theorem none_verify (k m σ) : Law.Calls isA (verify MoulinUnaided.Box.hash k m σ) 0 :=
  calls_add (n := 0) (m := 0) (calls_add (n := 0) (m := 0) (none_digest ..) fun _ => calls_add (m := 0) (none_hash _) fun _ => trivial)
    fun ⟨_, _, _⟩ => calls_add (m := 0) (none_hash _) fun _ => trivial

end Moulin.Proof.Part
