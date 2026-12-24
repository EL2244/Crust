import Quantum.Main
import Quantum.Witness.HideRelay
import Quantum.Witness.HideControlsSearch
import Quantum.Witness.CollideMore
import Quantum.Witness.Chain
import Quantum.Witness.ChainGrover
import Quantum.Witness.Range
import Quantum.Witness.RangeDepth
import Quantum.Witness.TellControls
import Quantum.Witness.OpensCross
import Quantum.Witness.OpensGame
import Quantum.Witness.MoreTop
import Quantum.Witness.LastTop
import Quantum.Witness.Closer
/-! # Small adversaries that meet the premises of the model and of the rules, and controls that fail without a term -/
namespace Quantum.Controls
theorem model : More.Controls ∧ More.Witnesses ∧ Last.Controls ∧ Last.Witnesses ∧ More.CloserTight ∧ More.CloserNeedsOk :=
  ⟨More.controls, More.witnesses, Last.controls, Last.witnesses, More.closer_witnesses⟩
theorem hides : (Hiding.Gains ∧ Hiding.GainsBack ∧ Hiding.NeedsDepth ∧ Hiding.NeedsTerm ∧ Hiding.NeedsStems ∧
    Hiding.NeedsRelays ∧ Hiding.SearchGains) ∧ Hiding.ReturnsBy ∧ Hiding.NeedsCalls ∧ Hiding.NeedsParts :=
  ⟨Hiding.Wit.witnesses, Hiding.Wit.controls⟩
theorem collisions : (CollideWit.Witness ∧ CollideWit.Control ∧ CollideWit.NeedsRoot ∧ CollideWit.NeedsLayer) ∧
    (ChainWit.Picks ∧ ChainWit.NeedsClosed ∧ ChainWit.Follows) ∧ ChainGrover.Gain ∧ LooksMatter :=
  ⟨⟨CollideWit.witness, CollideWit.control, CollideWit.needsRoot, CollideWit.needsLayer⟩, ChainWit.witnesses, ChainGrover.gain,
    looks_rules.2.2.2⟩
theorem smallRange : (Range.Lives ∧ Range.NeedsCalls ∧ Range.NeedsOwn) ∧ Deep.Lives ∧ Deep.NeedsCalls ∧ Deep.NeedsOwn :=
  ⟨Range.Wit.witnesses, Deep.witnesses⟩
theorem telling : (SquaredTight ∧ SquaredNeedsAsks ∧ SquaredNeedsDepth ∧ OpensLives) ∧ OpensGains ∧ OpensFailsAtPair :=
  ⟨tell_controls, Opened.Game.opensGains, Cross.opensFailsAtPair⟩
end Quantum.Controls
