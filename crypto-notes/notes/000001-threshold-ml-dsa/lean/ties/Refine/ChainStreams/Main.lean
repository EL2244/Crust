import Refine.ChainStreams.Proof.Runs
import Refine.ChainStreams.Proof.Reader
import Refine.ChainStreams.Proof.Marks
import Refine.ChainStreams.Proof.Told
import Refine.ChainStreams.Proof.Spared
import Refine.ChainStreams.Proof.Apart
import Refine.ChainStreams.Proof.Faithful
import Refine.ChainStreams.Proof.Holder
/-! # The theorems on the streams of chain-prepared -/
namespace Refine.ChainStreams.Main
open Refine.ChainStreams Spec

theorem refines : Refines := fun w => ⟨steps w, ⟨lane_spec, waits_spec w⟩, gathers w⟩
theorem agrees : OfCode Agrees := ofCode Spec.agrees
theorem bounded : OfCode Bounded := ofCode Spec.bounded
theorem marked : OfCode Marked := ofCode Spec.marked
theorem windowed : OfCode Windowed := ofCode Spec.windowed
theorem exact : OfCode Exact := ofCode Spec.exact
theorem awake : OfCode Awake := ofCode Spec.awake
theorem told : OfCode Told := ofCode Spec.told
theorem spared : OfCode Spared := ofCode Spec.spared
theorem apart : OfCode Apart := ofCode Spec.apart
theorem faithful : OfCode Faithful := ofCode Spec.faithful
theorem once : OfCode Once := ofCode Spec.once
theorem serves : OfCode Serves := ofCode Spec.serves
theorem fresh : OfCode Fresh := ofCode Spec.fresh
theorem allowance : OfCode Allowance := ofCode Spec.allowance
theorem claim : Claim := ⟨refines, agrees, bounded, marked, windowed, exact, awake, told, spared, apart, faithful, once, serves, fresh, allowance⟩

end Refine.ChainStreams.Main
