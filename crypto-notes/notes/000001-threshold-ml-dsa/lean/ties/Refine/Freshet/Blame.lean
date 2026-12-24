import Refine.Freshet.Witness.Blame.Code
import Refine.Freshet.Witness.Blame.Live
import Refine.Freshet.Witness.Blame.FewControls
import Refine.Freshet.Witness.Blame.CaughtCode
import Refine.Freshet.Witness.Blame.CaughtChances
import Refine.Freshet.Witness.Blame.UnnamedCode
import Refine.Freshet.Witness.Blame.UnnamedRefusal
import Refine.Freshet.Witness.Blame.CaughtNeeded
import Refine.Freshet.Witness.Blame.ExposedCode
/-! # The preparation of freshet with cheaters: each claim proved -/
namespace Refine.Freshet.Prepare.Blame.Main

theorem complaints : Complaints := Blame.complaints
theorem spares : Spares := Blame.spares
theorem onCode : OnCode := Blame.onCode
theorem blameLive : BlameLive := Blame.blameLive
theorem decodings : Unnamed.Decodings := Unnamed.decodings
theorem stays : Unnamed.Stays := Unnamed.stays
theorem staysOnCode : Unnamed.OnCalls := Unnamed.onCalls
theorem staysLive : Unnamed.StaysLive := Unnamed.staysLive
theorem refusalLive : Unnamed.RefusalLive := Unnamed.refusalLive
theorem tests : Caught.Tests := Caught.tests
theorem chances : Caught.Chances := Caught.chances
theorem testsOnCode : Caught.OnCode := Caught.onCode
theorem trueFit : Caught.TrueFit := Caught.trueFit
theorem siftedLive : Caught.SiftedLive := Caught.siftedLive
theorem showingNeeded : Caught.ShowingNeeded := Caught.showingNeeded
theorem exposure : Caught.Exposure := Caught.exposure
theorem exposedLive : Caught.ExposedLive := Caught.exposedLive
theorem counts : Counts.Counts := Counts.counts
theorem gets : Counts.Gets := Counts.gets
theorem getsLive : Counts.GetsLive := Counts.getsLive
theorem countsLive : Counts.CountsLive := Counts.countsLive
theorem stalled : Counts.Stalled := Counts.stalled
theorem falseComplaint : Counts.FalseComplaint := Counts.falseComplaint
theorem framed : Counts.Framed := Counts.framed

end Refine.Freshet.Prepare.Blame.Main
