import Freshet.Dealing.Proof.LazyViews.Plain
import Freshet.Dealing.Proof.LazyViews.Echo
import Freshet.Dealing.Proof.LazyViews.Spares
import Freshet.Dealing.Proof.LazyViews.Session
import Freshet.Dealing.Proof.LazyViews.Keys
import Freshet.Dealing.Proof.LazyViews.KeyAsk
import Freshet.Dealing.Proof.LazyViews.Nonces
import Freshet.Dealing.Proof.LazyViews.Table
import Freshet.Dealing.Proof.LazyViews.Columns
import Freshet.Dealing.Proof.LazyViews.Notarize
import Freshet.Dealing.Proof.LazyViews.Finalize
import Freshet.Dealing.Proof.LazyViews.Finish
import Freshet.Dealing.Proof.LazyViews.Stays
import Freshet.Dealing.Proof.LazyViews.Assembly
/-! # Every move is coupled

The steps of each kind of move, joined, give the step from the lazy game to the views game. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}

theorem askStep (hG : G.Fit) (x : Ask G) : AskStep x := by
  have hs := sessionStep hG
  have hk := keysStep hG
  have hn := noncesStep hG hk
  cases x with
  | deal => exact dealStep hG
  | take i => exact takeStep hG i
  | give i => exact giveStep hG i
  | echoDeal d => exact echoDealStep hG d
  | spares => exact sparesStep hG hs
  | echoPlan π => exact echoPlanStep hG π
  | openKeys => exact openKeysStep hG hs hk
  | key k ops => exact keyStep hG hs hk k ops
  | openMasters => exact openMastersStep hG hs hn
  | table entries ex => exact tableStep hG hs hn entries ex
  | vouch k => exact vouchStep hG k
  | columns j => exact columnsStep hG hs j
  | decode senders vals => exact decodeStep hG hs senders vals
  | notarize v M => exact notarizeStep hG hs v M
  | finalize v M φ listed chks => exact finalizeStep hG hs hn v M φ listed chks
theorem moveStep (hG : G.Fit) (x : Move G) : MoveStep x := by
  cases x with
  | call z => exact callStep hG z
  | submit κ i sub => exact submitStep hG κ i sub
  | ask κ l x => exact moveStep_ask (askStep hG x)
  | sign i m => exact signStep hG i m
end Freshet.Dealing.LazyViews

/-- **The lazy game to the views game.** -/
theorem Freshet.Dealing.lazyToViews : Freshet.Dealing.LazyToViews :=
  LazyViews.lazyToViews_of (fun _ => LazyViews.moveStep) (fun _ => LazyViews.stays) (fun _ => LazyViews.sources)
    fun _ => LazyViews.finish
