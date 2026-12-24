import Reshare.Proof.Shift
import Reshare.Proof.Erase
import Reshare.Proof.KeyFiles.Claims
import Reshare.Proof.KeyFiles.Progress

/-! The claims on resharing and on the erasure of old shares. -/

namespace Reshare

theorem hides : Shift.Hides := Shift.hides

theorem keeps : Shift.Keeps := Shift.keeps

theorem neverLost : Erase.Claim := Erase.claim

theorem filesWhole : KeyFiles.Whole := KeyFiles.whole

theorem filesErase : KeyFiles.Gone := KeyFiles.gone

theorem filesOneName : KeyFiles.OneName := KeyFiles.oneName

theorem filesOneLine : KeyFiles.OneLine := KeyFiles.oneLine

theorem filesFinish : KeyFiles.Finishes := KeyFiles.finishes

theorem filesProgress : KeyFiles.Progress := KeyFiles.progress

end Reshare
