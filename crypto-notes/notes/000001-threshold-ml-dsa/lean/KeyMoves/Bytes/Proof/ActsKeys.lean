import KeyMoves.Bytes.Proof.KeysHear
import KeyMoves.Bytes.Proof.KeysCoins
import KeyMoves.Bytes.Proof.KeysInvite

/-! # Bytes and symbols: rounds 0 and 1, disputes, requests and salts -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem step_invite (p v new) : X.StepOk C i (.invite p v new) := step_invite' X C i p v new
theorem step_hear (p n l x) : X.StepOk C i (.hear p n l x) := step_hear' X C i p n l x
theorem step_openCoins (p n l) : X.StepOk C i (.openCoins p n l) := step_openCoins' X C i p n l
theorem step_ask (p K j l) : X.StepOk C i (.ask p K j l) := step_ask' X C i p K j l
theorem step_drawSalt (p R d) : X.StepOk C i (.drawSalt p R d) := step_drawSalt' X C i p R d

end KeyMoves.Bytes
