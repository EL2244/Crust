import KeyMoves.Bytes.Proof.SetupSend
import KeyMoves.Bytes.Proof.SetupRoots

/-! # Bytes and symbols: set-ups -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem step_send (p n) : X.StepOk C i (.send p n) := Setups.send_ok p n
theorem step_roots (p n x) : X.StepOk C i (.roots p n x) := Setups.roots_ok p n x
theorem step_accept (p n l) : X.StepOk C i (.accept p n l) := Setups.accept_ok p n l
theorem step_admit (p kind L h l) : X.StepOk C i (.admit p kind L h l) := Setups.admit_ok p kind L h l

end KeyMoves.Bytes
