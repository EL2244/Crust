import Model.PH.Guess
import Model.PB.RrMain
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel

variable (E : Env) (cap : Caps) (k : FKey) (j : Nat)
theorem stepB_hash (x : Bytes) : StepB E cap k j (.hash x) := Rr.rr_hash x
theorem stepB_new (R : Par) : StepB E cap k j (.new R) := Rr.rr_new R
theorem stepB_join (n i l kn src) : StepB E cap k j (.join n i l kn src) := Rr.rr_join n i l kn src
theorem stepB_reply (n i x) : StepB E cap k j (.reply n i x) := Rr.rr_reply n i x
theorem stepB_fin (n i) : StepB E cap k j (.fin n i) := Rr.rr_fin n i
theorem stepB_peek (n i l kn) : StepB E cap k j (.peek n i l kn) := Rr.rr_peek n i l kn
theorem stepB_store (n i p k' d) : StepB E cap k j (.store n i p k' d) := Rr.rr_store n i p k' d
theorem stepB_forge (n k' M σ) : StepB E cap k j (.forge n k' M σ) := Rr.rr_forge n k' M σ
theorem stepB_guess (hZ : StmtZ) (hs : Short k.s) (n p x) : StepB E cap k j (.guess n p x) :=
  Rr.rr_guess hZ hs n p x

end E2E.PB
