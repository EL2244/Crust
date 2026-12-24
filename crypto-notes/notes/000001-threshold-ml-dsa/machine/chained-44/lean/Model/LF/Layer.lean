import Model.Vault
import Model.LF.Ko
import Model.Lighter.Ana
import Model.Lighter.Offs
/-! The layer of the protocol as an instance of the analysis, and the analytic premises. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel

/-- The rounded commitment. -/
def wtOfV (w : Lighter.Vq) (i j : Nat) : Int := Sig.Pack.rd (Sig.Assemble.coef (w i) j)
def KL : Lighter.Layer where
  toLevel := Lighter.level44
  rows := [rowL]
  rho _ := 0
  off := Lighter.level44.offs
  rank A w := best32 A (wtOfV w)
/-- The constants and simulators of the premises. -/
structure AnaL where
  ana : Lighter.Ana
namespace AnaL
variable (H : AnaL)
def b : Nat := H.ana.b
def Holds : Prop := H.ana.Holds KL
/-- n counts nonces in fours, so that a batch counts 8. -/
def C (n : Nat) : Rat := H.ana.C (n / 8)
/-- Bad matrices, programming of H, and the cuts of the batches, up to 2^61 batches and 2^129 calls of H. -/
def δ (n q : Nat) : Rat := if n / 8 ≤ 2 ^ 61 ∧ q ≤ 2 ^ 129 then H.ana.loss (n / 8) + 1 / 2 ^ 300 else 1
end AnaL

end E2E
