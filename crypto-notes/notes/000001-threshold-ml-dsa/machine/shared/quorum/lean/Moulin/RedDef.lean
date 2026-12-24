import Moulin.JRedDef
import Moulin.JRelDef
import Moulin.JBase
import Model.TheoremP
/-! The reductions of the end theorem. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.Fig Classical
noncomputable section
/-- The family of the model; any family if W is not fit. -/
def setupOf (W : Num → Com) : Setup :=
  if h : ∀ d, (W d).Fit then setup W h else setup (fun _ => ⟨2, 1, 3, 3, []⟩) fun _ => by simp [Com.Fit, Com.least]
/-- The forger without queries to signers, and the adversary against ML-KEM, both from the adversary advR in the model. -/
def reduce (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : Adv XQ) (n k r g : Nat) : Red :=
  let U := setupOf W; let cap := Lim.cap ⟨n, k, r, g⟩; let B := advR code room W U A
  let F := forger (wide U cap) cap a1025 false (simP K codec U cap n k r false B) (forged (Signed (wide U cap)))
  ⟨distOf F, solveOf F, kemProg codec (rprog U cap n false (Borne U) B (rforged (RSigned U)))⟩
end
end Threshold.Moulin
