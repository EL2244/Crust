import Moulin.QRedDef
import MoulinBinary.QRed
import Model.SG.Spent
/-! The reductions: the solvers guess among g / m key generations; the adversary against ML-KEM counts the places in the log. -/
namespace Threshold.Moulin.ByRun
open Skel Skel.Q E2E E2E.RO E2E.Fig E2E.QM Classical
noncomputable def reduce (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (m : Nat)
    (W : Num → Com) (A : Adv XQ) (n k r g : Nat) : Red :=
  let U := setupOf W; let cap := Lim.cap ⟨n, k, r, g⟩; let cap' := Lim.cap ⟨n, k, r, g / m⟩; let B := advR code room W U A
  let F := forger (wide U cap') cap' a1025 false (simP K codec U cap' n k r false B) (forged (Signed (wide U cap')))
  ⟨distOf F, solveOf F, kemProg codec (rprog U cap n false (Borne U) B (rforged (SG.Spent U g)))⟩
noncomputable def reduceQ (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (m : Nat)
    (G : Reg XQ Y) (W : Num → Com)
    (A : QAdv G) (n k r g : Nat) : QRed :=
  let U := setupOf W; let cap := Lim.cap ⟨n, k, r, g⟩; let cap' := Lim.cap ⟨n, k, r, g / m⟩; let B := advQ code room W U A
  let F := fun t t' => forgerQ (wide U cap') cap' a1025 false (S2.Sp.simE codec U cap' ⟨n, k, r⟩ t t' false B) (forged (Signed (wide U cap')))
  { X := RCall, X' := S2.Sp.IX K, V := Big, l := MM.univ Big, v := big0, v' := Classical.ofNonempty, R := (reg2 G).toReg
    dist := fun t t' => mlweQ (F t t'), solve := fun t t' => stmQ (F t t')
    kem := S2.kemProg2 (Borne U) codec U cap ⟨n, k, r⟩ false B (rforged (SG.Spent U g)) }
variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Processor.Tr)
noncomputable def reduceOn (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (m : Nat)
    (W : Num → Com)
    (A : Prog (CmdOn ι) Threshold.Ans Forgery) : (n k r g : Nat) → Red := reduce (fun e => On.opened (code e)) room m W (On.wrap tr A)
noncomputable def reduceOnQ (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (m : Nat)
    (G : Reg XQ Y) (W : Num → Com)
    (A : QP G (CmdOn ι) Threshold.Ans Forgery) : (n k r g : Nat) → QRed := reduceQ (fun e => On.opened (code e)) room m G W (On.wrapQ tr A)
end Threshold.Moulin.ByRun
