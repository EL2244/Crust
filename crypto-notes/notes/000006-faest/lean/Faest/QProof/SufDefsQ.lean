import Faest.QProof.FinDefs
import Faest.Spec.QSUF
/-! Intermediate final tests for strong unforgeability. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- `finSuf` accepts and `sprPick` finds a second preimage. -/
def finSpr (pk : PK C.P) (r : Bits × Bits) (v : C.View) : Prog C.O Bool := do
  let ok ← C.finSuf pk r v
  let σ := Signature.read C.P r.2
  let mu ← C.hash .H20 (C.z0 pk r.1) (2 * C.P.lam)
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  pure (ok && (C.sprPick mu iv σ v).isSome)

/-- Two programmed points of `H₂¹` or `H₂²` coincide. -/
def dupProg (st : QSt C) : Bool :=
  !decide (((st.prog.filter fun e => e.1.tag = .H21 || e.1.tag = .H22).map (·.1)).Nodup)

/-- The simulated run without key tests, returning the final state. -/
def simState {d : Nat} {α : Type} (pk : PK C.P) (B : QProg C.WSig C.P.M d α) : QProg C.O C.P.M d (α × QSt C) :=
  B.simulate (C.qSimOracles (ask (S := C.O)) (C.override fun _ => false) pk
    (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2))) (C.override fun _ => false) {}

end Ctx
end Faest
