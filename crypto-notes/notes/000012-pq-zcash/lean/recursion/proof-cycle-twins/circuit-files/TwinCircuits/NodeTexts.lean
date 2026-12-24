import TwinCircuits.ProofCallGates
import RecursiveGate.NodeRowsTest
/-! The node texts with gates, and their test. -/
namespace TwinCircuits
open RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren GenericNodeText RecursiveGate
def tvT (kg : Bool) : Tv := ⟨hpT kg, fun s d o rk => s.elim (fun S => let p := NodeText.sp S d; verN (fun _ => hpT kg o (twP p rk)) p) fun w => let p := NodeText.sp w.s d; verWT p (lq w.l0) (w.ls.map lq) fun _ => hpT kg o (twP p rk), tv.fit⟩
/-- The test of a twin file -/
def twinOk (kg : Bool) (R : RecursiveGate.Rg) (X : Fx) (i : ℕ) (xb : ℕ → Bool) (cap : ℕ) (F : List ℕ) (a : S → AdC) : Bool := let V := tvT kg; szOk V R X i && checkT (kh V) (hl V R i) (GenericNodeText.nd V R X i) (R.C i) xb cap F a
end TwinCircuits
