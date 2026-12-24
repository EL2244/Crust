import MoulinBinary.Stmt
import Moulin.Heard
/-! The statement on disputes, on machine code. -/
namespace Threshold.Moulin
open Skel Processor Classical

/-- As Heard, on the binaries B. The adversary also names the binary and the calling program of the last call, and wins only if off is 0 there. -/
def HeardOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Prog (CmdOn ι) Ans (Plea × ι × Caller Entry) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (Plea × ι × Caller Entry)) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => (step (machine B code o.2) W w (.hear o.1.1 o.1.2.1)).map
      fun t => decide (off B code (.hear o.1.1 o.1.2.1, o.2) = 0 ∧ exposed W t.2 o.1 t.1)) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 3)) (n + 2) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)

end Threshold.Moulin
