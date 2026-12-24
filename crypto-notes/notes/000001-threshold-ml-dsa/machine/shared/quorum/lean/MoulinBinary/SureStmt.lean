import MoulinBinary.Stmt
import Moulin.Sound
/-! Reports and stored shares of machine code are sound. -/
namespace Threshold.Moulin
open Skel Processor

/-- As Sure, on the binaries B. -/
def SureOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Prog (CmdOn ι) Ans Unit → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Unit) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun s c => stepL (machine B code c.2) W s c.1) (start _, []) (fun _ s => lost W (codeMachine code) s) A ≤
      21 / 20 * (g * tieLoss (q + 2 ^ 33 * (n + 1)) + advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 1)) n (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)

end Threshold.Moulin
