import MoulinBinary.Stmt
import Moulin.Hidden
/-! No whole share is found, on machine code. -/
namespace Threshold.Moulin
open Skel Processor Classical
open E2E (advMLWE succSTM)

/-- As Hidden, on the binaries B. -/
def HiddenOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Prog (CmdOn ι) Ans Guess → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Guess) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W A n k r g
    Processor.wins (fun s c => stepL (machine B code c.2) W s c.1) (start _, []) (fun o s => .ret (decide (found (codeMachine code) W s o))) A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + (g * tieLoss all + n / 2 ^ 384) +
        advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)

end Threshold.Moulin
