import MoulinBinary.Stmt
import Moulin.Clock
/-! Security of machine code in the game with a clock. -/
namespace Threshold.Moulin
open Skel Processor
open E2E (advMLWE succSTM)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
abbrev TimedOn (ι : Type) := Timed XQ × ι × Caller Entry
/-- As off; the coins of a start have 8 bytes more than the seed. -/
noncomputable def offT : TimedOn ι → Nat
  | (.tick _, _) => 0
  | (.base (.start p e d a b inp seed), x) => off B code (.start p e d a b inp (seed ++ .replicate 8 0), x)
  | (.base c, x) => off B code (c, x)
/-- As SecureT, on the binaries B. -/
def SecureOnT (red : (Num → Com) → Clock → Prog (TimedOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (C : Clock) (A : Prog (TimedOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (offT B code) 0 → A.Budget (·.1.cost Cmd.isXof) q → A.Budget (·.1.cost Cmd.isCall) n →
    A.Budget (·.1.cost Cmd.isMake) k → A.Budget (·.1.cost Cmd.isKeyRun) r → A.Budget (·.1.cost Cmd.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W C A n k r g
    Processor.wins (fun s c => stepT (machine B code c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)

end Threshold.Moulin
