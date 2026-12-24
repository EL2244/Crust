import MoulinBinary.Keep
import Processor.Game
import Moulin.Stmt
/-! Security of machine code. The game is that of Moulin/Game. With each command the adversary also names the binary (one of a family B)
and the calling program that make the call. Of the program only the heads of the entries are read. -/
namespace Threshold.Moulin
open Skel Processor
open E2E (advMLWE succSTM)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
abbrev CmdOn (ι : Type) := Cmd XQ × ι × Caller Entry
/-- The entries run on the binary x.1 under the calling program x.2, and the store stays in memory. -/
noncomputable def machine (x : ι × Caller Entry) : Machine XQ Lang.Store := { codeMachine code with
  exec e s y := (x.2.events (B x.1) code e [s.1, s.2, y.inp, y.msg, y.priv, y.coins]).map (settle s) }
/-- Not 0 for a call whose calling program does not keep its rules, or that has a string of more than 2^31 bytes, or a part of a store of 2^31 or more. -/
noncomputable def off : CmdOn ι → Nat
  | (.make _, i, H) => unfit (B i) code H []
  | (.start _ _ _ a b inp coins, i, H) => unfit (B i) code H [inp, coins] + a / 2 ^ 31 + b / 2 ^ 31
  | (.call _ _ inp msg, i, H) => unfit (B i) code H [inp, msg]
  | (.hear _ inp, i, H) => unfit (B i) code H [inp]
  | _ => 0
/-- As Secure, on the binaries B. -/
def SecureOn (red : (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W A n k r g
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w Fips.verify o) A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)

end Threshold.Moulin
