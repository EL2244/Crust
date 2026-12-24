import MoulinBinary.Stmt
import Moulin.Locked
/-! The statement on encrypted shares of the response, on machine code. -/
namespace Threshold.Moulin
open Skel Processor Classical

/-- A last call, with the binary and the calling program that make it. -/
abbrev TryOn (ι : Type) := Try × ι × Caller Entry
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- As tries, with each call on its own binary and calling program. -/
noncomputable def triesOn (w : World Lang.Store) (e : Entry) (pts : Nat → List Fields.FP → List Bytes) :
    List (TryOn ι) → Orc (List (Proc Lang.Store × Try × List (Bytes × Bytes) × Bytes))
  | [] => .ret []
  | x :: l => (tries (machine B code x.2) w e pts [x.1]).bind fun a => (triesOn w e pts l).map (a ++ ·)
/-- As Locked, on the binaries B. The adversary wins only if off is 0 on all last calls. -/
def LockedOn (red : (Num → Com) → Prog (CmdOn ι) Ans (List (TryOn ι)) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w =>
      (triesOn B code w .free (fun g x => E2E.tab 85 (E2E.encRespPt g x)) (o.take 128)).map fun l =>
        decide ((∀ x ∈ o.take 128, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) ∧
          (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ w.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g))) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)

end Threshold.Moulin
