import MoulinBinary.LockedStmt
import Moulin.Parted
/-! The statement on parts, on machine code. -/
namespace Threshold.Moulin
open Skel Processor Classical

/-- As Parted, on the binaries B. The adversary wins only if off is 0 on all last calls. -/
def PartedOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Prog (CmdOn ι) Ans (List (TryOn ι)) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w =>
      (triesOn B code w .phase (fun j x => [E2E.partPt j x 0, E2E.partPt j x 1]) (o.take 128)).map fun l =>
        decide ((∀ x ∈ o.take 128, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
          ¬ w.NoGood W ∧ ((o.take 128).map (·.1.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2))) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r) +
        ((q + 2 ^ 33 * (n + 129) : Nat) : Rat) ^ 2 / 2 ^ 512) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)

end Threshold.Moulin
