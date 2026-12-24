import MoulinBinary.Stmt
import Moulin.Aligned
/-! The statement on shares in phases, on machine code. -/
namespace Threshold.Moulin
open Skel Processor Classical

/-- A last call, with the binary and the calling program that make it. -/
abbrev LastOn (ι : Type) := (Nat × Octets × Octets) × ι × Caller Entry
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- As answers, with each call on its own binary and calling program. -/
noncomputable def answersOn (w : World Lang.Store) : List (LastOn ι) → Orc (List (Proc Lang.Store × Bytes × List (Bytes × Bytes)))
  | [] => .ret []
  | x :: l => (answers (machine B code x.2) w [x.1]).bind fun a => (answersOn w l).map (a ++ ·)
/-- As Aligned, on the binaries B. The adversary wins only if off is 0 on all last calls. -/
def AlignedOn (red : (Num → Com) → Prog (CmdOn ι) Ans (List (LastOn ι)) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (LastOn ι))) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => (answersOn B code w (o.take 128)).map fun l =>
      decide ((∀ x ∈ o.take 128, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) ∧ astray W w ((o.take 128).map (·.1)) l)) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)

end Threshold.Moulin
