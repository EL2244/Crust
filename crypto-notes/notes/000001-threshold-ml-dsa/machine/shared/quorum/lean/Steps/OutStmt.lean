import Steps.Stmt
import MoulinBinary.OutStmt
/-! The statements of MoulinBinary/OutStmt, with the calls of parties (U) and of the coordinator (V) as parameters (sameOut). -/
namespace Threshold.Moulin.Out.Free
open Skel Processor Classical Moulin.Free

variable {ι ι' ε α τ : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (D : ι' → Binary ε) (phaseEntry : ε → Lang.Proc)
  (U : Callee ι Entry) (V : Callee ι' ε)
/-- As roving and runner. -/
def roams (x : Picks ι Entry) : Machine XQ Lang.Store :=
  { codeMachine code with exec e s y := (machineBy code U (x e [s.1, s.2, y.inp, y.msg, y.priv, y.coins])).exec e s y }
noncomputable def runs (y : Picks ι' ε) : Runner := fun p ins => if h : ∃ e, phaseEntry e = p then
  (V (y (choose h) ins) (choose h) ins).map (settle (ins.getD 0 [], ins.getD 1 [])) else .ret [.fault]
/-- As BoundedOn. -/
def Bounded (red : (Num → Com) → Prog (CmdOn ι) Ans α → (n k r g : Nat) → KemAdv) (strings : α → List Octets)
    (lost : (Nat → Machine XQ Lang.Store) → Runner → (Num → Com) → α → World Lang.Store → Player τ → Orc Bool) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans α) (X : α → World Lang.Store → (Nat → Picks ι Entry) × Picks ι' ε)
    (P : α → World Lang.Store → Player τ) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 251 → n ≤ 2 ^ 58 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k → A.Budget (·.1.isKeyRun) r →
    A.Budget (·.1.isKeygen) g → (∀ a w, (P a w).Budget Move.isXof q ∧ (P a w).Budget Move.isCall n ∧ (P a w).Budget Move.long 0) →
    let all := 2 * q + 2 ^ 34 * (n + 129)
    wins (fun w c => step (machineBy code U c.2) W w c.1) (start _) (fun a w => let (x, y) := X a w
      (lost (fun j => roams code U (x j)) (runs phaseEntry V y) W a w (P a w)).map
        (· && decide ((∀ j, (x j).Ok B code) ∧ y.Ok D phaseEntry ∧ ∀ v ∈ strings a, v.length ≤ 2 ^ 31))) A ≤
      21 / 20 * (g * tieLoss all + advKem k r (red W A n k r g) + delta γ all (n + 128) (k * r) + ((all : Rat) / 2 ^ 256 + (all : Rat) ^ 2 / 2 ^ 512)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
/-- As CoordinatorOn. -/
def ViaCoordinator (R : Coordinator) (ask : Lang.Proc) (J : Coordinator) (red red' red'') :=
  (Bounded B code D phaseEntry U V red Docket.strings fun m x W c w P => failed m R W c w P x) ∧
  (Bounded B code D phaseEntry U V red' (·.1.strings) fun m x W c w P => unfound code R ask W c w P m x) ∧
  (Bounded B code D phaseEntry U V red Docket.strings fun m x W c w P => (c.linked m R W w P x).bind fun r => amiss W c w r.2) ∧
  (Bounded B code D phaseEntry U V red' (·.1.strings) fun m x W c w P => (c.1.linked m R W w P x).bind (lacking code ask W c w · x)) ∧
  Bounded B code D phaseEntry U V red'' (fun c => [c.file, c.inp, c.ans]) fun m x W c w P => misjudged code m J W c w P x
theorem sameOut : ViaCoordinator B code D phaseEntry (chosen B code) (chosen D phaseEntry) = CoordinatorOn B code D phaseEntry := rfl
end Threshold.Moulin.Out.Free
