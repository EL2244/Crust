import MoulinBinary.Stmt
import Coordinator.CopyStmt
import Coordinator.FindStmt
/-! The statements on the coordinator, on machine code. -/
namespace Threshold.Moulin.Out
open Skel Processor Classical

variable {ι ι' ε α τ : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (D : ι' → Binary ε) (phaseEntry : ε → Lang.Proc)
def Move.long : Move → Nat | .hand _ a => a.length / 2 ^ 31 | _ => 0
/-- Binary and calling program for each call, from the entry and all its strings; a party and the coordinator run on them, and stores stay in memory. -/
abbrev Picks (ι ε : Type) := ε → List Bytes → ι × Caller ε
def Picks.Ok (y : Picks ι' ε) : Prop := ∀ e ins, (y e ins).2.Ok (D (y e ins).1) phaseEntry
noncomputable def roving (x : Picks ι Entry) : Machine XQ Lang.Store :=
  { codeMachine code with exec e s y := (machine B code (x e [s.1, s.2, y.inp, y.msg, y.priv, y.coins])).exec e s y }
noncomputable def runner (y : Picks ι' ε) : Runner := fun p ins => if h : ∃ e, phaseEntry e = p then let z := y (choose h) ins
  (z.2.events (D z.1) phaseEntry (choose h) ins).map (settle (ins.getD 0 [], ins.getD 1 [])) else .ret [.fault]
/-- As Bounded, with the parties on the binaries B and the coordinator on the binaries D. X gives the picks for the stage. The adversary wins
only if these calling programs keep their rules and the strings of its value have at most 2^31 bytes; its answers have fewer. -/
def BoundedOn (red : (Num → Com) → Prog (CmdOn ι) Ans α → (n k r g : Nat) → KemAdv) (strings : α → List Octets)
    (lost : (Nat → Machine XQ Lang.Store) → Runner → (Num → Com) → α → World Lang.Store → Player τ → Orc Bool) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans α) (X : α → World Lang.Store → (Nat → Picks ι Entry) × Picks ι' ε)
    (P : α → World Lang.Store → Player τ) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 251 → n ≤ 2 ^ 58 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k → A.Budget (·.1.isKeyRun) r →
    A.Budget (·.1.isKeygen) g → (∀ a w, (P a w).Budget Move.isXof q ∧ (P a w).Budget Move.isCall n ∧ (P a w).Budget Move.long 0) →
    let all := 2 * q + 2 ^ 34 * (n + 129)
    wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun a w => let (x, y) := X a w
      (lost (fun j => roving B code (x j)) (runner D phaseEntry y) W a w (P a w)).map
        (· && decide ((∀ j, (x j).Ok B code) ∧ y.Ok D phaseEntry ∧ ∀ v ∈ strings a, v.length ≤ 2 ^ 31))) A ≤
      21 / 20 * (g * tieLoss all + advKem k r (red W A n k r g) + delta γ all (n + 128) (k * r) + ((all : Rat) / 2 ^ 256 + (all : Rat) ^ 2 / 2 ^ 512)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
def Docket.strings (c : Docket) : List Octets := [c.req, c.M, c.seen]
/-- As Finishes, Finds, Copied and Judges. The calls of the stage run on the binaries, and so does the call for the claim that the
adversary names. What a party or the coordinator would answer besides (rows, shows, accusations, counts of claims) is read from the program text. -/
def CoordinatorOn (R : Coordinator) (ask : Lang.Proc) (J : Coordinator) (red red' red'') :=
  (BoundedOn B code D phaseEntry red Docket.strings fun m x W c w P => failed m R W c w P x) ∧
  (BoundedOn B code D phaseEntry red' (·.1.strings) fun m x W c w P => unfound code R ask W c w P m x) ∧
  (BoundedOn B code D phaseEntry red Docket.strings fun m x W c w P => (c.linked m R W w P x).bind fun r => amiss W c w r.2) ∧
  (BoundedOn B code D phaseEntry red' (·.1.strings) fun m x W c w P => (c.1.linked m R W w P x).bind (lacking code ask W c w · x)) ∧
  BoundedOn B code D phaseEntry red'' (fun c => [c.file, c.inp, c.ans]) fun m x W c w P => misjudged code m J W c w P x
end Threshold.Moulin.Out
