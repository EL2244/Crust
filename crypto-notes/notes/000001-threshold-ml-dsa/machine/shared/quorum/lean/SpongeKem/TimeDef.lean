import SpongeKem.Def
import SpongeJoin.TimeDef
/-! The reductions for the game with the clock: the wrapper stands above the clock of the model. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AX E2E.AC E2E.Fig Fields MM Spec Classical
open Perm (mlkemAt OpenAt)
noncomputable section
variable (O : Tbl)

/-- As turnA, with the list of the parties that are corrupted. -/
def turnT (s : Notes × List Party) : CCmdA K → CCA (RAnsA K × Notes × List Party)
  | .c (.base q) => (belowA (upA (turn O (· ∉ s.2) s.1 q))).map fun r => (.a r.1, r.2, s.2)
  | .c (.tick d) => .ask (.c (.tick d)) fun a => .ret (a, s)
  | .corrupt p => .ask (.corrupt p) fun a => .ret (a, s.1, match a with | .opened _ => p :: s.2 | _ => s.2)
def routedT (B : CCA Out) : CCA Out :=
  (B.via (turnT O) (([], []), [])).bind fun r => (belowA (upA (ahead r.2.1.1 r.1.1 r.1.2.1))).map fun _ => r.1
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (m : Nat) (W : Num → Com) (C : Clock)
/-- As reduceA. -/
def reduceT (A : AdvA (Timed XQ) Forgery) (z : Size) : Perm.Red OpenAt :=
  let U := setupOf W; let cap' := (z.per m).cap
  let B := fun E O => convA O (clockedA C.model (fun E => routedT O (padTA code room C W A (fun o x => forgery o x.s) O E)) E)
  let F := AG.koAll2 a1025 cap'.blk cap'.kg (AG.adv2 AG.simB (wide U cap') cap'
    (fun E => .coin (tblLaw Orc.padLaw E) fun O => AG.simP (mlkemAt O) codec U cap' z.n z.k z.r false (B · O) E) (AL.forgedA .one))
  ⟨distOf F, solveOf F, fun O => AK.kemProgA codec (.coin envLaw fun E =>
    ((stopA (B (envOf O E) O)).via (rctrlA z.cap (envOf O E) z.n false) { U := U }).map fun _ => false)⟩
end
end Threshold.Moulin.Ora
