import Model.AX.Stmt
import Model.SC.Final
/-! The clock of the model, with adaptive corruptions. -/
namespace E2E.AC
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} {α : Type}

inductive CCmdA (K : Kem1) | c (x : CCmd K) | corrupt (p : Party)
def upC : Prog (RCmd K) (RAns K) α → Prog (RCmdA K) (RAnsA K) α
  | .ret x => .ret x
  | .ask q k => .ask (.c q) fun a => match a with | .a y => upC (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => upC (k b)
/-- The clock, and the parties that are corrupted. -/
abbrev CS := CSt × List Party
/-- The command names a process of a corrupted party. -/
def Struck (c : CS) : CCmd K → Prop
  | .base q => ∃ h X, (q.target = some h ∨ q = .copy h) ∧ c.1.procs[h]? = some X ∧ X.p ∈ c.2
  | _ => False
noncomputable def clkA (C : Clock) (c : CS) : CCmdA K → Prog (RCmdA K) (RAnsA K) (RAnsA K × CS)
  | .c x => if Struck c x then .ret (.a .quiet, c) else (upC (clk C c.1 x)).map fun r => (.a r.1, r.2, c.2)
  | .corrupt p => .ask (.corrupt p) fun a => .ret (a, c.1, match a with | .opened _ => p :: c.2 | _ => c.2)
abbrev CAdvA (K : Kem1) (α : Type) := Env → Prog (CCmdA K) (RAnsA K) α
noncomputable def timedA (C : Clock) (A : CAdvA K α) : RAdvA K (α × CS) := fun E => (A E).via (clkA C) ({}, [])
noncomputable def clockedA (C : Clock) (A : CAdvA K α) : RAdvA K α := fun E => (timedA C A E).map (·.1)
/-- The end fin, if the windows are calm or each session is tolerated, for the committees at the end. -/
def CalmA (C : Clock) (U : Setup) (c : CSt) : Prop := ∀ d, Dated.holds .act C (U.com d) d c
noncomputable def calmOrA (C : Clock) (fin : EndA K α) : EndA K (α × CS) := fun E o U s =>
  if CalmA C U o.2.1 ∨ BorneA U s then fin E o.1 U s else .ret false
def CCmdA.cost (f : RCmd K → Nat) (n : Nat) : CCmdA K → Nat | .c x => x.cost f | .corrupt _ => n
def CWithinA (A : CAdvA K α) (qH qR qM qA : Nat) : Prop :=
  ∀ E, Prog.Budget (CCmdA.cost RCmd.isHash 0) (A E) qH ∧ Prog.Budget (CCmdA.cost RCmd.isRo 0) (A E) qR ∧
    Prog.Budget (CCmdA.cost RCmd.isMsg 1) (A E) qM ∧ Prog.Budget (CCmdA.cost RCmd.isKeyed 0) (A E) qA
def StmtTimed (K : Kem1) : Prop := ∀ (C : Clock) (α : Type) (A : CAdvA K α) qH qR qM qA, CWithinA A qH qR qM qA →
  WithinA (timedA C A) qH qR qM qA ∧ WithinA (clockedA C A) qH qR qM qA
/-- On the ideal store, calm windows give the premise on sessions. -/
def StmtCalm (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (C : Clock) (α : Type) (A : CAdvA K α)
    (fin : EndA K α), 0 < C.per →
  rplayA U cap np named (fun _ _ => True) (timedA C A) (calmOrA C fin) (boxLE K cd nk cm) ≤
    rplayA U cap np named BorneA (clockedA C A) fin (boxLE K cd nk cm)
def StmtStoreT (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (C : Clock) (qH qR qM qA : Nat) (α : Type)
    (A : CAdvA K α) (δ γ : Rat) (fin : EndA K α), 0 < C.per → CWithinA A qH qR qM qA → K.toKem.Good δ γ → c.np ≤ 2 ^ 120 → OnlyHA fin →
  rplayA U cap c.np named (fun _ _ => True) (timedA C A) (calmOrA C fin) (boxRA K cd c.nk c.cm) ≤
    rplayA U cap c.np named BorneA (clockedA C A) fin (boxLE K cd c.nk c.cm) +
      (advOpen K c.nk c.cm (kemA cd U cap c.np named (clockedA C A)) + roLossA c γ qR qM)

end E2E.AC
