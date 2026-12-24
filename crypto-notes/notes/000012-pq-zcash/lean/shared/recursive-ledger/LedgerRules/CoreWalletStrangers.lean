import LedgerRules.CoreNodeFacts
import LedgerRules.NodeCore
/-! The core: wallet and strangers; the designs meet Laws. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace LedgerRules.Law.MachineLibrary
open LedgerRules.ChainCircuits hiding S R
section
open Lean Meta Elab Tactic
partial def opnE (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
  let e := e.headBeta
  let .const c _ := e.getAppFn | return .continue e
  if let some p := (← getEnv).getProjectionFnInfo? c then
    if p.ctorName == ``Core.mk && e.getAppNumArgs ≥ 2 then
      let s := e.getAppArgs[1]!.headBeta
      if s.getAppFn.isConst then
        if let some v ← projectCore? (← whnfD s) p.i then return .visit (mkAppN v (e.getAppArgs.extract 2 e.getAppNumArgs)).headBeta
  if e.getAppNumArgs == 4 && (← isInstance c) then
    let ty ← inferType e
    if ty.isAppOfArity ``Mp 3 && (← inferType e.appArg!).isAppOf ``CM && e.getAppArgs[1]!.getAppFn.isConst then
      if let some (_, i, _) ← mpFor ty.getAppArgs[0]! (← opnE ty.getAppArgs[1]!) then return .done i
  return .continue e)
/-- open the fields of a named core -/
elab "opn" : tactic => liftMetaTactic1 fun m => m.withContext do m.replaceTargetDefEq (← opnE (← instantiateMVars (← m.getType)))
end
variable [S : Src] {Z : Par} [Emp Z] {two : Bool} {Kc : Nat} {em : Bool}
theorem ProgramTerms.LedgerRules.ChainCircuits.key {a1} {a2} {a3}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.key S.o a1 a2 a3) fun t => _root_.LedgerRules.ChainCircuits.key t.o (mp t a1) a2 a3 := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.pak {a2} {a3}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.pak S.o box a2 a3) fun t => _root_.LedgerRules.ChainCircuits.pak t.o box (mp t a2) a3 := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.PK.hd {a1}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.PK.hd S.o a1) fun t => _root_.LedgerRules.ChainCircuits.PK.hd t.o (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.PK.pk {a2}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.PK.pk S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.PK.pk t.o Z (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Note.cm {a1}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Note.cm S.o a1) fun t => _root_.LedgerRules.ChainCircuits.Note.cm t.o (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.PK.mkk {a2} {a3}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.PK.mkk S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.PK.mkk t.o Z (mp t a2) (mp t a3) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.alOf {a2} {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.alOf S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.alOf t.o Z (mp t a2) a3 a4 := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Cell.link {a2} {a3} {a4} {a5}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Cell.link S.o Z a2 a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Cell.link t.o Z (mp t a2) a3 a4 (mp t a5) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.SReq.acts {a0 : _root_.LedgerRules.ChainCircuits.SReq Term} {a1}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.SReq.acts a0 a1) fun t => _root_.LedgerRules.ChainCircuits.SReq.acts (mp t a0) a1 := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.SReq.chg {a2}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.SReq.chg S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.SReq.chg t.o Z (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.sumV {a0 : List (_root_.LedgerRules.ChainCircuits.Note Term)}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.sumV a0) fun t => _root_.LedgerRules.ChainCircuits.sumV (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.SReq.net {a2}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.SReq.net S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.SReq.net t.o Z (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.SReq.plain {a0 : _root_.LedgerRules.ChainCircuits.SReq Term}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.SReq.plain a0) fun t => _root_.LedgerRules.ChainCircuits.SReq.plain (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.mkCells {a2} {a3} {a4} {a8} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, MachineLibrary.R (fc x) fun t => fc' t (mp t x)) : ∀ {a5 a6 a7}, MachineLibrary.R (_root_.LedgerRules.ChainCircuits.mkCells Z fc a2 a3 a4 a5 a6 a7 a8) fun t => _root_.LedgerRules.ChainCircuits.mkCells Z (fc' t) (mp t a2) a3 (mp t a4) a5 a6 a7 (mp t a8) := by ind a8
theorem ProgramTerms.LedgerRules.ChainCircuits.draft {a4} {a5} {a6} {a7} {a8} {a9} {fl : Term → Bool} {fl' : ∀ t : Tgt, t.W → Bool} (hfl : ∀ x, MachineLibrary.R (fl x) fun t => fl' t (mp t x)) {fk : Acct → PK Term} {fk' : ∀ t : Tgt, Acct → PK t.W} (hfk : ∀ x, MachineLibrary.R (fk x) fun t => fk' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.draft S.o Z fl fk a4 a5 a6 a7 a8 a9) fun t => _root_.LedgerRules.ChainCircuits.draft t.o Z (fl' t) (fk' t) a4 (mp t a5) (mp t a6) (mp t a7) (mp t a8) (mp t a9) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Draft.close {a4} {a5} {fw : Term → U} {fw' : ∀ t : Tgt, t.W → U} (hfw : ∀ x, MachineLibrary.R (fw x) fun t => fw' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Draft.close S.o Z box fw a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Draft.close t.o Z box (fw' t) (mp t a4) (mp t a5) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Cell.pos {a2} {a3} {a4} {a6} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, MachineLibrary.R (fc x) fun t => fc' t (mp t x)) {ff : Term → Option (Path Term Bool)} {ff' : ∀ t : Tgt, t.W → Option (Path t.W Bool)} (hff : ∀ x, MachineLibrary.R (ff x) fun t => ff' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Cell.pos S.o Z a2 a3 a4 fc a6 ff) fun t => _root_.LedgerRules.ChainCircuits.Cell.pos t.o Z (mp t a2) a3 (mp t a4) (fc' t) (mp t a6) (ff' t) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Plan.wits {a2} {a4} {a7} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, MachineLibrary.R (fc x) fun t => fc' t (mp t x)) {ff : Term → Option (Path Term Bool)} {ff' : ∀ t : Tgt, t.W → Option (Path t.W Bool)} (hff : ∀ x, MachineLibrary.R (ff x) fun t => ff' t (mp t x)) {fh : List (Bool × Term × U) → Option (List (Row Term U Bool))} {fh' : ∀ t : Tgt, List (Bool × t.W × U) → Option (List (Row t.W U Bool))} (hfh : ∀ x, MachineLibrary.R (fh x) fun t => fh' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Plan.wits S.o Z a2 fc a4 ff fh a7) fun t => _root_.LedgerRules.ChainCircuits.Plan.wits t.o Z (mp t a2) (fc' t) (mp t a4) (ff' t) (fh' t) (mp t a7) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Plan.body {a3} {a4} {a5} {a6}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Plan.body S.o Z (hGap Z two Kc) a3 a4 a5 a6) fun t => _root_.LedgerRules.ChainCircuits.Plan.body t.o Z (hGap Z two Kc) (mp t a3) a4 a5 (mp t a6) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Anc.word {a2}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Anc.word S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.Anc.word t.o Z (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.push {a3} {a4} {a5}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.push S.o Z (hGap Z two Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Arch.push t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.arch {a3}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.arch S.o Z (hGap Z two Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.arch t.o Z (hGap Z two Kc) (mp t a3) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.find {a2 : Arch Term ((hGap Z two Kc).S Term)} {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.find S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.find t.o Z (mp t a2) a3 (mp t a4) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.lift {a2 : Arch Term ((hGap Z two Kc).S Term)} {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.lift S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.lift t.o Z (mp t a2) a3 a4 := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.live {a3 : Arch Term ((hGap Z two Kc).S Term)} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.live S.o Z (hGap Z two Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.live t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.prove {a3 : Arch Term ((hGap Z two Kc).S Term)} {a5} {a6} {a7} {a8} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, MachineLibrary.R (fc x) fun t => fc' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.prove S.o Z (hGap Z two Kc) a3 fc a5 a6 a7 a8) fun t => _root_.LedgerRules.ChainCircuits.prove t.o Z (hGap Z two Kc) (mp t a3) (fc' t) (mp t a5) (mp t a6) a7 a8 := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.postF {a2} {a3}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.postF S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.postF t.o Z (mp t a2) (mp t a3) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.post {a2} {a3}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.post S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.post t.o Z (mp t a2) (mp t a3) := by
  rcases a3 with _ | ⟨⟨f, w⟩, _ | _⟩; exact .all fun _ => rfl; all_goals (cases w <;> first | exact .all fun _ => rfl | (show MachineLibrary.R (Option.map _ _) fun t => Option.map _ _; par))
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.born {a1 : Arch Term ((hGap Z two Kc).S Term)} {a2}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.born Z a1 a2) fun t => _root_.LedgerRules.ChainCircuits.Arch.born Z (mp t a1) (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.store {a3 : Arch Term ((hGap Z two Kc).S Term)}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.store S.o Z (hGap Z two Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.Arch.store t.o Z (hGap Z two Kc) (mp t a3) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.wants {a3} {a4} {a5} {a6} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, MachineLibrary.R (fc x) fun t => fc' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.wants S.o Z (hGap Z two Kc) a3 a4 a5 a6 fc) fun t => _root_.LedgerRules.ChainCircuits.wants t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) a5 a6 (fc' t) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.rowKey {a1}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.rowKey S.o a1) fun t => _root_.LedgerRules.ChainCircuits.rowKey t.o (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.agg {a2 : Arch Term ((hGap Z two Kc).S Term)} {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.agg S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.agg t.o Z (mp t a2) a3 (mp t a4) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.moves {a2} {a4} {fo : Fact Term → Option (Wit Term)} {fo' : ∀ t : Tgt, Fact t.W → Option (Wit t.W)} (hfo : ∀ x, MachineLibrary.R (fo x) fun t => fo' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.moves S.o Z a2 fo a4) fun t => _root_.LedgerRules.ChainCircuits.moves t.o Z (mp t a2) (fo' t) (mp t a4) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.dPackS {a2}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.dPackS S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.dPackS t.o Z (mp t a2) := by unf; par
instance : CM (design Z two Kc Term S.o) fun t => design Z two Kc t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term), mp (α := Blk Term), mp (α := St Term ((hGap Z two Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance lawsK : Laws (design Z two Kc Term S.o) := by constructor <;> opn <;> first | infer_instance | par
instance : CM (designS Z two Kc Term S.o) fun t => designS Z two Kc t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term), mp (α := Blk Term), mp (α := St Term ((hGap Z two Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance lawsS : Laws (designS Z two Kc Term S.o) := by constructor <;> opn <;> first | infer_instance | par
instance : CM (designV Z two Kc em Term S.o) fun t => designV Z two Kc em t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term), mp (α := Blk Term), mp (α := St Term ((hGap Z two Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance lawsV : Laws (designV Z two Kc em Term S.o) := by constructor <;> opn <;> first | infer_instance | par
instance  : Mp (Piece Term) fun t => Piece t.W := ⟨fun t x => { rank := x.rank, anc := x.anc, word := mp t x.word, live := mp t x.live, dead := mp t x.dead }⟩
instance {cap} : CM (node Z (hGap Z two Kc) em cap Term S.o) fun t => node Z (hGap Z two Kc) em cap t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term × List (Piece Term)), mp (α := Blk Term), mp (α := St Term ((hGap Z two Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance lawsN {cap} : Laws (node Z (hGap Z two Kc) em cap Term S.o) := by constructor <;> opn <;> first | infer_instance | par
#print axioms lawsN
#print axioms lawsV
end LedgerRules.Law.MachineLibrary
