import AccountVoids.CoreTypes
import AccountVoids.LiteralVoidMap
/-! The core: wallet and strangers; the designs meet Laws. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 300000
namespace LedgerRules.LiteralVoids.TermBytesModel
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
theorem LibMirrorModel.LedgerRules.ChainCircuits.key {a1} {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.key S.o a1 a2 a3) fun t => _root_.LedgerRules.ChainCircuits.key t.o (mp t a1) a2 a3 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.pak {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.pak S.o box a2 a3) fun t => _root_.LedgerRules.ChainCircuits.pak t.o box (mp t a2) a3 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.PK.hd {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.PK.hd S.o a1) fun t => _root_.LedgerRules.ChainCircuits.PK.hd t.o (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.PK.pk {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.PK.pk S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.PK.pk t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Note.cm {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Note.cm S.o a1) fun t => _root_.LedgerRules.ChainCircuits.Note.cm t.o (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.PK.mkk {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.PK.mkk S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.PK.mkk t.o Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.alOf {a2} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.alOf S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.alOf t.o Z (mp t a2) a3 a4 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Cell.link {a2} {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Cell.link S.o Z a2 a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Cell.link t.o Z (mp t a2) a3 a4 (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.SReq.acts {a0 : _root_.LedgerRules.ChainCircuits.SReq Term} {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.SReq.acts a0 a1) fun t => _root_.LedgerRules.ChainCircuits.SReq.acts (mp t a0) a1 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.SReq.chg {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.SReq.chg S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.SReq.chg t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.sumV {a0 : List (_root_.LedgerRules.ChainCircuits.Note Term)}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.sumV a0) fun t => _root_.LedgerRules.ChainCircuits.sumV (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.SReq.net {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.SReq.net S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.SReq.net t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.SReq.plain {a0 : _root_.LedgerRules.ChainCircuits.SReq Term}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.SReq.plain a0) fun t => _root_.LedgerRules.ChainCircuits.SReq.plain (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.mkCells {a2} {a3} {a4} {a8} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, TermBytesModel.R (fc x) fun t => fc' t (mp t x)) : ∀ {a5 a6 a7}, TermBytesModel.R (_root_.LedgerRules.ChainCircuits.mkCells Z fc a2 a3 a4 a5 a6 a7 a8) fun t => _root_.LedgerRules.ChainCircuits.mkCells Z (fc' t) (mp t a2) a3 (mp t a4) a5 a6 a7 (mp t a8) := by ind a8
section
local instance outM : Mp (Term × Nat × Term) fun t => t.W × Nat × t.W := ⟨fun t x => (mp t (sgW (.num 0) (.adv 0) x.1), x.2.1, mp t x.2.2)⟩
local instance reqM : Mp (Req (Note Term) Term) fun t => Req (Note t.W) t.W := ⟨fun t x => { ins := mp t x.ins, outs := mp t x.outs, pub := x.pub, cap := x.cap, chg := mp t (sgW (.num 0) (.adv 0) x.chg), memo := mp t x.memo, ext := x.ext }⟩
theorem draft0 {a4} {a5} {a6} {a8} {a9} {fl : Term → Bool} {fl' : ∀ t : Tgt, t.W → Bool} (hfl : ∀ x, TermBytesModel.R (fl x) fun t => fl' t (mp t x)) {fk : Acct → PK Term} {fk' : ∀ t : Tgt, Acct → PK t.W} (hfk : ∀ x, TermBytesModel.R (fk x) fun t => fk' t (mp t x)) :
    TermBytesModel.R (draft S.o Z fl fk a4 a5 a6 [] a8 a9) fun t => draft t.o Z (fl' t) (fk' t) a4 (mp t a5) (mp t a6) [] (mp t a8) (mp t a9) := by
  have e : ∀ x, (x == a5.chg) = (sgW (.num 0) (.adv 0) x == sgW (.num 0) (.adv 0) a5.chg) := fun x => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨congrArg _, fun h => (sg_sg x).symm.trans ((congrArg sg h).trans (sg_sg _))⟩
  unf; simp -zeta only [e, List.map_nil]; par
  · erw [tau_view _ _ _ _ _ _ _ _ _ _ (List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩)]
    show TermBytesModel.R ((parW S.o Z ++ S.o.H 33 [_, _] :: _ :: _ :: _ :: _ :: _ :: _) ++ List.flatMap (fun y : Term × Nat × Term => [sgW (.num 0) (.adv 0) y.1, S.o.num y.2.1, y.2.2]) _) fun t => (_ ++ t.o.H 33 [_, _] :: _) ++ _
    par; exact LibMirrorModel.LedgerRules.ChainCircuits.Note.cm
theorem req_sw (t) (q : Req (Note Term) Term) : mp t (swR (.num 0) (.adv 0) q) = Mp.mp (self := instMpReqTermW) t q := by
  simp only [mp, swR, List.map_map, Function.comp_def, show ∀ x : Term, sgW (.num 0) (.adv 0) (sgW (.num 0) (.adv 0) x) = x from sg_sg]
end
theorem draft1 {a4} {a5} {a6} {x' q' z'} (hx : TermBytesModel.R a4 x') (hq : TermBytesModel.R a5 q') (hz : TermBytesModel.R a6 z') {fl : Term → Bool} {fl' : ∀ t : Tgt, t.W → Bool} (hfl : ∀ x, TermBytesModel.R (fl x) fun t => fl' t (mp t x)) {fk : Acct → PK Term} {fk' : ∀ t : Tgt, Acct → PK t.W} (hfk : ∀ x, TermBytesModel.R (fk x) fun t => fk' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.draft S.o Z fl fk a4 (swR (.num 0) (.adv 0) a5) a6 [] none (zero S.o)) fun t => _root_.LedgerRules.ChainCircuits.draft t.o Z (fl' t) (fk' t) (x' t) (q' t) (z' t) [] none (zero t.o) := by
  refine R.sub (fun t y => draft t.o Z (fl' t) (fk' t) (x' t) y (z' t) [] none (zero t.o)) hq (R.subC (fun t y => draft t.o Z (fl' t) (fk' t) y _ (z' t) [] none (zero t.o)) hx
    (R.sub (fun t y => draft t.o Z (fl' t) (fk' t) _ _ y [] none (zero t.o)) hz (R.sub (fun t y => draft t.o Z (fl' t) (fk' t) _ _ _ [] none y) LibMirrorModel.LedgerRules.ChainCircuits.zero ?_)))
  simp only [← req_sw]; exact draft0 (a8 := none) hfl hfk
theorem CoreTerms.LedgerRules.ChainCircuits.draft : type_of% (@draft1 S Z _) := @draft1 S Z _
theorem ordR {a l ys} (h : TermBytesModel.R (a :: List.map (fun i : Nat => S.o.num i) l) ys) : TermBytesModel.R (tau 33 (a :: List.map (fun i : Nat => S.o.num i) l)) ys := (congrArg (TermBytesModel.R · ys) (tau_ord a l)).mpr h
theorem LibMirrorModel.LedgerRules.ChainCircuits.Draft.close {a4} {a5} {fw : Term → U} {fw' : ∀ t : Tgt, t.W → U} (hfw : ∀ x, TermBytesModel.R (fw x) fun t => fw' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Draft.close S.o Z box fw a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Draft.close t.o Z box (fw' t) (mp t a4) (mp t a5) := by
  unf; par <;> first | (refine ordR ?_; par) | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _ | _⟩ := a4 <;> exact .all fun _ => rfl)
theorem LibMirrorModel.LedgerRules.ChainCircuits.Cell.pos {a2} {a3} {a4} {a6} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, TermBytesModel.R (fc x) fun t => fc' t (mp t x)) {ff : Term → Option (Path Term Bool)} {ff' : ∀ t : Tgt, t.W → Option (Path t.W Bool)} (hff : ∀ x, TermBytesModel.R (ff x) fun t => ff' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Cell.pos S.o Z a2 a3 a4 fc a6 ff) fun t => _root_.LedgerRules.ChainCircuits.Cell.pos t.o Z (mp t a2) a3 (mp t a4) (fc' t) (mp t a6) (ff' t) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Plan.wits {a2} {a4} {a7} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, TermBytesModel.R (fc x) fun t => fc' t (mp t x)) {ff : Term → Option (Path Term Bool)} {ff' : ∀ t : Tgt, t.W → Option (Path t.W Bool)} (hff : ∀ x, TermBytesModel.R (ff x) fun t => ff' t (mp t x)) {fh : List (Bool × Term × U) → Option (List (Row Term U Bool))} {fh' : ∀ t : Tgt, List (Bool × t.W × U) → Option (List (Row t.W U Bool))} (hfh : ∀ x, TermBytesModel.R (fh x) fun t => fh' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Plan.wits S.o Z a2 fc a4 ff fh a7) fun t => _root_.LedgerRules.ChainCircuits.Plan.wits t.o Z (mp t a2) (fc' t) (mp t a4) (ff' t) (fh' t) (mp t a7) := by
  unf; par; exact LibMirrorModel.LedgerRules.ChainCircuits.zero
theorem LibMirrorModel.LedgerRules.ChainCircuits.Plan.body {a3} {a4} {a5} {a6}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Plan.body S.o Z (hGap Z two Kc) a3 a4 a5 a6) fun t => _root_.LedgerRules.ChainCircuits.Plan.body t.o Z (hGap Z two Kc) (mp t a3) a4 a5 (mp t a6) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Anc.word {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Anc.word S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.Anc.word t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.push {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.push S.o Z (hGap Z two Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Arch.push t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.arch {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.arch S.o Z (hGap Z two Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.arch t.o Z (hGap Z two Kc) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.find {a2 : Arch Term ((hGap Z two Kc).S Term)} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.find S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.find t.o Z (mp t a2) a3 (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.lift {a2 : Arch Term ((hGap Z two Kc).S Term)} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.lift S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.lift t.o Z (mp t a2) a3 a4 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.live {a3 : Arch Term ((hGap Z two Kc).S Term)} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.live S.o Z (hGap Z two Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.live t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.prove {a3 : Arch Term ((hGap Z two Kc).S Term)} {a5} {a6} {a7} {a8} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, TermBytesModel.R (fc x) fun t => fc' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.prove S.o Z (hGap Z two Kc) a3 fc a5 a6 a7 a8) fun t => _root_.LedgerRules.ChainCircuits.prove t.o Z (hGap Z two Kc) (mp t a3) (fc' t) (mp t a5) (mp t a6) a7 a8 := by unf; par
theorem acc0 (n : Note Term) (k : PK Term) : (n.pk == k.pk S.o Z) = (srW (.num 0) (.adv 0) n.rcm n.pk == k.pk S.o Z) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨fun h => (congrArg _ h).trans (sr_h ..), fun h => (sr2 ..).symm.trans ((congrArg _ h).trans (sr_h ..))⟩
theorem LibMirrorModel.LedgerRules.ChainCircuits.accept {a3 : Arch Term ((hGap Z two Kc).S Term)} {a4 a5} : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.accept S.o Z (hGap Z two Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.accept t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; rw [acc0]; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.postF {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.postF S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.postF t.o Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.post {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.post S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.post t.o Z (mp t a2) (mp t a3) := by
  rcases a3 with _ | ⟨⟨f, w⟩, _ | _⟩; exact .all fun _ => rfl; all_goals (cases w <;> first | exact .all fun _ => rfl | (show TermBytesModel.R (Option.map _ _) fun t => Option.map _ _; par))
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.born {a1 : Arch Term ((hGap Z two Kc).S Term)} {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.born Z a1 a2) fun t => _root_.LedgerRules.ChainCircuits.Arch.born Z (mp t a1) (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.store {a3 : Arch Term ((hGap Z two Kc).S Term)}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.store S.o Z (hGap Z two Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.Arch.store t.o Z (hGap Z two Kc) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.wants {a3} {a4} {a5} {a6} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, TermBytesModel.R (fc x) fun t => fc' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.wants S.o Z (hGap Z two Kc) a3 a4 a5 a6 fc) fun t => _root_.LedgerRules.ChainCircuits.wants t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) a5 a6 (fc' t) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.rowKey {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.rowKey S.o a1) fun t => _root_.LedgerRules.ChainCircuits.rowKey t.o (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.agg {a2 : Arch Term ((hGap Z two Kc).S Term)} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.agg S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.agg t.o Z (mp t a2) a3 (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.moves {a2} {a4} {fo : Fact Term → Option (Wit Term)} {fo' : ∀ t : Tgt, Fact t.W → Option (Wit t.W)} (hfo : ∀ x, TermBytesModel.R (fo x) fun t => fo' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.moves S.o Z a2 fo a4) fun t => _root_.LedgerRules.ChainCircuits.moves t.o Z (mp t a2) (fo' t) (mp t a4) := by
  unf; par; erw [sr_h]; exact LibMirrorModel.LedgerRules.ChainCircuits.Pos.y
theorem LibMirrorModel.LedgerRules.ChainCircuits.dPackS {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.dPackS S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.dPackS t.o Z (mp t a2) := by unf; par
instance {key idle} : CM (litV S.o Z (hGap Z two Kc) em (.adv 0) key idle) fun t => designV Z two Kc em t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term), mp (α := Blk Term), mp (α := St Term ((hGap Z two Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance  : Mp (Piece Term) fun t => Piece t.W := ⟨fun t x => { rank := x.rank, anc := x.anc, word := mp t x.word, live := mp t x.live, dead := mp t x.dead }⟩
instance {key idle} : CM (litN S.o Z (hGap Z two Kc) em (.adv 0) key idle) fun t => node Z (hGap Z two Kc) em none t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term × List (Piece Term)), mp (α := Blk Term), mp (α := St Term ((hGap Z two Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
theorem lawsGap {key idle} : Laws (litV S.o Z (hGap Z two Kc) em (.adv 0) key idle) ∧ Laws (litN S.o Z (hGap Z two Kc) em (.adv 0) key idle) := by
  constructor <;> constructor <;> opn <;> first | infer_instance | exact dN | exact dQ | exact dP | exact fun {_} => .all fun _ => rfl | par
end LedgerRules.LiteralVoids.TermBytesModel
