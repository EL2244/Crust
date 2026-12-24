import AccountVoids.HistorySlotProgs
import LedgerRules.BuiltSlotDesign
import LedgerRules.PartlessNode
import LedgerRules.DeviceSigner
/-! Literal voids on the diskless sisters of tabB and tabA with the device signD, no ask and the split tag: two-sorted laws. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
namespace LedgerRules.LiteralVoids
section
open LedgerRules.ChainCircuits
variable [LedgerRules.ChainCircuits.Stream] {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (v : W) (key : W → W) (idle : W → Bool)
def yV : Core W := { nodeB P Hs true W o with sign := signD o P }
def yN : Core W := { nodeN P Hs true none W o with sign := signD o P }
def lyV : Core W := lit (o.num 0) v (yV o P Hs) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) key idle
def lyN : Core W := lit (o.num 0) v (yN o P Hs) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) key idle
end
namespace TermBytesModel
open LedgerRules.ChainCircuits hiding S R
open Lean Meta Elab Tactic in
elab "opQ" : tactic => liftMetaTactic1 fun m => m.withContext do
  let some g ← getG m | failure
  let red (e : Expr) : MetaM Expr := do
    let e := tidy e; let as := e.getAppArgs
    let .const c _ := e.getAppFn | failure
    let some p := (← getEnv).getProjectionFnInfo? c | failure
    unless as.size > 0 && as[0]!.isAppOf ``hQuads do failure
    let some u ← unfoldDefinition? as[0]! | failure
    let some v ← projectCore? (← whnfCore u) p.i | failure
    let v := match v with | .proj _ _ s => mkApp e.getAppFn s | v => v
    return (mkAppN v (as.extract 1 as.size)).headBeta
  withLocalDeclD `t (tgt g.S) fun t => do reGoal m g t (← red g.e) (← red (mkApp g.y t))
macro "parQuad" : tactic => `(tactic| (par <;> try (opQ; par <;> try (opQ; par))))
variable [LedgerRules.ChainCircuits.Stream] [S : Src] {Z : Par} [Emp Z] {two : Bool} {Kc d m : Nat}
instance {Z two d m Kc} : Mp ((hQuads Z two d m Kc).S Term) fun t => (hQuads Z two d m Kc).S t.W := inferInstanceAs (Mp (ChainCircuits.Win Term × Ch Term) fun t => ChainCircuits.Win t.W × Ch t.W)
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.g0_3 {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Pos.g0 (val S.o) Z (hQuads Z two d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Pos.g0 (val t.o) Z (hQuads Z two d m Kc) (mp t a3) a4 (mp t a5) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Pos.g0
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.g1_3 {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Pos.g1 (val S.o) Z (hQuads Z two d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Pos.g1 (val t.o) Z (hQuads Z two d m Kc) (mp t a3) a4 (mp t a5) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Pos.g1
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.cks_3 {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Pos.cks (val S.o) Z (hQuads Z two d m Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Pos.cks (val t.o) Z (hQuads Z two d m Kc) (mp t a3) (mp t a4) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Pos.cks
theorem LibMirrorModel.LedgerRules.ChainCircuits.V_3 {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.V (val S.o) Z (hQuads Z two d m Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.V (val t.o) Z (hQuads Z two d m Kc) (mp t a3) (mp t a4) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.V
theorem LibMirrorModel.LedgerRules.ChainCircuits.R_3 {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.R S.o Z (hQuads Z two d m Kc) box a4 a5) fun t => _root_.LedgerRules.ChainCircuits.R t.o Z (hQuads Z two d m Kc) box (mp t a4) (mp t a5) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.R
theorem LibMirrorModel.LedgerRules.ChainCircuits.genesis_3   : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.genesis S.o Z (hQuads Z two d m Kc)) fun t => _root_.LedgerRules.ChainCircuits.genesis t.o Z (hQuads Z two d m Kc) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.genesis
theorem LibMirrorModel.LedgerRules.ChainCircuits.St.sp_3 {a2 : St Term ((hQuads Z two d m Kc).S Term)}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.St.sp S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.St.sp t.o Z (mp t a2) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.St.sp
theorem LibMirrorModel.LedgerRules.ChainCircuits.apply_3 {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.apply S.o Z (hQuads Z two d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.apply t.o Z (hQuads Z two d m Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.apply
theorem LibMirrorModel.LedgerRules.ChainCircuits.Plan.body_3 {a3} {a4} {a5} {a6}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Plan.body S.o Z (hQuads Z two d m Kc) a3 a4 a5 a6) fun t => _root_.LedgerRules.ChainCircuits.Plan.body t.o Z (hQuads Z two d m Kc) (mp t a3) a4 a5 (mp t a6) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Plan.body
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.push_3 {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.push S.o Z (hQuads Z two d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Arch.push t.o Z (hQuads Z two d m Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.push
theorem LibMirrorModel.LedgerRules.ChainCircuits.arch_3 {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.arch S.o Z (hQuads Z two d m Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.arch t.o Z (hQuads Z two d m Kc) (mp t a3) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.arch
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.find_3 {a2 : Arch Term ((hQuads Z two d m Kc).S Term)} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.find S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.find t.o Z (mp t a2) a3 (mp t a4) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.find
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.lift_3 {a2 : Arch Term ((hQuads Z two d m Kc).S Term)} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.lift S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.lift t.o Z (mp t a2) a3 a4 := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.lift
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.live_3 {a3 : Arch Term ((hQuads Z two d m Kc).S Term)} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.live S.o Z (hQuads Z two d m Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.live t.o Z (hQuads Z two d m Kc) (mp t a3) (mp t a4) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.live
theorem LibMirrorModel.LedgerRules.ChainCircuits.prove_3 {a3 : Arch Term ((hQuads Z two d m Kc).S Term)} {a5} {a6} {a7} {a8} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, TermBytesModel.R (fc x) fun t => fc' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.prove S.o Z (hQuads Z two d m Kc) a3 fc a5 a6 a7 a8) fun t => _root_.LedgerRules.ChainCircuits.prove t.o Z (hQuads Z two d m Kc) (mp t a3) (fc' t) (mp t a5) (mp t a6) a7 a8 := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.prove
theorem LibMirrorModel.LedgerRules.ChainCircuits.accept_3 {a3 : Arch Term ((hQuads Z two d m Kc).S Term)} {a4 a5} : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.accept S.o Z (hQuads Z two d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.accept t.o Z (hQuads Z two d m Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; rw [acc0]; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.accept
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.born_3 {a1 : Arch Term ((hQuads Z two d m Kc).S Term)} {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.born Z a1 a2) fun t => _root_.LedgerRules.ChainCircuits.Arch.born Z (mp t a1) (mp t a2) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.born
theorem LibMirrorModel.LedgerRules.ChainCircuits.Arch.store_3 {a3 : Arch Term ((hQuads Z two d m Kc).S Term)}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Arch.store S.o Z (hQuads Z two d m Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.Arch.store t.o Z (hQuads Z two d m Kc) (mp t a3) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.store
theorem LibMirrorModel.LedgerRules.ChainCircuits.wants_3 {a3} {a4} {a5} {a6} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, TermBytesModel.R (fc x) fun t => fc' t (mp t x)) : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.wants S.o Z (hQuads Z two d m Kc) a3 a4 a5 a6 fc) fun t => _root_.LedgerRules.ChainCircuits.wants t.o Z (hQuads Z two d m Kc) (mp t a3) (mp t a4) a5 a6 (fc' t) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.wants
theorem LibMirrorModel.LedgerRules.ChainCircuits.agg_3 {a2 : Arch Term ((hQuads Z two d m Kc).S Term)} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.agg S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.agg t.o Z (mp t a2) a3 (mp t a4) := by unf; parQuad
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.agg
instance {key idle} : CM (lyV S.o Z (hQuads Z two d m Kc) (.adv 0) key idle) fun t => yV t.o Z (hQuads Z two d m Kc) := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term), mp (α := Blk Term), mp (α := St Term ((hQuads Z two d m Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance {key idle} : CM (lyN S.o Z (hQuads Z two d m Kc) (.adv 0) key idle) fun t => yN t.o Z (hQuads Z two d m Kc) := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term × List (Piece Term)), mp (α := Blk Term), mp (α := St Term ((hQuads Z two d m Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
theorem lawsB {key idle} : Laws (lyV S.o Z (hQuads Z two d m Kc) (.adv 0) key idle) ∧ Laws (lyN S.o Z (hQuads Z two d m Kc) (.adv 0) key idle) := by
  constructor <;> constructor <;> opn <;> first | infer_instance | exact dN | exact dQ | exact dP | exact fun {_} => .all fun _ => rfl | parQuad
end TermBytesModel
end LedgerRules.LiteralVoids
