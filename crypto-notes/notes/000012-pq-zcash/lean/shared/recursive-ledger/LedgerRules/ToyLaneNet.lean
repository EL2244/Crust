import LedgerRules.BuiltLaneNode
import LedgerRules.LaneNetworkRun
import LedgerRules.UpgradeSchedule
import LedgerRules.BranchTable
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.ChainCircuits.TransparentLane
/-- the lane laneNet meets the premises of end_lane (at net.H = shaH ln) -/
theorem net_run {o P net} {q : TransparentLane.Cf W4 LedgerRules.Bytes} (l h z) (a : LaneRun o P (laneNet net o q) l h z) : LaneRun o P (laneBuilt o q) (l.map fun b => (cutG b).1) h z.1 := by
  induction a with
  | nil => exact .nil
  | cons _ a ih =>
    simp only [laneNet, laneG, Except.bind] at a
    split at a; · cases a
    split at a <;> cases a
    exact .cons ih ‹block o q _ _ _ _ _ = _›
theorem net_ok {net : Prim} {a f} : LaneTies (cfNet net a f) net.H := ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
/-- the toy lane (lane1, sealed; its tests sg, val are ideal) gives Fresh -/
theorem toy_fresh {o : LedgerRules.Ops W4} {P R sg val iss hw cut dg ls ch z} (on : ∀ k, P.off k = false) (a : LaneRun o P ((lane1 o P R sg val iss hw).sealed P cut dg) ls ch z) : Fresh ch :=
  (paid_fresh (ls := ls.map fun b => (cut b).1) ((length_map _).trans a.run.2) (by simpa only [lblks, map_zipWith, zipWith_map_left] using (lane1_paid o P R on (sealed_run P (on _) a.run.1).1).1)).1
/-- a well-formed table with policy rows is a schedule for sched -/
theorem table_next {t l} (h : table? t = some l) {x y} (a : x ∈ l) (b : y ∈ l) (u : [x.2.ts, x.2.two] = [1, 0]) (r : x.2.r ≠ 0) : x.2.next y.2 = true := by
  have e := (table_ok h).2 x a y b; have o := (table_ok h).1 y b
  simp only [fixed, cons.injEq, and_true] at e u; simp only [next, o, Bool.and_eq_true, decide_eq_true_eq, cons.injEq, and_true, true_and]; omega
#print axioms toy_fresh
#print axioms table_next
#print axioms net_run
#print axioms net_ok
end CompiledCircuits.Cfg
