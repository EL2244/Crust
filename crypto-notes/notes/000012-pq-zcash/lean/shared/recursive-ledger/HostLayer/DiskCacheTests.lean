import HostLayer.SyncBootAdopt
import LedgerRules.TermOrder
/-! Tests: the disks are many and read; caches with a rule removed lose. -/
namespace LedgerRules.HostCore.DiskMutantTests
open LedgerRules.ChainCircuits
def P0 : Par := { C := 2, lgE := 2, L := 0, lag := 1, dI := 3, dH := 5, room := 8, MAX := 1000, maxN := 2, own := false }
def accts : List Acct := [(0, 0), (1, 0), (1, 1)]
theorem ord : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  cases h : a.slt b; cases g : b.slt a
  · exact .inl (Term.slt_total a b h g)
  · exact .inr (.inr g)
  · exact .inr (.inl h)⟩
abbrev Hs := hGap P0 false 8
abbrev o := symOps
/-- deposit to (1,0); credit at block 1; spend in block 2; look again at 2; fork 3 above block 1; last: credit from disk d at tip t -/
def ms (c : Core Term) (d t : Nat) : List (Move c) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, 0), 9, 0)], pub := -11, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 1 0 1 0 [], .mine 0 [0], .credit (1, 0) (.out 0 0) 0 1,
   .plan 1 1 1 { ins := [((1, 0), .out 0 0)], outs := [], pub := 9, cap := 0, chg := .acct (1, 0) } 0,
   .join 1 [] [], .press 1 [], .prove 1 2 1 0 0 [], .mine 1 [1], .credit (1, 0) (.out 0 0) 3 2, .mine 1 [], .reveal (.disk 1 4), .credit (1, 0) (.out 0 0) d t]
/-- blocks, credits, distinct disks of party 1, games lost -/
def go (X : Cached (core o P0 Hs fun _ => 0)) (d t : Nat) := (run (symEnv accts [.pool]) (World.start X.core) (ms _ d t)).map fun w =>
  (w.nodes.length, w.credits.map (·.2.2), (diskIds w 1).length, [Game.stateless, .phantom, .receive, .survive, .supply, .spend].filter (win .fresh (symEnv accts [.pool]) w))
/-- mutants of the host with notes and flags on the disk (acc1): the box after Sync is replaced by f (old disk, synced disk) -/
def mu (f : D1 o P0 Hs → D1 o P0 Hs → List (Ent (sysG _ nid1 (hit1 o P0 Hs)))) : Cached (core o P0 Hs fun _ => 0) :=
  { g1 o P0 Hs with accept := fun k (d : D1 o P0 Hs) ch _ x => let e := d.sync k ch; acc1 k (e.setBox (f d e)) x }
def noMark := mu fun d e => e.v.box.map fun y => if d.v.box.any (fun z => z.x = y.x ∧ z.dead = 0) then { y with dead := 0 } else y
def noReset := mu fun d e => e.v.box.map fun y => (d.v.box.find? fun z => z.x = y.x ∧ z.dead ≠ 0).getD y
def noDrop := mu fun d e => e.v.box ++ d.v.box.filter fun z => e.v.box.all (·.x ≠ z.x)
/-- then: a branch without the note, where the coalition delivers it -/
def go2 (X : Cached (core o P0 Hs fun _ => 0)) : Option (List Nat × List Game) := let E := symEnv accts [.pool]; do
  let w ← run E (World.start X.core) (ms X.core 4 3 ++ [Move.mine 0 [], Move.reveal (.note (.out 0 0))])
  let w ← run E w [.deliver (1, 0) (← noteAt w (.out 0 0)) 4, .credit (1, 0) (.got 0) 1 4]
  some (w.credits.map (·.2.2), [Game.stateless, .phantom].filter (win .fresh E w))
theorem mutants : (go noMark 1 2).map (·.2.2.2) = some [.stateless, .phantom, .supply, .spend] ∧ (go noReset 4 3).map (·.2.2.2) = some [.stateless] ∧
    (go2 noDrop).map (·.2) = some [.stateless, .phantom] := by decide +kernel
/-- the archive host, and the same with flags that a reorg does not reset in its planner only: balances agree, outputs do not -/
def go3 (X : Cached (coreS o P0 Hs (fun _ => 0) (arch o P0 Hs))) := (run (symEnv accts [.pool]) (World.start X.core) (ms _ 4 3)).map fun w =>
  ((diskIds w 1).length, [Game.stateless, .phantom, .receive, .survive].filter (win .fresh (symEnv accts [.pool]) w))
def stale : Cached (coreS o P0 Hs (fun _ => 0) (arch o P0 Hs)) :=
  { s1 o P0 Hs with part := fun k (d : D1 o P0 Hs) ch q co => if flagged d q then none else (s1 o P0 Hs).part k d ch q co }
theorem planner : go3 (s3 o P0 Hs) = some (5, []) ∧ go3 stale = some (5, [.stateless]) := by decide +kernel
end LedgerRules.HostCore.DiskMutantTests
#print axioms LedgerRules.HostCore.DiskMutantTests.planner
#print axioms LedgerRules.HostCore.DiskMutantTests.mutants
