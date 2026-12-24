import LedgerRules.ConfigurationDials
import LedgerRules.TwoLaneClaim
/-! A row of the branch table, and what a block may carry. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
/-- the dials that a circuit reads -/
def Cfg.circ (c : Cfg) : List Nat := [c.net, c.C, c.lgE, c.dI, c.dH, c.pid, c.age, c.dv, c.two, c.K, c.dQuad, c.m, c.ts, c.r, c.d, c.sc]
/-- configuration, pin of the image that was checked under it (Cfg.imageBase), most cells a stamp -/
structure Br where
  (cfg pin : String)
  cap : Nat
/-- a node starts on the dials of the row alone, if the image shows the pin and its line par names the same circuits -/
def Br.start (b : Br) (pin par : String) : Option Cfg := do
  let c ← Cfg.read b.cfg; let i ← Cfg.read par
  guard (pin = b.pin && c.circ = i.circ && c.ok && LedgerRules.ChainCircuits.start c.P c.Hs); pure c
theorem Br.start_ok {b : Br} {pin par c} (h : b.start pin par = some c) : Cfg.read b.cfg = some c ∧ pin = b.pin ∧ c.ok = true := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, a, _, -, _, g, rfl⟩ := h; split at g; simp_all; cases g
/-- The container: the byte 1, then salt | proof, which the top's check consumes exactly -/
def openTop : LedgerRules.Bytes → Option LedgerRules.Bytes | 1 :: r => some r | _ => none
theorem openTop_inj {a b r} (x : openTop a = some r) (y : openTop b = some r) : a = b := by unfold openTop at x y; split at x <;> split at y <;> simp_all
/-- no word twice -/
def apart (l : List W4) : Bool := let s := l.mergeSort fun x y => !y.lt x; (s.zip s.tail).all fun x => x.1 != x.2
/-- The rule of checkTop: closed stamps only, one top (list, table, bytes) a stamp, 1 to cap cells, a table, distinct words -/
def closedTop (cap : Nat) (top : List W4 → List W4 → LedgerRules.Bytes → Bool) (q : StmTop W4 × LedgerRules.Bytes) : Bool :=
  0 < q.1.cells.length && q.1.cells.length ≤ cap && !q.1.table.isEmpty && apart (q.1.list true) && (openTop q.2).any (top (q.1.list true) q.1.table)
end CompiledCircuits
