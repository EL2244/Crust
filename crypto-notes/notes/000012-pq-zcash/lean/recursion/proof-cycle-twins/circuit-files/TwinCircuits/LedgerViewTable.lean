import LedgerRules.RegistryServiceChild
import LedgerRules.RegistryWideBlocks
import TwinCircuits.TwinFile
/-! The ledger's view of a twin table: the public digest words take the value of the header's last block. The ledger model's relations and frames are tested on that view; no verifier is read. -/
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.BackendDecider CompiledCircuits.FrameRows List TwinCircuits.FileTests
open CompiledCircuits.Cfg (Asg)
set_option autoImplicit false
def spCols (c : ℕ) : Bool := c = 167 ∨ 169 ≤ c ∧ c < 173
def via (r : ℕ → ℕ) (c : ℕ) : ℕ := if 169 ≤ c ∧ c < 173 then r (c - 169) else c
/-- block 0 is switched off -/
def fix (r : ℕ → ℕ) (w : Asg) (c : ℕ) : K := if c = 167 then 0 else w (via r c)
def tie (r : ℕ → ℕ) : List RowChecker.Row := (range 4).map fun j => toRow (eqR (vr (169 + j)) (vr (r j)))
/-- b' ties the digest words to u; b is b' with r in place of u -/
def viewOk (r u : ℕ → ℕ) (b b' : ByteArray) : Bool := let O := offs b'; let k := nc b'; let T := tableC b'
  ((tie u).all (· ∈ T) && (range 32).all fun q => nr b (offs b) q = nr b' O q) && allM b fun q j l => l.all (·.1 ≠ 167) && RowChecker.norm (l.map fun e => (via r e.1, e.2)) = RowChecker.norm ((matC b' O k q j).map fun e => (via u e.1, e.2))
variable (c : CompiledCircuits.Cfg) (z : Fs) (r : ℕ → ℕ → ℕ) (sv : AdQ)
def words (a : AdQ) : Bool := (range 55).all fun j => a.gh.2.var (193 + j) = vr (a.hm.c (193 + j))
/-- the ports of a child's statement, and their part of the advice -/
def bare (G : Stm) : Stm := ⟨[], [], G.port⟩
def strip (g : Ad) : Ad := (⟨g.1.ops.map fun | .app (.var i) a => .app (.var i) a | _ => .app (.cst 0) [], [], [], g.1.port⟩, g.2)
/-- okQ, svOk without the child's verifier -/
def relQ (R : Rel Ck) (y : ByteArray) (j : ℕ) (a : AdQ) : Bool := c.ok && [c.ts, c.dQuad, c.m, c.K] = [1, 13, 8, 16384] && R.checkCL c.cv [bare c.H] y (cap 5) j false a.p.1 a.p.2 [strip a.gh] && words a
def relS : Bool := (hR true).checkCL c.cvx [bare (ServiceTables.stm c.serv)] (z.b 3) (cap 5) z.e.j false (z.e.fi 3).1 (z.e.fi 3).2 [strip sv.gh] && words sv && (cap 3 = cap 5 ∧ c.dQuad = 13 ∧ cE c 9 = ChildRows.KA0)
def tabT (i : ℕ) : Array RowChecker.Row := (tabW z.b z.d i).filter (fun x => (TwinCircuits.FileTests.cols x).all (!spCols ·)) ++ (tie (r i)).toArray
def wideT (i : ℕ) : Bool := let d := z.d; let T := tabT z r i; let x := (index T).find; let a := d.part i; let n := (kids i).length; let F := pc (d.f i)
  CompiledCircuits.check T (cap i) (stmW (fr c i) (kn i)) x (d.f i).1 (d.f i).2 && if i = 18 then F.take 4 = (F.drop 4).take 4 else
    wideC c.P c.cv T x (cap i) n (wm i) S.sn S.sd F (c4 (a 1) 8) (c4 (a 0) 0) (fun j => c4 (a j) 0) (fun j => c4 (a (n + 2 + j)) 0) (fun j => c4 (a (n + 2 + j)) 4) a
def hsT : Bool := let e := z.e; let F := pc (z.d.f 1); let g := e.g 1
  ((glR c 1).checkX (cx c) (z.b 1) (cap 1) (bes e 1) (e.ds 1) (e.es 1) g.1 g.2 && filOk c z.b e 1 && pc g = F.take 8 ++ (F.drop 14).take 4 ++ (pc (file e 1)).take 4) && relQ c (hR false) (z.b 1) e.j e.h
def oneT (i : ℕ) : Bool := if wide i then wideT c z r i else frOk c z.b z.d i && if i = 1 then hsT c z else if i < 5 ∨ i = 10 then cacOk c z.b z.d.f z.e i else
  (if i = 5 then relQ c c.cut.R (z.b 5) z.d.j z.d.q && (pc z.d.q.p).take 4 = (pc (z.d.f 5)).take 4 else appOk c z.b z.d i) && rowsOk c z.b z.d i
/-- The test of the views z.b; it includes that the all-zero key is not a preimage of the simulation trapdoor's public constant -/
def ledOk : Bool := (c.next c && c.G.port.length = 8) && (relS c z sv && fB 0 33 27 Leaf.Z kT ⟨255, 0, 0, 0⟩ ≠ trap c.nt c.chid 0) && (par (oneT c z r) ids.toArray).all id
/-- the views against the twin files y (narrow ids; a wide file is its own view), whose ports F hold the roots where the ledger model's do -/
def seeOk (y : ℕ → ByteArray) (u : ℕ → ℕ → ℕ) (F : ℕ → List ℕ) : Bool := ids.all fun i => (if wide i then (range 4).all (256 ≤ r i ·) else viewOk (r i) (u i) (z.b i) (y i)) &&
  let P := pc (z.d.f i); (0 :: (range (kids i).length).map (4 + 10 * ·)).all fun o => (P.drop o).take 4 = ((F i).drop o).take 4 ∧ ((P.drop o).take 4).all (!spCols ·)
end CompiledCircuits.DerivationTables
