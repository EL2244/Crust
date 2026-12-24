import RecursiveVerifier.NodeText
import RecursiveVerifier.GateAlgebraRelations
import LedgerRules.PayHiddenChildCheck
import LedgerRules.GlueRelation
/-! The capped recursive design: the seven nodes and the tests of their relations. Bands, children, keys are fixed here; AdC is advice. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.RecursiveRows.CappedTexts RecursiveVerifier.NodeText List
/-- child ids have 3 bits; the seal, never a child, has id 2^3 -/
def ids7 : List Nat := [1, 2, 3, 4, 5, 6, 8]
def kd (s : String) : Leaf.Dg := encW (LedgerRules.BackendDecider.of4 (LedgerRules.BackendDecider.dk ("pq shielded test" ++ s) #[]))
/-- The ids, with the names used in Lean in brackets: pay 1, sign (null) 2, join (mg) 3, finish (rl) 4, gather (ye) 5, walk (my) 6, seal 8. t0, t1 are the halves of the simulation trapdoor's public constant. -/
def nd7 (t0 t1 : Leaf.Dg) (i : Nat) : Nd := let n := fun i l h t k z => (⟨i, l, h, t, k, 13, 3, z, z, kd "agg", kd "fp", kd "fc", kd "td", t0, t1⟩ : Nd); let z := ([1, 2, 3, 4], spZ); let y := ([5, 6], spY)
  if i = 1 then n 1 0 0 none [] true else if i = 2 then n 2 0 0 none [] true else if i = 3 then n 3 1 12 none [z, z] true else if i = 4 then n 4 1 13 none [z] true
  else if i = 5 then n 5 6 18 none (replicate 4 ([4], spZ)) true else if i = 6 then n 6 7 19 none [y, y] true else n 8 20 20 (some 19) [([6], spY)] false
/-- node texts and relations by id; row files and their verifiers (0, 1 in null, 2 in rl); the history child; a free variable -/
structure AdC where
  (f a r g : Nat → Prog × Lay)
  (gh he : Prog × Lay)
  hm : HiddenVerifierText.Map
  j : Nat
def pc7 (p : Prog × Lay) : List Nat := p.1.port.map (·.2)
variable (c : Cfg) (d : AdC) (b : ByteArray) (n : Nat)
def os7 : List Nat := [8, 12 + c.d + 2 ^ c.d]
def row7 (k : Nat) : Bool := rowR.checkCL c.cv [c.G] b n d.j false (d.r k).1 (d.r k).2 [d.g k]
/-- the relation of id i on the file b, its ports on the node's -/
def app7 (i : Nat) : Bool := let F := pc7 (d.f i); let p := d.a i; let q := fun k => (pc7 (d.r k)).take 4; let t := fun (R : Rel Ck) e => R.checkC c.cv b n (F ++ e) p.1 p.2
  if i = 1 then c.checkR b n d.j p.1 p.2 d.gh d.hm d.he && (pc7 p).take 4 = F else if i = 2 then (c.row7 d b n 0 && c.row7 d b n 1) && t (gR c.d 1 false c.os7) (q 0 ++ q 1)
  else if i = 3 then t (mgR c.P) [] else if i = 4 then c.row7 d b n 2 && t (rlCapR c.P c.d 1 13) (q 2) else if i = 5 then t (yeR c.P 4) [] else if i = 6 then t (myR c.P 1800) [] else F.take 4 = F.drop 4
end CompiledCircuits.Cfg
