import RecursiveGate.ClosedInstanceTest
import RecursiveGate.HonestWideProof
import RecursiveGate.HashedVerifiers
/-! The closed instance with wide members, the test. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows RecursiveVerifier.NodeText.WideChildren
variable (R : Rg) (g : Gt) (n : ℕ) (F : ℕ → Fil) (E : Array Cx) (find : UInt64 → ℕ) (ix : K → ℕ) (r : Rgy)
/-- words a block in the file -/
def stv (i : ℕ) : ℕ := if (R.sh i).isRight then 212 else 208
def obW (j : ℕ) : Obj := let f := F j; ⟨f.id, f.rank, f.root, f.e, asg (stv R f.id) f.w⟩
def pwF (w : Shw) (j : ℕ) : Pw := let f := F j; ⟨NodeText.sp w.s 0, w.s.As, lq w.l0, w.ls.map lq, R.lay.en f.id, f.st, f.w, f.km⟩
/-- the trees of object j; they have the numbers 16 j, .. -/
def trsW (j : ℕ) : List Tr := (R.sh (F j).id).elim (fun _ => [(pfF R F j).T0, (pfF R F j).T1]) fun w => (pwF R F w j).Y.1
def treeW (τ : ℕ) : Tr := (trsW R F (τ / 16)).getD (τ % 16) noT
def Gt.VA : ℕ → ℕ → Vr := vrA g.key g.k g.S
def honJ (j : ℕ) : Bool := let f := F j; let c := g.cap f.id
  f.id ∈ R.ids && rowsB (stv R f.id) f.w (R.C f.id) R.k (R.sh f.id).isRight (R.s f.id).nb (1 :: ((obW R F j).d (xof cF) R g.X).l ++ [.ofNat 64 f.id, .ofNat 64 f.rank, 0]) && (R.sh f.id).elim
    (fun s => ((s.R ≤ 2 ^ s.k0 ∧ s.R + s.ns ≤ 118) ∧ s.k0 ≤ 8 ∧ 208 ≤ 2 ^ (8 - s.k0) * s.R ∧ 2 ^ s.kk * (2 ^ s.mm * s.H) = 2 ^ (8 - s.k0) * (c + s.zb) ∧ f.w.size / 8 ≤ 208 * c) && honP E find (uD R.key) (16 * j) (pfF R F j))
    fun w => (w.ls.length ≤ 14 ∧ w.s.R ≤ 2 ^ w.l0.R ∧ 212 ≤ 2 ^ (8 - w.l0.R) * w.s.R ∧ w.l0.k = 2 ^ (8 - w.l0.R) * c ∧ f.w.size / 8 ≤ 212 * c) && honW E find (uD R.key) (16 * j) (pwF R F w j)
variable (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (one many : ℕ) (blk : Bool) (a : LedgerRules.ChainCircuits.W4) (ws : List (List LedgerRules.ChainCircuits.W4))
def instW : Bool := instOk (xof cF) cF (fun u => inE E find (ofCu u)) R g.VA g.X tv g.cap (fun i v => if g.wd i then LedgerRules.BackendDecider.CarryBlocks.rdW (g.xb i) (g.ct i) v else v) g.a n (obW R F) ix fun j => (walkX E find (uD R.key) (F j).st).1.l
def clW : Bool := (0 < n ∧ (find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) ∧ g.wd (F 0).id = false ∧ idH r one many blk ws = (F 0).id ∧ r.rk + 1 + blk.toNat = (F 0).rank ∧ r.ka = g.X.ka ∧ RootCheck.head (F 0).e o r one many blk a ws = (obW R F 0).m R) &&
  instW R g n F E find ix && (LedgerRules.BackendDecider.par (honJ R g F E find) (.range n)).all id
/-- The test: object 0, narrow, answers the statement (a, ws) -/
def closedW : Bool := let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); clW (Rg.of g.key g.k g.S g.kids (memo t shOf)) g n F E find ix r o one many blk a ws
end RecursiveGate
