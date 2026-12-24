import RecursiveGate.RootCheckExec
import RecursiveGate.WideChildText
/-! The root check for wide shapes, executable: the wide verifier that the executable root check runs. -/
namespace RecursiveGate.RootCheck
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider LedgerRules.BackendDecider
def textW (kk : Nat → Nat → Dg) (s : RecursiveVerifier.NodeText.Sp) (L : Lq) (l : List Lq) : Pr := (verWL s L l (nat kk) (stp (sgW s L l)) (FrameRows.v4 2) xs).run {}
def prepW (key : Dg) (rank : Nat) (s : RecursiveVerifier.NodeText.Sp) (L : Lq) (l : List Lq) : Pr := textW (kf2 (keys key s.dm rank)) s L l
variable (h : Orc) (k b : ByteArray)
/-- the true value of the claim on the block rows; the last 14 of g are the coins of the gate bits -/
def v1W (a : F) (g w s : Fs) : F := let q := g.reverse; valK k (eqF (q.extract 6 14 ++ q.extract 0 6)) s (eqF w) #[0, 0, 0, a, a * a, 1]
def hintsW (q : Nat) (x : List K) : List K := if q ≠ 8 ∧ q ≠ 10 then hints h k b q x else
  let a := f3 x (x.length / 3); let y := if q = 8 then frob 129 a[0]! else v1W k a[0]! (a.extract 1 15) (a.extract 15 23) (a.extract 23); [y.a.toBitVec, y.b.toBitVec, y.c.toBitVec]
def wide (y : Pr) (n : Nat) : Vr := ⟨y, n, (hintsW · k), fun r => let f := y.1.1; v1W k (fE r f.al) (fs r f.gp) (fs r f.rl) (fs r f.s)⟩
end RecursiveGate.RootCheck
