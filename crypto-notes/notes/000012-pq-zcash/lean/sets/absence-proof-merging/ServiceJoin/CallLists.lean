import ServiceJoin.GlueRowForms
import ServiceJoin.JoinSteps
import ListChild.ServiceJoinDumpCheck
import ServiceChild.EncoderDomain
/-! The calls of hv, up and dv as lists. -/
namespace CompiledCircuits.ListInstance
open TowerField LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe CompiledCircuits.FrameRows List CompiledCircuits.FilledTables LedgerRules.ChainCircuits.Jn
set_option autoImplicit false
section
variable (o : LedgerRules.Ops W4) (P : Par) (v : Vars W4 U Bool)
def rg (r : RgA W4 U) : Jn.Rg W4 := ⟨r.lo, r.x, r.t, r.ka, r.L⟩
def pgL (f g : Nat → W4) : List (Safe.Call W4) := fullL o f 3 0 ++ (fullL o g 3 0 ++ (evL o (CachedHistory.full o f 3 0) (pth v 10 5) ++ evL o (CachedHistory.full o g 3 0) (pth v 10 5)))
def hvL (n : Nat) : List (Safe.Call W4) := LedgerRules.ChainCircuits.ancC o (v.n 1) (v.w 2) (v.w 1) (v.w 3) :: cr (v.w 4) (hsA (val o) P v) (CachedHistory.pad o (CachedHistory.full o (hvF (val o) v) 3 0) 5) :: (liftC o (lfL P o v (v.w 4) n) ++ (pageL o (hvF (val o) v) ++
  (range 4).flatMap fun j => let e := 10 + 12 * j; (Ft.im (v.n (e+3)) (v.n e) (v.w e) (sg (v.n (e+3)) (v.n 1) (v.w (10 + 12 * (j+4))))).cs o))
def upL : List (Safe.Call W4) := cr (v.w 1) (v.w 2) (v.w 3) :: cr (v.w 4) (v.w 5) (v.w 6) :: cr (if v.b 1 then v.w 2 else v.w 4) (v.w 2) (pgA (val o) v (upO (val o) v)) :: (pgL o v (fun i => v.w (20 + 16 * i)) (upO (val o) v) ++
  (range 8).flatMap fun i => let e := 20 + 16 * i; let s := fun a b k => CachedHistory.Un.c o ⟨a, b, k, v.b (e+3)⟩; let y := pr (v.w (e+4)) (v.w (e+5))
    y :: s (v.n e) (v.n (e+1)) (v.w (e+1)) :: s (v.n (e+2)) (v.n (e+3)) (v.w (e+2)) :: s (v.n e) (v.n (e+3)) (if v.b (e+3) then CachedHistory.hc o y else v.w (e+1)) :: evL o (v.w (e+3)) (pth v (e+8) 8))
def wkL (e : Nat) (r : RgA W4 U) (n : Nat) : List (Safe.Call W4) := (range n).map fun j => (rg (wkA (val o) v e r j)).c o P true
def dvL (n : Nat) : List (Safe.Call W4) := let A := val o
  cr (v.w 4) (v.w 5) (v.w 6) :: cr (if v.b 1 then zero o else v.w 4) (if v.b 1 then zero o else v.w 5) (pgA A v (dvO A v n)) :: (pgL o v (fun i => v.w (at_ n i)) (dvO A v n) ++
  (range 8).flatMap fun i => let e := at_ n i; let r := ldA v e; let y := inA A v n i; let w := mdA A v n i
    pr y.1.2.L (w.h1 A) :: (sg w.x w.t w.L).c o :: ((rg r).f.cs o ++ ((rg (enA A v n i)).f.cs o ++ (evL o (if v.b (e+2) then r.vow A else r.h2 A) (pth v (e+5) 8) ++ wkL o P v (e+16) y.2 n))))
end
end CompiledCircuits.ListInstance
