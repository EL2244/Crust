import Gyre.Async.Statement.Game.Run
open Gyre.Async.Game
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Common.Fq L] (p : Game.Setup L)

def gvFact : Fact ℕ (V L) → Fact ℕ (V L) | .given q s _ => .given q s [] | .decoded s _ => .decoded s [] | y => y
def blFact : Fact ℕ (V L) → Fact ℕ (V L) | .joined s j _ => .joined s j [] | .pts s i H _ => .pts s i H [] | y => y
def hideProc (x : Proc ℕ (V L)) : Proc ℕ (V L) := { x with mem := x.mem.map fun y => gvFact (blFact (p.veilFact x y)) }
theorem hide_procs (σ : State ℕ (V L)) : (p.hide σ).procs = σ.procs.map (hideProc p) := by
  simp only [Setup.hide, Setup.blank₂, blank, List.map_map]
  congr 1
  funext x
  simp only [Function.comp, hideProc, List.map_map]
  congr 1
theorem hideProc_made (x : Proc ℕ (V L)) (s l y) :
    gvFact (blFact (p.veilFact x (.made s l y))) = .made s l (p.veilPay s (positionOf x s) (p.pair s l l) y) := rfl
theorem veilPay_name (s j) (h : Prop) (y : Pay ℕ (V L)) : (p.veilPay s j h y).name = y.name := by
  cases y <;> simp only [Setup.veilPay] <;> (try split_ifs) <;> rfl
end Gyre.Async.Digests
