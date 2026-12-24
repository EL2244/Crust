import Moulin.Model.Window.Defs
import MoulinUnaided.Whole.Pairwise.Kem
open Common.ExpandA Shared.Gauss
noncomputable section
namespace Moulin.Proof.Called.Wit
open Classical Common
open Shared.Games
open Moulin.Engine (Task)
open MoulinUnaided.Whole.Pairwise (Drawn Given)
open MoulinUnaided.Whole.Pairwise.KemCode (Kem Code Asked)
open Common.Hop (eval asked)

abbrev Bits := MoulinUnaided.Whole.Pairwise.Block
def bytes : Bits ≃ Key := Fintype.equivOfCardEq (by simp [ZMod.card])
def fit (n : ℕ) (l : Bytes) : Shared.Gauss.B n := fun i => l.getD i 0
def rho (y : Bytes) : Key := fit 32 (y.drop 1536)
def half (o : Out) : Bits := bytes.symm fun i => o (i.castLE (by decide))
def xof (r : Key) : Code ExpandA.Stream := .ask (.inr (r, 0, 0)) .ret
def prf (m : Key) : Code Out := .ask (.inl (.inl (fit 33 (List.ofFn m)))) .ret
def shut (m : Key) (x : ExpandA.Stream) : Bytes := List.ofFn m ++ List.replicate 1536 (x 0)
def toy : Kem where
  gen w := do
    let r := bytes fun i => w (i.castLE (by decide)); let x ← xof r; let o ← prf r
    let y := x 0 :: List.replicate 1535 (o 0) ++ List.ofFn r
    pure (y, y)
  enc y m := if y = [] then pure ([], 0) else do
    let x ← xof (rho y); let o ← prf (bytes m); pure (shut (bytes m) x, half o)
  dec y c := if c = [] then pure 0 else do
    let x ← xof (rho y); let o ← prf (fit 32 c)
    let j : Out ← .ask (.inl (.inr (fit 1600 (List.ofFn (rho y) ++ c)))) .ret
    pure (if c = shut (fit 32 c) x then half o else half j)
  key y := y.length = 1568
  ct c := c.length = 1568

end Moulin.Proof.Called.Wit
