import Common.Hops.Statement.ExpandA
import Rust.MoulinCore.Models.Types
import MoulinHelped.Model.Bytes.Wire
import MoulinHelped.Proof.Game.Field.Small
open Common Common.ExpandA Moulin.Engine MoulinHelped
/-! # The oracles of the game, as the code reads them

The game has five random functions: Hash, G and Prf of the protocol, and H and ExpandA of ML-DSA. A table fixes one value
of each. The code calls Hash, G, Prf, SHAKE256 and SHAKE128, so a table also holds the bytes that the game does not draw:
those of G and Prf from place 2^25 on, those of SHAKE256 from place 256 on, and streams of SHAKE128 whose rejection
sampling gives the entries of the game's matrices. -/
noncomputable section
namespace Refine.Helped
open Classical Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora)
open Common.ExpandA (fill ntt)

structure Tables where
  (fn : (f : Fun) → f.Ans) (ora : (z : Ora) → z.Ans) (K : Kem) (hx : Bytes → ℕ → Fin 256)
  (ux : Spot → Full) (x128 : Bytes → ℕ → Fin 256) (more : Fun → ℕ → Fin 256)
namespace Tables
variable (X : Tables)
/-- A call of Hash, G or Prf as the game answers it. G at "tie" starts with a row of the weights that the ideal signer draws. -/
def call : (f : Fun) → f.Ans
  | .g s y => if h : s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = encode [List.ofFn x.1, MoulinHelped.pack [(false, 12)] (MoulinMajority.ofP (nth x.2.1)), le 2 x.2.2] then
      let x := h.2.choose; fun n => if n.val < 1280 then nth (X.ora (.tie x.1 x.2.1) x.2.2) n else X.fn (.g s y) n
    else X.fn (.g s y)
  | f => X.fn f
def hashOf (s : String) (parts : List Bytes) : Dig := X.call (.hash (encode (label s :: parts)))
def gOf (s : String) (parts : List Bytes) : MoulinHelped.Stream := X.call (.g (label s) (encode parts))
def prfOf (key : Bytes) (s : String) (parts : List Bytes) : MoulinHelped.Stream := X.call (.prf key (label s) (encode parts))
/-- SHAKE256: the 256 bytes of H, and then further bytes. -/
def shake256 (y : Bytes) (i : ℕ) : Fin 256 := if h : i < 256 then X.ora (.h y) ⟨i, h⟩ else X.hx y i
/-- The input of SHAKE128 for one entry of A, and its first 1,344 bytes, whose first 256 values under q are the
transform of that entry. -/
def spotBytes (p : Spot) : Bytes := List.ofFn p.1 ++ [.ofNat 256 p.2.2, .ofNat 256 p.2.1]
def spotStream (p : Spot) : ExpandA.Stream := ExpandA.fill (ExpandA.ntt (X.ora (.a p.1) p.2.1 p.2.2)) (X.ux p).1
def shake128 (y : Bytes) (i : ℕ) : Fin 256 :=
  if h : (∃ p, y = spotBytes p) ∧ i < 1344 then X.spotStream h.1.choose ⟨i, h.2⟩ else X.x128 y i
/-- A stream of the game, and then further bytes. -/
def whole (g : MoulinHelped.Stream) (more : ℕ → Fin 256) (i : ℕ) : Fin 256 := if h : i < 2 ^ 25 then g ⟨i, h⟩ else more i
/-- The five functions that the shared crate calls. -/
@[reducible] def core : moulin_core.Ext where
  hash y := X.call (.hash y)
  g s y := whole (X.call (.g s y)) (X.more (.g s y))
  prf k s y := whole (X.call (.prf k s y)) (X.more (.prf k s y))
  shake256 := X.shake256
  shake128 := X.shake128
end Tables
end Refine.Helped
