import Common.Hops.Statement.ExpandA
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Whole.Crs
import MoulinUnaided.Whole.Pairwise.Prf
open Common.ExpandA MoulinUnaided.Whole.CrsLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Piece Point Val)
open MoulinUnaided.Whole.CrsLayer (Cell2)
open MoulinUnaided.Engine.Shared
variable {G : Setup}
abbrev Room (G : Setup) := (Out ⊕ Mat ⊕ Moulin.Proof.Weights) ⊕ Val (eng G) ⊕ Block ⊕ ExpandA.Stream
instance : Finite (Room G) := by
  have : Finite (Val (eng G)) := Finite.of_fintype _
  have : Finite Mat := Finite.of_fintype _
  have : Finite Block := Finite.of_fintype _
  infer_instance
def inOra : (z : Moulin.Proof.Box.Ora) → z.Ans ↪ Room G
  | .h _ => Function.Embedding.inl.trans .inl
  | .a _ => (Function.Embedding.inl.trans .inr).trans .inl
  | .tie .. => (Function.Embedding.inr.trans .inr).trans .inl
def inOut : Out ↪ Room G := inOra (.h [])
def inVal : Val (eng G) ↪ Room G := Function.Embedding.inl.trans .inr
def inBlock : Block ↪ Room G := (Function.Embedding.inl.trans .inr).trans .inr
def inStream : ExpandA.Stream ↪ Room G := (Function.Embedding.inr.trans .inr).trans .inr
def inFull : Full ↪ Room G := (Function.Embedding.subtype _).trans inStream
def inCell : (z : Point (eng G) ⊕ Option Piece) → Cell2 (eng G) z ↪ Room G | .inl _ => inVal | .inr _ => inBlock
end MoulinUnaided.Whole.Parts.Solvers
