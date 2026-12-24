import Refine.Aggregate.Statement.Packed.Decoder

/-! # The test on the files of a system -/

namespace Refine.Aggregate.Packed
open Aggregate.Iop.Fidelity.Tie
/-- A level of the commitment scheme. -/
structure Level where (k n depth words gq t : Nat)
deriving DecidableEq
/-- The parameters of an outer proof, with its layout. -/
structure Params where
  (ix mu lu nn nb na mi sl cut : Nat)
  nf : List Nat
  (gm accVars payload nonceBits : Nat)
  levels : List Level
deriving DecidableEq
/-- What a system byte fixes: lc, ln, the stack, the column coordinates of the accumulator's tables and the parameters. -/
structure Pinned where
  (lc ln : Nat)
  stack : Nat × Nat × Nat
  cols : Nat
  kind : Params
deriving DecidableEq
end Refine.Aggregate.Packed

namespace Refine.Aggregate.Packed
/-- The number whose bytes, lowest first, are these. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l
/-- The first n little-endian words. -/
def leWords : Nat → List UInt8 → List Nat
  | 0, _ => []
  | n + 1, l => leNat (l.take 8) :: leWords n (l.drop 8)
/-- The words of the parameters. -/
def paramWords (k : Params) : List Nat :=
  [k.mu, k.lu, k.nn, k.nb, k.na, k.mi, k.sl, k.cut, 5, k.gm, k.levels.length] ++
    k.levels.flatMap (fun l => [l.k, l.depth - l.n, l.gq, l.t]) ++ [k.accVars, k.payload, k.ix]
end Refine.Aggregate.Packed

namespace Refine.Aggregate.Packed.Mod
open Aggregate.Iop.Fidelity
/-- The twelve systems. The proof shows that the numbers are those of the model. -/
def _root_.Refine.Aggregate.Packed.pinned : List (Nat × Pinned) := [
  (16, ⟨8, 8, (20, 19, 4), 19, ⟨0, 20, 6, 0, 136, 1, 14, 8, 360448, [0, 0, 0, 0], 401, 45, 11, 4462,
    [⟨6, 14, 25, 42, 411, 21⟩, ⟨5, 9, 24, 64, 86, 16⟩]⟩⟩),
  (18, ⟨8, 8, (20, 19, 4), 19, ⟨0, 20, 6, 0, 136, 1, 14, 8, 360448, [0, 0, 0, 0], 401, 45, 11, 4453,
    [⟨6, 14, 22, 42, 342, 30⟩, ⟨5, 9, 22, 64, 402, 19⟩]⟩⟩),
  (20, ⟨8, 8, (22, 21, 4), 19, ⟨0, 22, 6, 0, 540, 2, 16, 9, 1441792, [0, 0, 0, 0], 465, 49, 44, 4897,
    [⟨6, 16, 25, 42, 218, 26⟩, ⟨4, 12, 25, 32, 89, 18⟩, ⟨4, 8, 23, 32, 150, 16⟩]⟩⟩),
  (22, ⟨8, 8, (22, 21, 4), 19, ⟨0, 22, 6, 0, 540, 2, 16, 9, 1441792, [0, 0, 0, 0], 465, 49, 44, 4892,
    [⟨6, 16, 24, 42, 87, 30⟩, ⟨4, 12, 22, 32, 86, 24⟩, ⟨4, 8, 22, 32, 151, 17⟩]⟩⟩),
  (24, ⟨10, 10, (20, 19, 4), 19, ⟨0, 20, 6, 0, 157, 1, 14, 8, 262144, [0, 0, 0, 0], 401, 45, 23, 4462,
    [⟨6, 14, 25, 48, 411, 21⟩, ⟨5, 9, 24, 64, 86, 16⟩]⟩⟩),
  (26, ⟨10, 10, (20, 19, 4), 19, ⟨0, 20, 6, 0, 157, 1, 14, 8, 262144, [0, 0, 0, 0], 401, 45, 23, 4453,
    [⟨6, 14, 22, 48, 342, 30⟩, ⟨5, 9, 22, 64, 402, 19⟩]⟩⟩),
  (28, ⟨10, 10, (22, 21, 4), 19, ⟨0, 22, 6, 0, 624, 2, 16, 9, 1048576, [0, 0, 0, 0], 465, 49, 92, 4894,
    [⟨6, 16, 25, 48, 218, 26⟩, ⟨4, 12, 24, 32, 86, 20⟩, ⟨4, 8, 24, 32, 150, 15⟩]⟩⟩),
  (30, ⟨10, 10, (22, 21, 4), 19, ⟨0, 22, 6, 0, 624, 2, 16, 9, 1048576, [0, 0, 0, 0], 465, 49, 92, 4887,
    [⟨6, 16, 24, 48, 87, 30⟩, ⟨4, 12, 22, 32, 86, 24⟩, ⟨4, 8, 21, 32, 402, 19⟩]⟩⟩),
  (48, ⟨14, 12, (21, 19, 4), 21, ⟨0, 20, 6, 0, 187, 1, 14, 9, 98304, [0, 0, 0, 0], 465, 46, 73, 4457,
    [⟨6, 14, 25, 58, 214, 22⟩, ⟨5, 9, 25, 64, 86, 15⟩]⟩⟩),
  (50, ⟨14, 12, (21, 19, 4), 21, ⟨0, 20, 6, 0, 187, 1, 14, 9, 98304, [0, 0, 0, 0], 465, 46, 73, 4457,
    [⟨6, 14, 23, 58, 213, 27⟩, ⟨5, 9, 23, 64, 87, 17⟩]⟩⟩),
  (52, ⟨14, 12, (22, 21, 4), 21, ⟨0, 22, 6, 0, 744, 2, 16, 10, 393216, [0, 0, 0, 0], 18, 49, 292, 4897,
    [⟨6, 16, 25, 58, 218, 26⟩, ⟨4, 12, 25, 32, 89, 18⟩, ⟨4, 8, 24, 32, 150, 15⟩]⟩⟩),
  (54, ⟨14, 12, (22, 21, 4), 21, ⟨0, 22, 6, 0, 744, 2, 16, 10, 393216, [0, 0, 0, 0], 18, 49, 292, 4892,
    [⟨6, 16, 24, 58, 87, 30⟩, ⟨4, 12, 22, 32, 86, 24⟩, ⟨4, 8, 22, 32, 151, 17⟩]⟩⟩)]
/-- The words from the label to the word that names the parameters of type 0. -/
def _root_.Refine.Aggregate.Packed.headWords (cls : Nat) (p : Pinned) : List Nat :=
  [0x7d + 2 ^ 8 * p.lc + 2 ^ 16 * p.ln + 2 ^ 24 + 2 ^ 48 * cls, 4, 7, p.stack.1, p.stack.2.1, p.stack.2.2, 1,
    (paramWords p.kind).length] ++ paramWords p.kind ++ [2]
/-- The bytes start with the head of the system. -/
def _root_.Refine.Aggregate.Packed.prefixTest (cls : Nat) (bytes : List UInt8) : Bool :=
  match pinned.lookup cls with
  | some p => let h := headWords cls p; 8 * h.length ≤ bytes.length && leWords h.length bytes == h
  | none => false
/-- The prefix starts with the head of the system, and the packed bytes decode to the list in the plain bytes. -/
def _root_.Refine.Aggregate.Packed.packedTest (cls : Nat) (head packed exported : List UInt8) : Bool :=
  prefixTest cls head && match Tie.read exported with
    | some L => decide (dec packed = ofPlain L)
    | none => false
end Refine.Aggregate.Packed.Mod
