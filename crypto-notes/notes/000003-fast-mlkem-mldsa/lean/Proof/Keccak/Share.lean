import Proof.Top.Words
/-! # The part of a permutation that is interleaved with other work -/
namespace PQ.Keccak
open Isa

/-- The state lies in the 25 input words from a, and len words from b are added to it. After rounds first to last - 1
its first n words lie in the results from c. -/
structure Share where
  (a b len first last c n : Nat)

def Share.Holds (h : Share) (x y : List W) : Prop :=
  section_ y h.c h.n = (Top.rounds h.first h.last (xorIn (section_ x h.a 25) (section_ x h.b h.len))).take h.n

end PQ.Keccak
