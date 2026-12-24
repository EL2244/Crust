import LedgerRules.StaticMemo
/-! What the host core reads of a block: bodies only. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
/-- a pair of the block shows the note's word at the body's index -/
def hitK (k : PK W) (b : Blk W) (m : Note W) : Bool := let mk := k.mkk o P m
  b.flatten.any fun y => !y.1.pairs.isEmpty && let w := Hs.Nf (val o) mk y.1.x; y.1.pairs.any (·.1 == w)
/-- what a reader f finds, kept if the key is the host's and the seal a leaf of that body -/
def scanK (key : Nat → Option (PK W)) (f : Body W → List (Nat × Note W)) (b : Blk W) : List (Nat × Note W) :=
  b.flatten.flatMap fun y => (f y.1).filter fun x => (key x.1).any (x.2.pk == ·.pk o P) && y.1.leaves.contains (x.2.cm o)
end LedgerRules.ChainCircuits
