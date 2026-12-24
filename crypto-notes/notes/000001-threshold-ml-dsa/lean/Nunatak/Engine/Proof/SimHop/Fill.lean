import Nunatak.Engine.Proof.SimHop.PlantSwap
import Nunatak.Engine.Proof.Hosts.Steps
import Nunatak.Engine.Proof.Tools.All
/-! # Hop A2: the draws that complete a state of the engine with redrawn records

The engine with redrawn records (`hostKernel` with `redraw`) holds less than the compact simulator: it draws a hidden seed at
its first read, and a batch's hidden values when the batch joins signing. The kernel `fill` draws what the compact simulator
holds besides: for each planted name in the order of names, its seed if no step has read it, and the waiting values of its
batch if it has not joined, by `plantKernel` at that seed. Hop A2 is `Tools.DeferLive` with this kernel. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {F : Field₂} {M : EtaMac}

/-- The compact simulator plants the batch of a request: it is well formed, and the corrupt party is one of its signers. -/
def Plants (c : Corruption) (rq : Request) : Prop := c.active = true ∧ (signerOf c rq.plan.roles).isSome ∧ rq.plan.Ok

/-- The seeds of the pieces that the corrupt party holds, under the roles of a request. -/
def knownOf (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (rq : Request) : Piece → Sid → Seed F M :=
  fun L s' => Fpr (keys (rq.plan.roles (lacking L))) s'

/-- The hidden seeds that a state of the compact simulator holds, with any seed where it holds none. -/
def PState.hiddenAt (c : Corruption) (ps : PState F M) (s' : Sid) : Seed F M :=
  (ps.seeds (c.party, s')).getD (Classical.arbitrary _)

section Fill
variable (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (keys : Party → PairKey)

/-- The compact simulator's state that the engine with redrawn records shows, before any draw: its state of signing, seeds
and keys, no planted name, and the engine's index. -/
def fillBase (z : RState F M) (rs : RandState F M) : PState F M :=
  ⟨rs.proto, rs.seeds, rs.readSeeds, rs.hiddenKeys, fun _ => none, fun _ => none, z.index⟩

/-- The draws for one entry of the list of names: at the first entry of a planted name, its seed (the one drawn so far, or
a uniform one) and, if its batch has not joined signing, its waiting values by `plantKernel`. -/
def fillName (z : RState F M) (rs : RandState F M) (ps : PState F M) (x : Request × Sid) : PMF (PState F M) :=
  if Plants c x.1 ∧ ps.planted x.2 = none then
    (match rs.seeds (c.party, x.2) with | some v => PMF.pure v | none => unif (Seed F M)).bind fun θ =>
      if x.2 ∈ z.settled then
        PMF.pure { ps with
          seeds := update ps.seeds (c.party, x.2) (some θ)
          planted := update ps.planted x.2 (some x.1) }
      else
        (plantKernel c A piece x.1 x.2 (knownOf Fpr keys x.1) (ps.hiddenAt c) ps.planted
          (ps.heldX (hiddenPiece c x.1.plan.roles)) θ).map fun ω =>
          { ps with
            seeds := update ps.seeds (c.party, x.2) (some θ)
            planted := update ps.planted x.2 (some x.1)
            waiting := update ps.waiting x.2 (some ω) }
  else PMF.pure ps

/-- **The draws that complete a state** of the engine with redrawn records to one of the compact simulator: the names in order. -/
def fill (z : RState F M) (rs : RandState F M) : PMF (PState F M) :=
  z.names.foldlM (fillName A piece Fpr c keys z rs) (fillBase z rs)
end Fill

end Nunatak.Engine.SimHop
