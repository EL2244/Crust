import LedgerRules.WireOrder
import LedgerRules.PackProfiles
/-! The node as the games' core: wire order, the byte node's sorting check (Blk.sorted) in apply, the same order at the pool's door,
    and the parts that a pool pack shows under the tower (cap = none). The byte node has em = true. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool)
/-- a block passes: Blk.sorted and, under em, no empty stamp -/
def Blk.pass (b : Blk W) : Bool := Blk.sorted o P b && (!em || b.all (!·.isEmpty))
/-- a stamp passes the pool's door: sorting by txid leaves it as it is (equal txids pass here, not in a block) and, under em, it is not empty -/
def Pack.door (k : Pack W) : Bool := Doc.sortOn o.lt (fun y => .cons (.w (y.1.m o P)) (dEnt y)) k == k && (!em || !k.isEmpty)
/-- a statement without proof -/
def noFact : Fact W := .v ⟨zero o, false, false, false, zero o, zero o, zero o, .replicate (P.C + 1) (false, zero o, zero o), 0, 0, zero o, 0⟩
/-- coreS with the node's checks: a block that does not pass is refused; a stamp that does not pass cannot be offered or made -/
def coreV (Hs : Hist) (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) : Core W := let c := coreS o P Hs low ar
  { c with apply := fun s b => if Blk.pass o P em b then c.apply s b else none
           claims := fun k => (if Pack.door o P em k then (c.claims k).1 else [noFact o P], (c.claims k).2) }
/-- the node on a history slot -/
def node (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) : Design := fun _ _ o => prof o (coreV o P em Hs (fun _ => 0) (arch o P Hs)) cap
def designV (P : Par) (two : Bool) (K : Nat) (em : Bool) : Design := fun _ _ o => coreV o P em (hGap P two K) (fun _ => 0) (arch o P _)
end LedgerRules.ChainCircuits
