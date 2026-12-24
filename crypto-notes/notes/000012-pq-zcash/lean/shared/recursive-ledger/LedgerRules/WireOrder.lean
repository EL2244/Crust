import LedgerRules.WireForms
import LedgerRules.CoreGame
/-! The games' core in the order of the wire: documents lead with the txid, so canon's order is Blk.sorted's
    where txids differ and packs are not empty. The leading word is derived, not on the wire. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
def dPackS (p : Pack W) : Doc W := .bag (p.map fun y => .cons (.w (y.1.m o P)) (dEnt y))
def coreS (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) : Core W :=
  { coreAt o P Hs low ar with
    docPack := dPackS o P, docBlk := fun b => .bag (List.map (dPackS o P) b)
    agg := fun ch op ks _ => (agg o P (ar ch) op ks).map fun x => (Doc.sortOn o.lt (fun y => .cons (.w (y.1.m o P)) (dEnt y)) x.1, x.2)
    mkBlk := fun _ ks => Doc.sortOn o.lt (dPackS o P) ks }
def designS (P : Par) (two : Bool) (K : Nat) : Design := fun _ _ o => coreS o P (hGap P two K) (fun _ => 0) (arch o P _)
end LedgerRules.ChainCircuits
