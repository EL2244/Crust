import LedgerRules.NodeCore
/-! The wallet streams blocks and keeps its own files: the node with neither private reads nor service. ea: an ask exists and is empty; else there is none. -/
namespace LedgerRules.ChainCircuits
class Stream where ea : Bool
variable [Stream] {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist)
def noAsk : Option (List (Nat × W) × Unit) := if Stream.ea then some ([], ()) else none
def coreN (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) : Core W := { coreV o P em Hs low ar with ask := fun _ _ _ _ _ _ _ => noAsk }
def nodeN (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) : Design := fun _ _ o => prof o (coreN o P em Hs (fun _ => 0) (arch o P Hs)) cap
end LedgerRules.ChainCircuits
