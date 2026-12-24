import LedgerRules.EitherOrderKept
import LedgerRules.SyncServiceNode
/-! The design in the games: the recursive view (no parts), the sync service (coreL) and the profile in one node. -/
namespace LedgerRules.ChainCircuits
variable [SvOrd] {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist) (e : Nat)
def coreBE (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) (full : Bool) : Core W := let c := coreL o P em Hs low ar
  { coreEK o P em Hs e low ar full with
    Ask := c.Ask, docAsk := c.docAsk, want := c.want, ask := fun k d ch => c.ask k d (ch.map (·.1))
    serve := fun ch q co => ((c.serve (ch.map (·.1)) q co).1.map liftK, none) }
def nodeBE (P : Par) (Hs : Hist) (em : Bool) (e : Nat) (full : Bool) : Design := fun _ _ o => coreBE o P em Hs e (fun _ => 0) (arch o P Hs) full
end LedgerRules.ChainCircuits
