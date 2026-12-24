import LedgerRules.AggTraces
import LedgerRules.DesignLaws
import LedgerRules.EndedSlotLaws
import LedgerRules.StreamingNode
namespace LedgerRules.ChainCircuits.Fast
def loseN [Stream] (P : Par) (Hs : Hist) : Bool := lose { fastN P Hs true with ask := fun _ _ _ _ _ _ _ => noAsk } parts
end LedgerRules.ChainCircuits.Fast
