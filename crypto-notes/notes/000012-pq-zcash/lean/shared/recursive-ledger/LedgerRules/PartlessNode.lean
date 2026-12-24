import LedgerRules.StreamingNode
/-! The node without parts (recursive view), with neither private reads nor service. -/
namespace LedgerRules.ChainCircuits
def nodeB [Stream] (P : Par) (Hs : Hist) (em : Bool) : Design := fun _ _ o => coreN o P em Hs (fun _ => 0) (arch o P Hs)
end LedgerRules.ChainCircuits
