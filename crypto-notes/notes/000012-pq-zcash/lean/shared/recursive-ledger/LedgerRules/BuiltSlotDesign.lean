import LedgerRules.EndedSlotOrder
/-! The built slot as a design: hQuad with cv = true, whose tag is fin(ka(mk), j) for every hash (on bytes this is H_nf: Split). Only Nf differs from hQuad. -/
namespace LedgerRules.ChainCircuits
def hQuads (P : Par) (two : Bool) (d m R : Nat) : Hist := { hQuad P two true d m R with Nf := fun A mk j => finOf A P true (kaOf A true mk) j }
end LedgerRules.ChainCircuits
