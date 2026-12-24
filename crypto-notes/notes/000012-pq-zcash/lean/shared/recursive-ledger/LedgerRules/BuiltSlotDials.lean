import LedgerRules.QuadHistorySlot
/-! The built history slot (hQuad, hash not split) at dials d and m. -/
namespace LedgerRules.BuiltQuadSlot
class Dm where (d m : Nat)
abbrev hx [Dm] (P : ChainCircuits.Par) (two : Bool) (K : Nat) : ChainCircuits.Hist := ChainCircuits.hQuad P two false Dm.d Dm.m K
end LedgerRules.BuiltQuadSlot
