import LedgerRules.Wallet
/-! The key leaf: the hash signer's key and the token key tk = H_tk(ask) of the either-order option.
    ask s: the two words KMAC256(se; 0, chain id, kind, alg, label) of the account whose key seed is s; they never leave the device but in rows. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.tk := 201
def leafK {W : Type} (o : Ops W) (KG : W → W) (ask : W → W × W) (alg : Nat) (s : W) : W × W := (KG (key o s 5 alg), o.H DomainTagNumber.tk [(ask s).1, (ask s).2])
end LedgerRules.ChainCircuits
