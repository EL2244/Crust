import LedgerRules.PrivacyStrangerPublic
import LedgerRules.SlotNaturality
import LedgerRules.PlainRunWordsLemmas
/-! What else is public when strangers work: anchors to lift to, approvals of offers, the order. -/
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role}
abbrev arOf (p : KP P Hs accts roles) (n : Node (designH P Hs Term (symOps p.lt))) := arch (symOps p.lt) P (nrm P Hs) n.chain
structure PubOrd (p q : KP P Hs accts roles) (Q : Term → Term → Prop) : Prop where
  ord : OrdPair p.lt q.lt Q
  minj : ∀ a b : Hd Term, a.m (symOps p.lt) P = b.m (symOps p.lt) P → a.coin = b.coin
  lift : ∀ an n n', Before p (p.ms.length - 1) an → p.w.nodes[an]? = some n → q.w.nodes[an]? = some n' →
    (arOf p n).views.length = (arOf q n').views.length ∧ ∀ (j : Nat) a a', (arOf p n).ancs[j]? = some a → (arOf q n').ancs[j]? = some a' →
      Q (a.word (symOps p.lt) P) (a'.word (symOps q.lt) P)
  oks : ∀ (k : Nat) v l y v' l' y', p.x[k]? = some (.offer v l) → q.x[k]? = some (.offer v' l') → p.w.pack? v = some y → q.w.pack? v' = some y' →
    OkR p.lt P Q y.oks y'.oks
end LedgerRules.Criterion.PlanWorlds
