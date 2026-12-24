import LedgerRules.IsoToDocuments
import LedgerRules.StaticEquivalenceLemmas
import LedgerRules.LeakTerms
/-! Item sets of the allowed leakage, and relations on documents and words. -/
namespace LedgerRules.Exact
open LedgerRules.AllowedLeakage LedgerRules.Priv LedgerRules.Priv.TallyMatch
abbrev T := Term

/-- the items: all of L0 on, wide off; ord, chg, rdClear and the items that only lower reads are free -/
structure Std (on : On) : Prop where
  t : ∀ i ∈ coreItems, on i = true
  f : on .wide = false

/-- same shape and numbers, words related, proper sets up to order -/
inductive DQ (R : α → β → Prop) : Doc α → Doc β → Prop
  | w {x y} : R x y → DQ R (.w x) (.w y)
  | n (k) : DQ R (.n k) (.n k)
  | nil : DQ R .nil .nil
  | cons {a a' b b'} : DQ R a a' → DQ R b b' → DQ R (.cons a b) (.cons a' b')
  | bag {l k m} : DQ R (.list l) (.list k) → k.Perm m → DQ R (.bag l) (.bag m)
/-- a relation on words as a pair of frames -/
abbrev Ix (M : T → T → Prop) := { x : T × T // M x.1 x.2 }
abbrev lf (M : T → T → Prop) : Ix M → T := fun x => x.1.1
abbrev rt (M : T → T → Prop) : Ix M → T := fun x => x.1.2
def RelM (M : T → T → Prop) : T → T → Prop := Rel (lf M) (rt M)
def BltM (M : T → T → Prop) : T → T → Prop := Blt (lf M) (rt M)
def SEM (M : T → T → Prop) : Prop := SE (lf M) (rt M)
def Half (M : T → T → Prop) : Prop := (∀ t u, M t u → BltM M t u ∨ Opq (lf M) t) ∧ ∀ t u u', Opq (lf M) t → M t u → M t u' → u = u'
end LedgerRules.Exact
