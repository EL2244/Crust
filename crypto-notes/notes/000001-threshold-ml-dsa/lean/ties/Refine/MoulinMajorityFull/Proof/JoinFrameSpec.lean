import Refine.MoulinMajorityFull.Proof.JoinBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

def Held (z : GameState G) : ℕ ⊕ ℕ → Prop | .inl e => e < z.1.runs.length | .inr e => e < z.2.runs.length
def Apart (s : OnState G) : Prop := ∀ (c : ℕ) (l : Link G), s.1.1.links[c]? = some l → Held s.1.2.2 l.runBelow ∧
  ∀ (c' : ℕ) (l' : Link G), s.1.1.links[c']? = some l' → l'.runBelow = l.runBelow → c' = c
def NamesIn (s : OnState G) : Prop :=
  ∀ (c : ℕ) (l : Link G), s.1.1.links[c]? = some l → 1 ≤ l.n → ∀ j ∈ l.task.partners l.party, l.runs j < s.2.1.names.length
def movedAt : ByteMove G → Option ℕ | .reply c .. | .abort c | .sign c _ => some c | _ => none
structure Framed (o : Option ℕ) (s s' : OnState G) : Prop where
  links : ∀ (c : ℕ) (l : Link G), o ≠ some c → s.1.1.links[c]? = some l → s'.1.1.links[c]? = some l ∧
    (∀ e, l.runBelow = .inl e → s'.1.2.2.1.runs[e]? = s.1.2.2.1.runs[e]?) ∧ ∀ e, l.runBelow = .inr e → s'.1.2.2.2.runs[e]? = s.1.2.2.2.runs[e]?
  length : s.1.1.links.length ≤ s'.1.1.links.length
  kems : s.2.1.kems <+: s'.2.1.kems
  pairs : s.2.1.pairs <+: s'.2.1.pairs
  names : s.2.1.names <+: s'.2.1.names
  seeds : s'.2.2.1 = s.2.2.1
  wire : o.isSome → s'.1.1.pk = s.1.1.pk ∧ s'.1.1.committees = s.1.1.committees ∧ s'.1.1.barred = s.1.1.barred
end Refine.MoulinMajorityFull
