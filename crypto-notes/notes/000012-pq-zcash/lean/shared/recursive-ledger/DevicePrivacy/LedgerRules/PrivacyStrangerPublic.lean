import DevicePrivacy.LedgerRules.PlainRunWords
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! What else is public when strangers work: anchors to lift to, approvals of offers, the order. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
theorem rigid_at {C} : ∀ {l : List Ev} {k : Nat} {e}, rigid C l = true → l.reverse[k]? = some e → ∀ u ∈ argsE e, ∃ j < k, ∃ f, l.reverse[j]? = some f ∧ pubMined C e u f = true
  | a :: l, k, e, h, g, u, m => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have up : ∀ {j : Nat} {f}, l.reverse[j]? = some f → (a :: l).reverse[j]? = some f := fun x => by
      rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 x).1]; exact x
    rw [List.reverse_cons, List.getElem?_append] at g; split at g
    · exact let ⟨j, x, f, y, z⟩ := rigid_at h2 g u m; ⟨j, x, f, up y, z⟩
    · cases List.mem_singleton.1 (List.mem_of_getElem? g)
      obtain ⟨f, x, z⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 u m)
      obtain ⟨j, x⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 x)
      exact ⟨j, by have := (List.getElem?_eq_some_iff.1 x).1; omega, f, up x, z⟩
/-- approvals of odd coins correspond -/
def OkR (lt : Term → Term → Bool) (P : Par) (Q : Term → Term → Prop) (a b : List Term) : Prop :=
  ∀ (h : Hd Term) z, h.coin % 2 ≠ 0 → h.m (symOps lt) P ∈ a → Q (h.m (symOps lt) P) z → z ∈ b
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
abbrev arOf (p : KP P two R accts roles) (n : Node (designQ P two R Term (symOps p.lt))) := arch (symOps p.lt) P (hGap P two R) n.chain
structure PubOrd (p q : KP P two R accts roles) (Q : Term → Term → Prop) : Prop where
  ord : OrdPair p.lt q.lt Q
  minj : ∀ a b : Hd Term, a.m (symOps p.lt) P = b.m (symOps p.lt) P → a.coin = b.coin
  lift : ∀ an n n', Before p (p.ms.length - 1) an → p.w.nodes[an]? = some n → q.w.nodes[an]? = some n' →
    (arOf p n).views.length = (arOf q n').views.length ∧ ∀ (j : Nat) a a', (arOf p n).ancs[j]? = some a → (arOf q n').ancs[j]? = some a' →
      Q (a.word (symOps p.lt) P) (a'.word (symOps q.lt) P)
  oks : ∀ (k : Nat) v l y v' l' y', p.x[k]? = some (.offer v l) → q.x[k]? = some (.offer v' l') → p.w.pack? v = some y → q.w.pack? v' = some y' →
    OkR p.lt P Q y.oks y'.oks
end DevicePrivacy.LedgerRules.Criterion
