import LedgerRules.CountFromMatching
/-! Count and Unique for one set of accounts and one coalition; leaks that agree on a class. -/
namespace LedgerRules.Criterion
def CountAt (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, Fr mde P L p p d → Fr mde P L p q (f d)) ∧
    ∀ d e, Fr mde P L p p d → Fr mde P L p p e → f d = f e → d = e
theorem count_iff {D mde P L} : Count D mde P L ↔ ∀ accts roles, CountAt D mde P L accts roles := .rfl
def UniqueAt (D : Design) (mde : Mode) (P : List Ev → Bool) (accts : List Acct) (roles : List Role) : Prop := ∀ p r : Play D accts roles,
  p.good mde P = true → r.good mde P = true → r.act = p.act → OEq p.lt r.lt (p.seen 0) (r.seen 0) → r.seen 0 = p.seen 0
variable {D mde P L accts roles}
theorem UniqueAt.count (u : UniqueAt D mde P accts roles) (h : PrivX D mde P L accts roles) : CountAt D mde P L accts roles := fun p q g g' l e => by
  obtain ⟨r, x1, x2, x3, x4⟩ := h p q g g' l e
  refine ⟨fun _ => r.seen 0, fun _ _ => ⟨r, x1, x2, congrArg _ x3, x4, rfl⟩, ?_⟩
  rintro _ _ ⟨a, a1, a2, _, a3, rfl⟩ ⟨b, b1, b2, _, b3, rfl⟩ _
  rw [u p a g a2 a1 a3, u p b g b2 b1 b3]
theorem StaticAt.congr {L'} (s : StaticAt D mde P L accts roles) (e : ∀ x, P x = true → L' roles x = L roles x) : StaticAt D mde P L' accts roles :=
  fun p q g g' l => s p q g g' (e _ (Bool.and_eq_true_iff.1 g).2 ▸ e _ (Bool.and_eq_true_iff.1 g').2 ▸ l)
end LedgerRules.Criterion
