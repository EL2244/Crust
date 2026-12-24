import CompactSync.CompactComplete
/-! Bounded tops, the ledger's half: a top whose claim bounds each cell's index. The image's half is hasU. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {I : Inst} {P : Par} {Hs : Hist} {Ln : Lane W4}
/-- cells with their bounds (a count of anchors), and one table -/
abbrev StmB := List ((W4 × W4 × W4) × Nat) × List W4
variable (I) in
/-- The claim that a bounded top must prove -/
def HasB (e : Bool → Leaf.Dg → Prop) (q : StmB) : Prop := ∀ c ∈ q.1, e false (encW c.1.2.2) ∧ ∃ a ∈ q.2.take c.2, e true (encW (I.o.H DomainTagNumber.it [c.1.1, a]))
def SubB (B : List StmB) (q : StmTop W4) : Prop := ∃ b ∈ B, q.table <+: b.2 ∧ ∀ c ∈ q.cells, (c, q.table.length) ∈ b.1
/-- whole stamps, cut proofs (A) and bounded proofs (B) in any mix give the live node's claim -/
theorem bound_has {e A B ch s} (h : NodeTop I P Hs Ln (fun q => Sub A q ∨ SubB B q) ch s) (a : ∀ q ∈ A, HasTop I e q.1) (b : ∀ q ∈ B, HasB I e q) : NodeTop I P Hs Ln (HasTop I e) ch s :=
  h.mono fun _ r => r.elim (fun ⟨x, m, u, v⟩ c w => v ▸ a x m c (u w)) fun ⟨x, m, u, v⟩ c w => (b x m _ (v c w)).imp_right fun z => .inr (by rwa [← prefix_iff_eq_take.1 u] at z)
theorem filter_pre {α} {f : α → Nat} {p : α → Bool} {c c'} (l : c ≤ c') : ∀ {as : List α}, as.Pairwise (f · < f ·) → (as.filter fun t => f t ≤ c && p t) <+: as.filter fun t => f t ≤ c' && p t
  | [], _ => prefix_rfl
  | x :: r, h => by
    have h := pairwise_cons.1 h
    by_cases u : f x ≤ c
    · have := filter_pre (p := p) l h.2; have v := u.trans l; cases e : p x <;> simp_all
    · rw [filter_eq_nil_iff.2]; exact nil_prefix
      intro y m; have : ¬ f y ≤ c := by rcases mem_cons.1 m with rfl | m; exact u; have := h.1 y m; omega
      simp [this]
/-- complete: in one epoch the table of an earlier cut is a prefix of the table of a later one -/
theorem table_pre {o : LedgerRules.Ops W4} {vs as} {s : St W4 (Hs.S W4)} (N : Sound o P Hs) (h : Spec o P Hs vs as s) {y y' : Body W4} {c c' a a'} (m : (c, a) ∈ s.ancs) (m' : (c', a') ∈ s.ancs)
    (e : P.x c = y.x.toNat) (e' : P.x c' = y'.x.toNat) (x : P.x c = P.x c') (l : c ≤ c') : Pack.table P s.ancs [(y, c, a)] <+: Pack.table P s.ancs [(y', c', a')] := by
  rw [table_cut N h m e, table_cut N h m' e', x]
  refine (filter_pre (f := Anc.n) l (pairwise_iff_getElem.2 fun i j u v w => ?_)).map _
  rwa [(h.anc.opn i _ (getElem?_eq_getElem u)).1, (h.anc.opn j _ (getElem?_eq_getElem v)).1]
#print axioms bound_has
#print axioms table_pre
end CompiledCircuits
