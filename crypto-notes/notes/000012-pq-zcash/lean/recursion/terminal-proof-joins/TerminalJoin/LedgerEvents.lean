import LedgerRules.ByteEndStatements
/-! What the conclusions exclude: a chain that creates value, spends a note twice or spends one with no signature is not Safe, and the other case of OrBreak names a listed input that hashes to z, or two listed inputs that collide. -/
set_option autoImplicit false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {a J : Nat} {h : Hon W} {Ver : W × W → Prop} {ch : List (Blk W × List (Mt W))} {x : HN W × Quo W} (m : x ∈ h.notes)
include m
theorem unsafe_short (l : x.1.2.cm o ∈ leafs o ch) (u : ∀ g ∈ pairsOf ch, x.1.hit o P Hs J g = false) (v : counter ch < x.1.2.v.toNat) : ¬ h.Safe o P Hs a Ver J ch := fun s => by
  have := s.1.short [x.1] (cons_subset.2 ⟨mem_map_of_mem m, nil_subset _⟩) (by simp) (forall_mem_singleton.2 ⟨l, u⟩)
  simp only [map_cons, map_nil, sum_cons, sum_nil, Nat.add_zero] at this; omega
theorem unsafe_twice (t : 2 ≤ ((pairsOf ch).filter (x.1.hit o P Hs J)).length) : ¬ h.Safe o P Hs a Ver J ch := fun s => by
  have := s.1.respend _ (mem_map_of_mem m); omega
theorem unsafe_unsigned (l : x.1.2.cm o ∈ leafs o ch) {b g} (mb : b ∈ bodies (ch.map (·.1))) (mg : g ∈ b.pairs) (t : x.1.hit o P Hs J g = true)
    (v : ∀ k ∈ x.2.ks, ∀ lo hi, ¬ Ver (k.1, msgOf (val o) P (b.m o P) lo hi)) : ¬ h.Safe o P Hs a Ver J ch := fun s => by
  obtain ⟨_, _ | ⟨i, _⟩, -, n, -, e⟩ := s.2 x m l b mb g mg t; exact n rfl
  obtain ⟨k, u, y, -⟩ := e i (.head _); exact v k (mem_of_getElem? u) _ _ y
omit m
theorem break_inputs {U β : Type} {G : β → W} {enc H z B} {us : List U} {f} (k : OrBreak G enc H z B us f False) :
    ∃ c ∈ B ++ us.flatMap f, G (enc c) = z ∨ ∃ d ∈ B ++ us.flatMap f, enc c ≠ enc d ∧ G (enc c) = G (enc d) := by
  obtain ⟨J, s, -, b, e, n⟩ := k.resolve_left id
  have i : B ++ J.flatMap f ⊆ B ++ us.flatMap f := fun _ m => (mem_append.1 m).elim (mem_append_left _) fun m => let ⟨u, p, q⟩ := mem_flatMap.1 m; mem_append_right _ (mem_flatMap.2 ⟨u, s p, q⟩)
  have := find_mem e; cases b
  exacts [⟨_, i this.1, .inr ⟨_, i this.2, n⟩⟩, ⟨_, i this, .inl n⟩]
#print axioms unsafe_short
#print axioms unsafe_unsigned
#print axioms break_inputs
end LedgerRules.Safe
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List
/-- the end statement may drop decoded assignments, but with none left a chain that spends an honest note leaves only the breaks -/
theorem end_needs_witnesses {c : Cfg} {I : Inst} {F : c.Fit I} {h ch two} {U β : Type} {un : U → Un W4} {sg B G2} {enc : Call W4 → β} (z : EndW F h ch two un sg B [] G2 enc) (t : Tg B) (fr : Fresh ch) {hon : Hon W4} :
    let M := Fam.const c.Au (slot F h) (c.ok_P h); let J := c.P.x ch.length + 2; hon.Ok c.d M → ∀ x ∈ hon.notes, x.1.2.cm I.o ∈ leafs I.o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit I.o c.P c.Hs J g = true →
    Brk ch two (slot F h) un (rowsQ I.o c.d 1) c.nt c.chid G2 enc (B ++ hon.calls c.d M J) [] False := by
  intro M J ok x m l b mb g mg e
  obtain ⟨Ws, s, -, z⟩ := z; cases eq_nil_of_subset_nil s
  exact (z B hon (Subset.refl _) t (fun _ => fr) ok).imp_left (.imp_left (unsafe_unsigned m l mb mg e fun _ _ _ _ ⟨_, u, _⟩ => nomatch u))
#print axioms end_needs_witnesses
end CompiledCircuits.Cfg
