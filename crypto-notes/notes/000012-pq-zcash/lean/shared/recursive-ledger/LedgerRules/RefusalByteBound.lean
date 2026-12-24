import LedgerRules.RefusalExperiment
/-! Clauses to bytes: one bound, for every design, refused moves shown. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.RefusalLaw.Exp
open LedgerRules.Criterion Classical Finset
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat} (X : Exp W A)
/-- the same adversary against the other reading of its requests -/
abbrev other (w' : A → Ev × Nat) : Exp W A := { X with w := w' }
variable (a) in
/-- a good run without a collision on a word not yet read, in which two words or points still clash -/
def Clash (tg : Nat → Nat → G) (n : Nat) (l : Term → W) : Prop := ∃ t p, X.grun l n t p ∧ ¬ X.Coll n l ∧ ¬ X.Sep a tg l t
/-- the run is cut short, leaves the class, or has no match in the other world -/
def Off (L : Leak) (w' : A → Ev × Nat) (n : Nat) (l : Term → W) : Prop := ¬ ∃ t p, X.grun l n t p ∧ Matched X.mde X.P L w' t p
variable {X} {w' : A → Ev × Nat} {L : Leak} {c : Term → W} {U : Finset Term} {n M N : Nat} {tg : Nat → Nat → G}
/-- SOUNDNESS. Words are bytes of a random function, ordered as bytes; moves, calls and reveals are adaptive. -/
theorem sound (ok : X.Ok) (hq : ∀ r, X.Lq r → X.Q (acts w' r).1) {Gr : X.Pl → X.Pl → Prop} (lk : Link X.w w' X.Lq X.mde X.P L Gr)
    (cnt : CountBox X.D X.mde X.P L X.accts X.roles) (f : X.Fit c U n M N) (f' : (X.other w').Fit c U n M N)
    (E : List A × Doc W → Doc Nat → Prop) (hE : ∀ o a b, LeakEq a b → E o a → E o b) :
    #{o : Om W G a U | ∃ t p, X.run (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)} * Fintype.card W ≤
    (#{o : Om W G a U | ∃ t p, (X.other w').grun (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)} +
      #{o : Om W G a U | X.Off L w' n (labI U c o)} + #{o : Om W G a U | X.Clash a tg n (labI U c o)} + #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o)}) * Fintype.card W +
      2 * (M * N * Fintype.card (Om W G a U)) := by
  have ok' : (X.other w').Ok := ⟨ok.wire, ok.loc, ok.rd, ok.ord, ok.sm, ok.la, hq⟩
  have h1 := real_le (a := a) (tg := tg) ok f (fun o x => E o (L X.roles x)) fun _ => Matched X.mde X.P L w'
  have h2 := law (s := X.s) (w := X.w) (w' := w') (n := n) ok.rd ok.loc ok.ord ok.la hq lk ok.wire cnt (cyl_I (G := G) (a := a) U c) (coded_I U c)
    (fun v e l t p k r g x m => e.elim (fun e => (f l k n le_rfl t p ⟨by subst e; exact r, g⟩).1 x (.base (.inl m))) fun e => (f' l k n le_rfl t p ⟨by subst e; exact r, g⟩).1 x (.base (.inl m))) E hE
  have h3 := real_ge (a := a) (tg := tg) ok' f' fun o x => E o (L X.roles x)
  have h4 := coll_le (a := a) (G := G) ok' f'
  have un : ∀ {p q r : Om W G a U → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {_ : DecidablePred r}, (∀ o, p o → q o ∨ r o) → #{o | p o} ≤ #{o | q o} + #{o | r o} := fun h =>
    le_trans (card_le_card fun o m => by simpa using h o (by simpa using m)) (card_union_le _ _)
  have k1 : #{o : Om W G a U | ¬ (X.Valid a tg n (labI U c o) ∧ ∀ t p, X.grun (labI U c o) n t p → Matched X.mde X.P L w' t p)} ≤
      #{o : Om W G a U | X.Off L w' n (labI U c o)} + #{o : Om W G a U | X.Clash a tg n (labI U c o)} := un fun o h => or_iff_not_imp_left.2 fun z => by
    obtain ⟨t, p, r, m⟩ := not_not.1 z
    refine not_not.1 fun y => h ⟨⟨t, p, r, fun nc => not_not.1 fun s => y ⟨t, p, r, nc, s⟩⟩, fun t' q r' => ?_⟩
    obtain ⟨rfl, x, _⟩ := run_uniq ok.wire r.1 r'.1; obtain ⟨z, z1, z2, z3, z4⟩ := m
    exact ⟨z, z1, z2, x ▸ z3, by rw [r'.1.1, r'.1.2.2.seen, ← r.1.1, ← r.1.2.2.seen]; exact z4⟩
  have k2 : #{o : Om W G a U | Win X.lw X.Rd X.s X.Lq X.D X.accts X.roles X.mde X.P L w' n E (fun _ _ => True) (labI U c o)} ≤
      #{o : Om W G a U | ∃ t p, (X.other w').grun (labI U c o) n t p ∧ (X.other w').Sep a tg (labI U c o) t ∧ E (t.obs (labI U c o)) (L X.roles p.x)} +
      #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o) ∨ (X.other w').Coll n (labI U c o)} := un fun o ⟨t, p, r, g, _, _, e⟩ =>
    or_iff_not_imp_right.2 fun z => ⟨t, p, ⟨r, g⟩, not_not.1 fun s => z (.inl ⟨t, p, ⟨r, g⟩, fun y => z (.inr y), s⟩), e⟩
  have k4 : #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o) ∨ (X.other w').Coll n (labI U c o)} ≤
      #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o)} + #{o : Om W G a U | (X.other w').Coll n (labI U c o)} := un fun _ => id
  replace k2 := k2.trans (Nat.add_le_add h3 k4)
  have k3 : #{o : Om W G a U | ∃ t p, X.grun (labI U c o) n t p ∧ Inj (labI U c o) t.vis ∧ Matched X.mde X.P L w' t p ∧ E (t.obs (labI U c o)) (L X.roles p.x)} ≤ _ :=
    le_trans (card_le_card fun o m => by
      simp only [mem_filter, mem_univ, true_and] at m ⊢; obtain ⟨t, p, r, z⟩ := m; exact ⟨t, p, r.1, r.2, z⟩) (le_trans h2 k2)
  have := Nat.mul_le_mul_right (Fintype.card W) (Nat.add_le_add k3 k1)
  simp only [Nat.add_mul] at this h1 ⊢; omega
#print axioms sound
end LedgerRules.Law.RefusalLaw.Exp
