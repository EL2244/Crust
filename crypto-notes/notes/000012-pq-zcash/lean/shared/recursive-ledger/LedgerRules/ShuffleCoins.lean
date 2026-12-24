import LedgerRules.ClauseByteBound
/-! Hidden uniform coins of the requests (the shuffle box): the coupling of the two worlds' coins may depend on all requests, later reveals included. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.Exp
open LedgerRules.Criterion Classical Finset
variable {W G A R : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] [Fintype R] {a : Nat} {X : Exp W A}
  {v v' : R → A → Ev × Nat} {π : List A → R → R} {L : Leak} {c : Term → W} {U : Finset Term} {n M N : Nat} {tg : Nat → Nat → G}
theorem Ok.other (ok : X.Ok) (w') : (X.other w').Ok := ⟨ok.wire, ok.loc, ok.rd, ok.ord, ok.sm⟩
theorem un {O} [Fintype O] {p q r : O → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {_ : DecidablePred r} (h : ∀ o, p o → q o ∨ r o) : #{o | p o} ≤ #{o | q o} + #{o | r o} :=
  le_trans (card_le_card fun o m => by simpa using h o (by simpa using m)) (card_union_le _ _)
variable (ok : X.Ok) (cnt : CountBox X.D X.mde X.P L X.accts X.roles) (f : ∀ r, (X.other (v r)).Fit c U n M N) (f' : ∀ r, (X.other (v' r)).Fit c U n M N)
  (hp : ∀ q, Function.Injective (π q)) (E : List A × Doc W → Doc Nat → Prop) (hE : ∀ o a b, LeakEq a b → E o a → E o b)
include ok cnt f f' hp hE
theorem law_avg : ∑ r, #{o : Om W G a U | Win X.lw X.Rd X.s X.D X.accts X.roles X.mde X.P L (v r) n E (fun t => Matched X.mde X.P L (v' (π t.rq r)) t) (labI U c o)} ≤
    ∑ r, #{o : Om W G a U | Win X.lw X.Rd X.s X.D X.accts X.roles X.mde X.P L (v' r) n E (fun _ _ => True) (labI U c o)} := by
  let Q : Finset (List A) := univ.image fun y : R × Om W G a U => if h : ∃ t p, (X.other (v y.1)).run (labI U c y.2) n t p then h.choose.rq else []
  let Y (q r) := #{o : Om W G a U | Win X.lw X.Rd X.s X.D X.accts X.roles X.mde X.P L (v' r) n (fun o b => E o b ∧ o.1 = q) (fun _ _ => True) (labI U c o)}
  calc _ ≤ ∑ r, ∑ q ∈ Q, Y q (π q r) := sum_le_sum fun r _ => by
        refine le_trans (card_le_card fun o m => ?_) (card_biUnion_le.trans (sum_le_sum fun q _ =>
          law (s := X.s) (w := v r) (w' := v' (π q r)) (n := n) ok.rd ok.loc ok.ord ok.wire cnt (cyl_I (G := G) (a := a) U c) (coded_I U c)
            (fun _ e l t p k u g x m => e.elim (fun e => (f r l k n le_rfl t p ⟨by subst e; exact u, g⟩).1 x (.base (.inl m)))
              fun e => (f' _ l k n le_rfl t p ⟨by subst e; exact u, g⟩).1 x (.base (.inl m))) _ fun o a b l h => ⟨hE o a b l h.1, h.2⟩))
        obtain ⟨t, p, u, g, i, k, e⟩ := (mem_filter.1 m).2
        have h : ∃ t p, (X.other (v r)).run (labI U c o) n t p := ⟨t, p, u⟩
        refine mem_biUnion.2 ⟨t.rq, mem_image.2 ⟨(r, o), mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, t, p, u, g, i, k, e, rfl⟩⟩
        rw [dite_eq_left h]; obtain ⟨_, z⟩ := h.choose_spec; rw [(run_uniq ok.wire z u).1]
    _ = ∑ r, ∑ q ∈ Q, Y q r := by
        rw [sum_comm, sum_comm (s := univ)]; exact sum_congr rfl fun q _ => (Finite.injective_iff_bijective.1 (hp q)).sum_comp (Y q)
    _ ≤ _ := sum_le_sum fun r _ => by
        refine le_trans (card_biUnion fun q _ q' _ ne => disjoint_left.2 fun o x y => ne ?_).ge (card_le_card fun o m => ?_)
        · obtain ⟨_, _, u, _, _, _, _, e⟩ := (mem_filter.1 x).2; obtain ⟨_, _, u', _, _, _, _, e'⟩ := (mem_filter.1 y).2
          rw [← e, ← e', (run_uniq ok.wire u u').1]
        · obtain ⟨_, _, m⟩ := mem_biUnion.1 m; obtain ⟨t, p, u, g, i, _, e, _⟩ := (mem_filter.1 m).2
          exact mem_filter.2 ⟨mem_univ _, t, p, u, g, i, trivial, e⟩
/-- sound, averaged over hidden coins r; the left coin r is matched with the right coin π (requests) r -/
theorem sound_avg : (∑ r, #{o : Om W G a U | ∃ t p, (X.other (v r)).run (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)}) * Fintype.card W ≤
    (∑ r, (#{o : Om W G a U | ∃ t p, (X.other (v' r)).grun (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)} +
      #{o : Om W G a U | ¬ ∃ t p, (X.other (v r)).grun (labI U c o) n t p ∧ Matched X.mde X.P L (v' (π t.rq r)) t p} +
      #{o : Om W G a U | (X.other (v r)).Clash a tg n (labI U c o)} + #{o : Om W G a U | (X.other (v' r)).Clash a tg n (labI U c o)})) * Fintype.card W +
      2 * (Fintype.card R * (M * N * Fintype.card (Om W G a U))) := by
  have h1 : ∀ r ∈ (univ : Finset R), #{o : Om W G a U | ∃ t p, (X.other (v r)).run (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)} * Fintype.card W ≤
      (#{o : Om W G a U | Win X.lw X.Rd X.s X.D X.accts X.roles X.mde X.P L (v r) n E (fun t => Matched X.mde X.P L (v' (π t.rq r)) t) (labI U c o)} +
      (#{o : Om W G a U | ¬ ∃ t p, (X.other (v r)).grun (labI U c o) n t p ∧ Matched X.mde X.P L (v' (π t.rq r)) t p} +
      #{o : Om W G a U | (X.other (v r)).Clash a tg n (labI U c o)})) * Fintype.card W + M * N * Fintype.card (Om W G a U) := fun r _ => by
    refine (real_le (a := a) (tg := tg) (ok.other _) (f r) (fun o x => E o (L X.roles x)) fun _ t => Matched X.mde X.P L (v' (π t.rq r)) t).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add (card_le_card fun o m => ?_) (un fun o h => or_iff_not_imp_left.2 fun z => ?_))) _)
    · simp only [mem_filter, mem_univ, true_and] at m ⊢; obtain ⟨t, p, r, z⟩ := m; exact ⟨t, p, r.1, r.2, z⟩
    obtain ⟨t, p, r, m⟩ := not_not.1 z
    refine not_not.1 fun y => h ⟨⟨t, p, r, fun nc => not_not.1 fun s => y ⟨t, p, r, nc, s⟩⟩, fun t' q r' => ?_⟩
    obtain ⟨rfl, x, _⟩ := run_uniq ok.wire r.1 r'.1; obtain ⟨z, z1, z2, z3, z4⟩ := m
    exact ⟨z, z1, z2, x ▸ z3, by rw [r'.1.1, r'.1.2.2.seen, ← r.1.1, ← r.1.2.2.seen]; exact z4⟩
  have h2 : ∀ r ∈ (univ : Finset R), #{o : Om W G a U | Win X.lw X.Rd X.s X.D X.accts X.roles X.mde X.P L (v' r) n E (fun _ _ => True) (labI U c o)} * Fintype.card W ≤
      (#{o : Om W G a U | ∃ t p, (X.other (v' r)).grun (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)} +
      #{o : Om W G a U | (X.other (v' r)).Clash a tg n (labI U c o)}) * Fintype.card W + M * N * Fintype.card (Om W G a U) := fun r _ => by
    refine le_trans ?_ (Nat.add_le_add_left (coll_le (a := a) (G := G) (ok.other _) (f' r)) _)
    rw [← Nat.add_mul, Nat.add_assoc]
    have k4 : #{o : Om W G a U | (X.other (v' r)).Clash a tg n (labI U c o) ∨ (X.other (v' r)).Coll n (labI U c o)} ≤
      #{o : Om W G a U | (X.other (v' r)).Clash a tg n (labI U c o)} + #{o : Om W G a U | (X.other (v' r)).Coll n (labI U c o)} := un fun _ => id
    refine Nat.mul_le_mul_right _ (le_trans (un fun o ⟨t, p, u, g, _, _, e⟩ => or_iff_not_imp_right.2 fun z => ?_)
      (Nat.add_le_add (real_ge (a := a) (tg := tg) (ok.other _) (f' r) fun o x => E o (L X.roles x)) k4))
    exact ⟨t, p, ⟨u, g⟩, not_not.1 fun s => z (.inl ⟨t, p, ⟨u, g⟩, fun y => z (.inr y), s⟩), e⟩
  have h3 := Nat.mul_le_mul_right (Fintype.card W) (law_avg (G := G) (a := a) ok cnt f f' hp E hE)
  replace h1 := sum_le_sum h1; replace h2 := sum_le_sum h2
  simp only [sum_add_distrib, ← sum_mul, Nat.add_mul, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_assoc] at h1 h2 h3 ⊢; omega
#print axioms sound_avg
end LedgerRules.Law.Exp
