import Ogive.Proof.Three.NamesPure
/-! # Claims: equal at two places only if true, and the digest of a true Claim -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting}
variable (G : (z : Ora .three Γ) → z.Ans) (A : Mat) (P : Pool Γ) (pid : Hash) (r : Γ.Party → Pair) (x₀ : Option Pair) (kit : ℕ) (places : List (ℕ × Attempt × Pick))

/-- The pool at the place p. -/
abbrev sit (P : Pool Γ) (p : Fin 3) : Pool Γ := { P with p := p }
/-- What the place p hashes in a Claim, if it holds the true values of its groups. -/
def claimOf (p : Fin 3) (told : Counts Γ) (cl : Word) (n : ℕ) : Told Γ :=
  Hop.eval G (toldOf (sit P p) pid ⟨places, kit, ownOf p (trueO G A P pid r x₀ kit places)⟩ told cl n)
theorem fin3 : ∀ p : Fin 3, p ≠ p + 1 ∧ p + 2 ≠ p + 1 := by decide
theorem claimOf_eq (p : Fin 3) (told : Counts Γ) (cl : Word) (n : ℕ) : claimOf G A P pid r x₀ kit places p told cl n =
    let o := update (trueO G A P pid r x₀ kit places) (p + 1) told
    let pc (g : Fin 3) : Word := below n fun m => trueB G P pid kit places g m (spot o m)
    (o, update pc (p + 1) (pc p + pc (p + 2) + cl)) := by
  have e : update (ownOf p (trueO G A P pid r x₀ kit places)) (p + 1) told = update (trueO G A P pid r x₀ kit places) (p + 1) told := by
    funext g; by_cases h : g = p + 1
    · subst h; simp
    · simp [update_of_ne h, ownOf, h]
  simp only [claimOf, toldOf, eval_bind, eval_pure, pieces, eval_own, e, if_neg (fin3 p).1, if_neg (fin3 p).2]
  refine Prod.ext rfl (funext fun g => ?_)
  by_cases h : g = p + 1
  · subst h; simp only [update_self]; rfl
  · simp only [update_of_ne h, if_neg h]; rfl
theorem truePc_sum (n : ℕ) : ∑ g, truePc G A P pid r x₀ kit places n g = below n (trueBit G A P pid r x₀ kit places) := by
  funext m; simp only [Finset.sum_apply, truePc, below, trueBit]; split_ifs <;> simp
theorem word_two (a : Word) : a + a = 0 := funext fun e => two_zero (a e)
/-- A true Claim. -/
theorem claimOf_true (p : Fin 3) {cl : Word} {n : ℕ} (h : Truthful (trueBit G A P pid r x₀ kit places) cl n) :
    claimOf G A P pid r x₀ kit places p (trueO G A P pid r x₀ kit places (p + 1)) cl n = (trueO G A P pid r x₀ kit places, truePc G A P pid r x₀ kit places n) := by
  rw [claimOf_eq]; simp only [update_eq_self]
  refine Prod.ext rfl ?_
  show update (truePc G A P pid r x₀ kit places n) (p + 1) (truePc G A P pid r x₀ kit places n p + truePc G A P pid r x₀ kit places n (p + 2) + cl) = _
  rw [h, ← truePc_sum, ← three_sum _ p, ← add_assoc, word_two, zero_add, update_eq_self]
/-- **Lemma 3 (b).** Equal Claims at two places are true. -/
theorem claimOf_inj {p q : Fin 3} (ne : p ≠ q) {told told' : Counts Γ} {cl : Word} {n : ℕ}
    (h : claimOf G A P pid r x₀ kit places p told cl n = claimOf G A P pid r x₀ kit places q told' cl n) :
    told = trueO G A P pid r x₀ kit places (p + 1) ∧ Truthful (trueBit G A P pid r x₀ kit places) cl n := by
  have ne' : p + 1 ≠ q + 1 := fun e => ne (add_right_cancel e)
  simp only [claimOf_eq, Prod.mk.injEq] at h
  have e₁ : told = trueO G A P pid r x₀ kit places (p + 1) := by simpa [update_of_ne ne'] using congrFun h.1 (p + 1)
  have e₂ : told' = trueO G A P pid r x₀ kit places (q + 1) := by simpa [update_of_ne ne'.symm] using (congrFun h.1 (q + 1)).symm
  refine ⟨e₁, ?_⟩
  have := congrFun h.2 (p + 1)
  simp only [e₁, e₂, update_eq_self, update_self, update_of_ne ne'] at this
  change truePc G A P pid r x₀ kit places n p + truePc G A P pid r x₀ kit places n (p + 2) + cl = truePc G A P pid r x₀ kit places n (p + 1) at this
  rw [Truthful, ← truePc_sum, ← three_sum _ p, ← this, ← add_assoc, word_two, zero_add]
theorem trueB_known {w : Fin 3} (S : Seated .three P.S) (hw : P.S w = Γ.u) {g : Fin 3} (hg : ¬ Hidden P.S g) {m : Fin 64} (hm : m.val < places.length) :
    trueB G P pid kit places g m = P.more.named.piece (kit + m) g := by
  have : g ≠ last P.S := by rw [last_of_seat S hw]; exact mt (hidden_of_seat S hw g).2 hg
  simp only [trueB, eval_staged, List.getElem?_eq_getElem hm, Option.elim, piece, if_neg this, loose, if_neg hg, eval_pure]
/-- In case I the vault forms the input of a true Claim from known values. -/
theorem claimAt_true {w : Fin 3} (S : Seated .three P.S) (hw : P.S w = Γ.u) (p : Fin 3) (d : Hash) (first : Option ℕ) {cl : Word} {n : ℕ} (hn : n ≤ places.length)
    (h : Truthful (trueBit G A P pid r x₀ kit places) cl n) : claimAt (sit P p) ⟨d, ⟨places, kit, trueO G A P pid r x₀ kit places⟩, first⟩ cl n =
      .claim d (trueO G A P pid r x₀ kit places) n cl (truePc G A P pid r x₀ kit places n) := by
  have known (g : Fin 3) (hg : g ≠ w + 1) : (if Hidden P.S g then 0 else below n fun m => P.more.named.piece (kit + m) g
      (∑ g, trueO G A P pid r x₀ kit places g m + Γ.ρ.lo) : Word) = truePc G A P pid r x₀ kit places n g := by
    have hg' := mt (hidden_of_seat S hw g).1 hg
    rw [if_neg hg']; funext m; simp only [truePc, below]; split_ifs with c
    · rw [trueB_known G P pid kit places S hw hg' (lt_of_lt_of_le c hn)]; rfl
    · rfl
  simp only [claimAt]; congr 1; funext g
  rw [last_of_seat S hw]
  by_cases hg : g = w + 1
  · subst hg
    rw [update_self, ← three_sum _ w, known w (fin3 w).1, known _ (fin3 w).2, if_pos ((hidden_of_seat S hw _).2 rfl), h, ← truePc_sum, ← three_sum _ w, add_zero,
      add_right_comm, word_two, zero_add]
  · rw [update_of_ne hg, known g hg]
theorem claimAt_val {w : Fin 3} (S : Seated .three P.S) (hw : P.S w = Γ.u) (p : Fin 3) (d : Hash) (first : Option ℕ) {cl : Word} {n : ℕ} (hn : n ≤ places.length)
    (h : Truthful (trueBit G A P pid r x₀ kit places) cl n) : (G (pt (claimAt (sit P p) ⟨d, ⟨places, kit, trueO G A P pid r x₀ kit places⟩, first⟩ cl n)) : Hash) =
      G (pt (.claim d (trueO G A P pid r x₀ kit places) n cl (truePc G A P pid r x₀ kit places n))) := by
  have := claimAt_true G A P pid r x₀ kit places S hw p d first hn h
  simp only [claimAt] at this
  injection this with _ _ _ _ e
  exact congrArg (fun c => (G (pt (.claim d (trueO G A P pid r x₀ kit places) n cl c)) : Hash)) e
theorem triple_known {S : Seats Γ} {g : Fin 3} (h : Seated .three S) (hg : ¬ Hidden S g) (x : Pair) : triple (update r Γ.u x) S g = triple (update r Γ.u 0) S g := by
  have inj : Injective S := StrictMono.injective h
  obtain ⟨w, hw, ne⟩ : ∃ w, S w = Γ.u ∧ w ≠ g + 2 := by
    rw [hidden_iff, not_and_or, not_not, not_not] at hg
    rcases hg with e | e
    · exact ⟨g, e, by clear e; revert g; decide⟩
    · exact ⟨g + 1, e, by clear e; revert g; decide⟩
  have : S (g + 2) ≠ Γ.u := fun e => ne (inj (hw.trans e.symm))
  simp only [triple, update_of_ne this]; congr 1
  refine sum_congr rfl fun v hv => ?_
  have : v ≠ Γ.u := fun e => (mem_compl.1 hv) (mem_image.2 ⟨w, mem_univ _, hw.trans e.symm⟩)
  simp only [update_of_ne this]
/-- The values o that the vault keeps where it reads requests. -/
def namedOf (S : Seats Γ) (p : Fin 3) (o : Fin 3 → Counts Γ) : Fin 3 → Counts Γ := fun g => if Hidden S g ∧ g ≠ p then 0 else o g
theorem counts_named (S : Seated .three P.S) (p : Fin 3) (more : Counts Γ) (hm : more = if Hidden P.S p then
      fun m : Fin 64 => places[m.val]?.elim 0 fun x => ((Hop.eval G (count A (allOf r x₀) P.S x.2.1 x.2.2.c p) : ℤ) : Γ.ρ.Circle) else 0) :
    update (Hop.eval G (counts A (sit P p) pid r kit places)) p (Hop.eval G (counts A (sit P p) pid r kit places) p + more) =
      namedOf P.S p (trueO G A P pid r x₀ kit places) := by
  have known (g : Fin 3) (hg : ¬ Hidden P.S g) : Hop.eval G (counts A (sit P p) pid r kit places) g = trueO G A P pid r x₀ kit places g := by
    funext m
    simp only [counts, eval_each, if_neg hg, trueO, realO, eval_staged, eval_bind, eval_pure, mask, count, allOf, triple_known r S hg (x₀.getD 0)]
  funext g
  by_cases hg : g = p
  · subst hg; simp only [update_self, namedOf, ne_eq, not_true, and_false, if_false, hm]
    split_ifs with h
    · funext m
      simp only [counts, eval_each, if_pos h, if_true, trueO, realO, eval_staged, eval_bind, eval_pure, mask, Pi.add_apply]
      cases places[m.val]? <;> simp
    · rw [add_zero, known g h]
  · rw [update_of_ne hg]; simp only [namedOf]
    by_cases h : Hidden P.S g
    · simp only [counts, eval_each, if_pos h, if_neg hg, eval_pure, if_pos (And.intro h hg)]
    · rw [known g h, if_neg fun c => h c.1]
end Ogive.Three.Proof.Naming
