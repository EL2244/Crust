import RimeCapped.Proof.Early.Hosts
/-! # What the replies so far say of each hidden vector -/
noncomputable section
namespace RimeCapped.Early
open Classical Finset Function Common Row Box
open scoped ENNReal
variable {ρ : Row} {κ : Choice} (S : Source ρ) (A : Mat)

theorem card_low_places {a b m : ℕ} (h : m ≤ b) (r : Fin a) : #{p ∈ ({p : Fin (a * b) | p.modNat.val < m} : Finset _) | p.divNat = r} = m := by
  have e : {p ∈ ({p : Fin (a * b) | p.modNat.val < m} : Finset _) | p.divNat = r} =
      ({i : Fin b | i.val < m} : Finset _).map ⟨fun i => finProdFinEquiv (r, i), fun _ _ e => by simpa using e⟩ := by
    ext p
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective p
    have e := finProdFinEquiv.symm_apply_apply (x, y)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [mem_filter, mem_univ, true_and, e.1, e.2, mem_map]
    exact ⟨fun h => ⟨y, h.1, h.2 ▸ rfl⟩, fun ⟨_, h1, h2⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective h2); exact ⟨h1, rfl⟩⟩
  rw [e, card_map, Fin.card_filter_val_lt, min_eq_right h]
theorem nonempty_places {m : ℕ} (h : m ≤ 256) : Nonempty (Places m) := ⟨⟨_, card_low_places h⟩⟩
theorem one_le_e1 (f : Fit ρ κ) : 1 ≤ κ.e1 ∧ κ.e1 ≤ 1.2 := by
  obtain ⟨h0, h1⟩ := f.smoothing.2.1
  have : κ.ε ≤ 1 / 20 := h1.trans (by norm_num)
  rw [Choice.e1, one_le_div (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

/-- The law of a kept draw given its index, and its joint law with the outcome of the refinement. -/
def drawn (t : Vec 6 Fq) (h : Centre) (k : ρ.Index) : PMF Pair :=
  given (sure (ρ.coarse S.e S.N A t h)) fun y => index (Common.image A y - t) = k
def refined (t : Vec 6 Fq) (h : Centre) (k : ρ.Index) (I : Places ρ.m) : PMF (Option (Vec 6 ℤ) × Pair) :=
  (drawn S A t h k).bind fun b => (·, b) <$> finer S.e A t h b I
/-- Lemma 2, read step by step. -/
structure Reads (e e' : ℝ) : Prop where
  stop : ∀ t h, tries (ρ.coarse S.e S.N A t h) 4096 none ≤ .ofReal (1 / 2 ^ 300)
  coarse : ∀ t h, Within e ((fun y => index (Common.image A y - t)) <$> sure (ρ.coarse S.e S.N A t h)) (unif ρ.Index)
  fine : ∀ t h k I, Within e' ((refined S A t h k I).map Prod.fst) (idealFiner k I)
  coset : ∀ t h k I r, some r ∈ ((refined S A t h k I).map Prod.fst).support →
    (after (refined S A t h k I) (some r)).map (fun y => (y.1, y.2 + r)) = onCoset S.e A h I (point k + modq r + t)
section
variable {S A} (hR : Readings) (f : Fit ρ κ) (g : Good ρ κ A) (m : (S.e, S.N) ∈ [(0, ρ.NA), (ρ.η, ρ.NA')]) (t : Vec 6 Fq) (h : Centre)
include hR f g m
theorem reads_stop : tries (ρ.coarse S.e S.N A t h) 4096 none ≤ .ofReal (1 / 2 ^ 300) := by
  obtain ⟨I⟩ := nonempty_places f.sizes.2.2.1
  have key (r : ℝ) (hr : 0.06 ≤ r) : ENNReal.ofReal 0.05 ≤ .ofReal (r / κ.e1) := ENNReal.ofReal_le_ofReal (by
    rw [le_div_iff₀ (zero_lt_one.trans_le (one_le_e1 f).1)]; linarith [(one_le_e1 f).2])
  have := (key _ (f.coarse _ m).2).trans (hR ρ κ f A g _ m t h I).1.1
  rw [show ρ.coarse (S.e, S.N).1 (S.e, S.N).2 A t h = ρ.coarse S.e S.N A t h from rfl] at this
  exact tries_stop this
theorem reads_coarse : Within κ.e1 ((fun y => index (Common.image A y - t)) <$> sure (ρ.coarse S.e S.N A t h)) (unif ρ.Index) := by
  obtain ⟨I⟩ := nonempty_places f.sizes.2.2.1
  rw [← full_index _ _ (finer S.e A t h · I)]
  exact (hR ρ κ f A g _ m t h I).1.2.2.2
theorem reads_pos (k : ρ.Index) : (sure (ρ.coarse S.e S.N A t h)).map (fun y => (index (Common.image A y - t) : ρ.Index)) k ≠ 0 :=
  (reads_coarse hR f g m t h).2.support_subset (PMF.mem_support_uniformOfFintype k)
theorem reads : Reads S A κ.e1 (1 + 2 ^ 22 * (κ.e1 - 1)) := by
  have out (t h k I) : (refined S A t h k I).map Prod.fst = (drawn S A t h k).bind (finer S.e A t h · I) :=
    ext_mean fun φ => by simp only [refined, mean_map, mean_bind, mean_map']
  refine ⟨reads_stop hR f g m, reads_coarse hR f g m, fun t h k I => ?_, fun t h k I r hr => ?_⟩
  · rw [out, drawn, given_bind _ _ _ (reads_pos hR f g m t h k)]
    exact ((hR ρ κ f A g _ m t h I).2.1 k).2
  · rw [refined, drawn, after_given _ _ _ (reads_pos hR f g m t h k) hr, pmf_map, PMF.map_comp]
    refine (hR ρ κ f A g _ m t h I).2.2.1 k r fun z => ?_
    rw [out, drawn, given_bind _ _ _ (reads_pos hR f g m t h k)] at hr
    exact hr (nonpos_iff_eq_zero.1 ((((hR ρ κ f A g _ m t h I).2.1 k).1 r).1.trans (by rw [z, mul_zero])))
end

/-- P is the law of the vector of the attempt j, as far as a later step reads it. -/
def Known (s : Box.State S) (j : ℕ) (e : Entry ρ) (P : PMF Pair) : Prop := ∀ c t, e.arm = some (c, t) →
  (e.refined = none → P = drawn S A t (S.centre s.src e.slot j c) e.k) ∧ ∀ I r, e.refined = some (some (I, r)) → e.slot ∈ s.books.slots →
    P.map (fun y => (y.1, y.2 + r)) = onCoset S.e A (S.centre s.src e.slot j c) I (point e.k + modq r + t)
/-- At most n draws are left, U holds the attempts that may still be refined, and P gives the laws of the hidden vectors. -/
structure Fine (n : ℕ) (U : Finset ℕ) (s : Box.State S) (P : Option (Fin ρ.Qa) → PMF Pair) : Prop where
  draws : ρ.Qa ≤ s.books.att + n
  att : s.books.att ≤ ρ.Qa
  left : ∀ j < ρ.Qa, j ∉ U → j < s.books.att ∧ ∀ e, s.entries j = some e → e.refined ≠ none
  entry : ∀ j e, s.entries j = some e → j < s.books.att ∧ e.slot < s.books.next ∧ Known S A s j e (P (cell ρ j))
  slots : ∀ ℓ ∈ s.books.slots, ℓ < s.books.next
variable {S A} {n : ℕ} {U : Finset ℕ} {s s' : Box.State S} {P P' : Option (Fin ρ.Qa) → PMF Pair}
theorem Fine.start : Fine S A ρ.Qa (range ρ.Qa) ⟨.empty, fun _ => none, S.start⟩ P :=
  ⟨le_add_self, zero_le, fun _ h h' => absurd (mem_range.2 h) h', fun _ _ h => (nomatch h), fun _ h => absurd h (notMem_empty _)⟩
/-- A step that changes slots and the source alone. -/
theorem Fine.quiet (h : Fine S A n U s P) (he : s'.entries = s.entries) (ha : s'.books.att = s.books.att) (hn : s.books.next ≤ s'.books.next)
    (hs : ∀ ℓ ∈ s'.books.slots, ℓ < s'.books.next ∧ (ℓ < s.books.next → ℓ ∈ s.books.slots))
    (hc : ∀ ℓ < s.books.next, ∀ j c, S.centre s'.src ℓ j c = S.centre s.src ℓ j c)
    (hP : ∀ j e, s.entries j = some e → P' (cell ρ j) = P (cell ρ j) ∨ e.refined ≠ none ∧ e.slot ∉ s'.books.slots) : Fine S A n U s' P' := by
  refine ⟨ha ▸ h.draws, ha ▸ h.att, he ▸ ha ▸ h.left, fun j e hj => ?_, fun ℓ hℓ => (hs ℓ hℓ).1⟩
  rw [he] at hj
  obtain ⟨h1, h2, h3⟩ := h.entry j e hj
  refine ⟨ha ▸ h1, h2.trans_le hn, fun c t hct => ?_⟩
  rw [hc _ h2]
  rcases hP j e hj with h4 | h4
  · exact h4 ▸ ⟨(h3 c t hct).1, fun I r hr hm => (h3 c t hct).2 I r hr ((hs _ hm).2 h2)⟩
  · exact ⟨fun h5 => absurd h5 h4.1, fun _ _ _ h5 => absurd h5 h4.2⟩
theorem Fine.draw (h : Fine S A (n + 1) U s P) {ℓ : ℕ} (hd : s.books.MayDraw ℓ) (arm : Option (Challenge × Vec 6 Fq)) (o : Option ρ.Index)
    (hP : ∀ i, i ≠ cell ρ s.books.att → P' i = P i)
    (hp : ∀ k c t, o = some k → arm = some (c, t) → P' (cell ρ s.books.att) = drawn S A t (S.centre s.src ℓ s.books.att c) k) :
    Fine S A n U (next S (.draw ℓ arm) s (some o)) P' := by
  have hd1 := hd.1
  have h1 := h.draws
  refine ⟨show _ ≤ s.books.att + 1 + n by omega, hd.1, fun j hj hU => ?_, fun j e hj => ?_, h.slots⟩
  · obtain ⟨h2, h3⟩ := h.left j hj hU
    exact ⟨h2.trans (Nat.lt_succ_self _), fun e he => h3 e ((update_of_ne h2.ne _ _).symm.trans he)⟩
  · by_cases e1 : j = s.books.att
    · subst e1
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 ((update_self _ _ s.entries).symm.trans hj)
      exact ⟨Nat.lt_succ_self _, h.slots ℓ hd.2, fun c t hct => ⟨fun _ => hp k c t hk hct, fun _ _ h => nomatch h⟩⟩
    · obtain ⟨h2, h3, h4⟩ := h.entry j e ((update_of_ne e1 _ _).symm.trans hj)
      exact ⟨h2.trans (Nat.lt_succ_self _), h3, hP _ (cell_ne hd.1 e1) ▸ h4⟩
theorem Fine.refine (h : Fine S A n U s P) {j : ℕ} {u : Entry ρ} (hu : s.entries j = some u) (I : Places ρ.m) (a : Option (Vec 6 ℤ))
    (hP : ∀ i, i ≠ cell ρ j → P' i = P i) (hp : ∀ r c t, a = some r → u.arm = some (c, t) →
      (P' (cell ρ j)).map (fun y => (y.1, y.2 + r)) = onCoset S.e A (S.centre s.src u.slot j c) I (point u.k + modq r + t)) :
    Fine S A n (U.erase j) { s with entries := update s.entries j (some { u with refined := some (a.map (I, ·)) }) } P' := by
  obtain ⟨h1, h2, -⟩ := h.entry j u hu
  refine ⟨h.draws, h.att, fun j' hj hU => ?_, fun j' e hj => ?_, h.slots⟩
  · by_cases e1 : j' = j
    · subst e1
      exact ⟨h1, fun e he => by obtain rfl := Option.some.inj ((update_self _ _ s.entries).symm.trans he); simp⟩
    · obtain ⟨h3, h4⟩ := h.left j' hj fun m => hU (mem_erase.2 ⟨e1, m⟩)
      exact ⟨h3, fun e he => h4 e ((update_of_ne e1 _ _).symm.trans he)⟩
  · by_cases e1 : j' = j
    · subst e1
      obtain rfl := Option.some.inj ((update_self _ _ s.entries).symm.trans hj)
      refine ⟨h1, h2, fun c t hct => ⟨fun h => (nomatch h), fun I' r hr _ => ?_⟩⟩
      obtain ⟨r', ha, e⟩ := Option.map_eq_some_iff.1 (Option.some.inj hr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hp _ c t ha hct
    · obtain ⟨h3, h4, h5⟩ := h.entry j' e ((update_of_ne e1 _ _).symm.trans hj)
      exact ⟨h3, h4, hP _ (cell_ne (h1.trans_le h.att) e1) ▸ h5⟩
end RimeCapped.Early
