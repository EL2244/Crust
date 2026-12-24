import LowerBounds.Timelock.Proof.Kem.Programs
/-! A run seldom calls the sender's coins. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock
open scoped Classical

variable {K Pb Rho Ct Sk O : Type*}

noncomputable def sw (ek : Pb) (a : Rho) (ω : Encaps Pb Rho Ct Sk × (Pb → Rho)) : Encaps Pb Rho Ct Sk × (Pb → Rho) :=
  ((Function.update ω.1.1 ek ((Equiv.swap (ω.2 ek) a).toEmbedding.trans (ω.1.1 ek)),
    Function.update ω.1.2 ek (ω.1.2 ek ∘ Equiv.swap (ω.2 ek) a)), Function.update ω.2 ek a)

theorem encapsulated_sw (ek : Pb) (a : Rho) (ω : Encaps Pb Rho Ct Sk × (Pb → Rho)) : encapsulated (sw ek a ω) = encapsulated ω := by
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> by_cases h : e = ek
  · subst h; simp [encapsulated, sw]
  · simp [encapsulated, sw, Function.update_of_ne h]
  · subst h; simp [encapsulated, sw]
  · simp [encapsulated, sw, Function.update_of_ne h]

theorem sw_sw (ek : Pb) (a : Rho) (ω : Encaps Pb Rho Ct Sk × (Pb → Rho)) : sw ek (ω.2 ek) (sw ek a ω) = ω := by
  refine Prod.ext (Prod.ext (funext fun e => ?_) (funext fun e => ?_)) (funext fun e => ?_) <;> by_cases h : e = ek
  · subst h; ext z; simp [sw, Equiv.swap_comm a]
  · simp [sw, Function.update_of_ne h]
  · subst h; funext z; simp [sw, Equiv.swap_comm a]
  · simp [sw, Function.update_of_ne h]
  · subst h; simp [sw]
  · simp [sw, Function.update_of_ne h]

theorem decaps_sw (ek : Pb) (a : Rho) (ω : Encaps Pb Rho Ct Sk × (Pb → Rho)) (e : Pb) (c : Ct) :
    decaps (sw ek a ω).1 e c = decaps ω.1 e c := by
  by_cases hc : ∃ z, ω.1.1 e z = c
  · obtain ⟨z, rfl⟩ := hc
    rw [decaps_enc]
    by_cases h : e = ek
    · subst h
      have e1 : ω.1.1 e z = (sw e a ω).1.1 e (Equiv.swap (ω.2 e) a z) := by simp [sw]
      rw [e1, decaps_enc]; simp [sw]
    · have e1 : ω.1.1 e z = (sw ek a ω).1.1 e z := by simp [sw, Function.update_of_ne h]
      rw [e1, decaps_enc]; simp [sw, Function.update_of_ne h]
  · have hc' : ¬ ∃ z, (sw ek a ω).1.1 e z = c := by
      rintro ⟨z, hz⟩
      by_cases h : e = ek
      · subst h; exact hc ⟨Equiv.swap (ω.2 e) a z, by simpa [sw] using hz⟩
      · exact hc ⟨z, by simpa [sw, Function.update_of_ne h] using hz⟩
    unfold decaps; rw [dif_neg hc, dif_neg hc']

theorem answer_sw (Γ : K → Pb) (ek : Pb) (a : Rho) (ω : Encaps Pb Rho Ct Sk × (Pb → Rho)) (q : Query K Pb Rho Ct)
    (h1 : coinsOf q ≠ some (ek, ω.2 ek)) (h2 : coinsOf q ≠ some (ek, a)) : answer Γ ω.1 q = answer Γ (sw ek a ω).1 q := by
  cases q with
  | gen x => rfl
  | dec x c => simp only [answer, decaps_sw]
  | cipher e z =>
    by_cases h : e = ek
    · subst h
      have z1 : z ≠ ω.2 e := fun h => h1 (by simp [coinsOf, h])
      have z2 : z ≠ a := fun h => h2 (by simp [coinsOf, h])
      simp [answer, sw, Equiv.swap_apply_of_ne_of_ne z1 z2]
    · simp [answer, sw, Function.update_of_ne h]
  | session e z =>
    by_cases h : e = ek
    · subst h
      have z1 : z ≠ ω.2 e := fun h => h1 (by simp [coinsOf, h])
      have z2 : z ≠ a := fun h => h2 (by simp [coinsOf, h])
      simp [answer, sw, Equiv.swap_apply_of_ne_of_ne z1 z2]
    · simp [answer, sw, Function.update_of_ne h]

def Hit (Γ : K → Pb) (Pc : (Pb → Ct) × (Pb → Sk) → Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O)
    (ω : Encaps Pb Rho Ct Sk × (Pb → Rho)) : Prop :=
  ∃ q ∈ Tree.calls (answer Γ ω.1) (Pc (encapsulated ω)), ∃ ek, coinsOf q = some (ek, ω.2 ek)

variable [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype Sk]

theorem hit_count (Γ : K → Pb) (Pc : (Pb → Ct) × (Pb → Sk) → Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O) (Q : ℕ)
    (hQ : ∀ d, AtMost (Pc d) Q) :
    (univ.filter (Hit Γ Pc)).card * (Fintype.card Rho - Q) ≤ Q * Fintype.card (Encaps Pb Rho Ct Sk × (Pb → Rho)) := by
  set L : Encaps Pb Rho Ct Sk × (Pb → Rho) → List (Query K Pb Rho Ct) := fun ω => Tree.calls (answer Γ ω.1) (Pc (encapsulated ω))
  set E : ℕ → Encaps Pb Rho Ct Sk × (Pb → Rho) → Prop := fun t ω => ∃ ek, ((L ω)[t]?).bind coinsOf = some (ek, ω.2 ek) ∧
    ∀ q ∈ (L ω).take t, coinsOf q ≠ some (ek, ω.2 ek)
  have hsub : univ.filter (Hit Γ Pc) ⊆ (range Q).biUnion fun t => univ.filter (E t) := by
    intro ω hω
    obtain ⟨q, hq, ek, hd⟩ := (mem_filter.1 hω).2
    have hex : ∃ i, ∃ h : i < (L ω).length, ∃ e, coinsOf ((L ω)[i]) = some (e, ω.2 e) := by
      obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem hq
      exact ⟨i, hi, ek, by rw [hqi]; exact hd⟩
    obtain ⟨hlt, e, he⟩ := Nat.find_spec hex
    refine mem_biUnion.2 ⟨Nat.find hex, mem_range.2 (lt_of_lt_of_le hlt ((hQ _).len _)), mem_filter.2 ⟨mem_univ _, e, ?_, ?_⟩⟩
    · rw [List.getElem?_eq_getElem hlt]; exact he
    · intro q' hq' hd'
      obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq'
      rw [List.length_take] at hj
      refine Nat.find_min hex (lt_of_lt_of_le hj (min_le_left _ _)) ⟨lt_of_lt_of_le hj (min_le_right _ _), e, ?_⟩
      rw [← hd', ← hqj, List.getElem_take]
  have hE : ∀ t < Q, (univ.filter (E t)).card * (Fintype.card Rho - Q) ≤ Fintype.card (Encaps Pb Rho Ct Sk × (Pb → Rho)) := by
    intro t ht
    set SP : (Encaps Pb Rho Ct Sk × (Pb → Rho)) × Rho → Prop := fun p => ∃ ek,
      ((L p.1)[t]?).bind coinsOf = some (ek, p.1.2 ek) ∧ (∀ q ∈ (L p.1).take t, coinsOf q ≠ some (ek, p.1.2 ek)) ∧
      ∀ q ∈ (L p.1).take t, coinsOf q ≠ some (ek, p.2)
    obtain ⟨S, hS⟩ : ∃ S : Finset ((Encaps Pb Rho Ct Sk × (Pb → Rho)) × Rho), ∀ p, p ∈ S ↔ SP p :=
      ⟨univ.filter SP, fun p => by simp⟩
    set f : (Encaps Pb Rho Ct Sk × (Pb → Rho)) × Rho → Encaps Pb Rho Ct Sk × (Pb → Rho) := fun p =>
      match ((L p.1)[t]?).bind coinsOf with | some e => sw e.1 p.2 p.1 | none => p.1
    have key : ∀ p ∈ S, ∃ ek, f p = sw ek p.2 p.1 ∧ ((L (f p))[t]?).bind coinsOf = some (ek, p.1.2 ek) := by
      intro p hp
      obtain ⟨ek, h1, h2, h3⟩ := (hS p).1 hp
      have hf : f p = sw ek p.2 p.1 := by simp only [f, h1]
      refine ⟨ek, hf, ?_⟩
      have := take_congr (answer Γ p.1.1) (answer Γ (sw ek p.2 p.1).1) (Pc (encapsulated p.1)) t
        fun q hq => answer_sw Γ ek p.2 p.1 q (h2 q hq) (h3 q hq)
      have e1 : (L p.1)[t]? = ((L p.1).take (t + 1))[t]? := by simp
      have e2 : (L (sw ek p.2 p.1))[t]? = ((L (sw ek p.2 p.1)).take (t + 1))[t]? := by simp
      rw [hf, e2, ← h1, e1]
      simp only [L, encapsulated_sw, this]
    have hinj : S.card ≤ Fintype.card (Encaps Pb Rho Ct Sk × (Pb → Rho)) := by
      rw [← card_univ]
      refine card_le_card_of_injOn f (fun _ _ => mem_univ _) fun p hp p' hp' e => ?_
      obtain ⟨ek, a1, a2⟩ := key p hp
      obtain ⟨ek', b1, b2⟩ := key p' hp'
      rw [e, b2] at a2
      simp only [Option.some.injEq, Prod.mk.injEq] at a2
      obtain ⟨rfl, hz⟩ := a2
      have e3 : sw ek' p.2 p.1 = sw ek' p'.2 p'.1 := by rw [← a1, ← b1, e]
      refine Prod.ext ?_ ?_
      · rw [← sw_sw ek' p.2 p.1, e3, ← hz, sw_sw]
      · have := congrArg (fun ω => ω.2 ek') e3; simpa [sw] using this
    refine le_trans ?_ hinj
    have hfib : ∀ ω ∈ univ.filter (E t), Fintype.card Rho - Q ≤ (S.filter fun p => p.1 = ω).card := by
      intro ω hω
      obtain ⟨ek, h1, h2⟩ := (mem_filter.1 hω).2
      set B : Finset Rho := (((L ω).take t).filterMap fun q => (coinsOf q).map Prod.snd).toFinset
      have hB : B.card ≤ Q := (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans
        (by rw [List.length_take]; omega))
      have h3 : (univ \ B).card ≤ (S.filter fun p => p.1 = ω).card := by
        refine card_le_card_of_injOn (fun a => (ω, a)) (fun a ha => ?_) fun a _ a' _ h => by simpa using h
        simp only [coe_sdiff, coe_univ, Set.mem_diff, Set.mem_univ, mem_coe, true_and] at ha
        refine mem_coe.2 (mem_filter.2 ⟨(hS _).2 ⟨ek, h1, h2, fun q hq hd => ha ?_⟩, rfl⟩)
        exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨q, hq, by rw [hd]; rfl⟩)
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at h3
      omega
    calc _ = ∑ _ω ∈ univ.filter (E t), (Fintype.card Rho - Q) := by simp
      _ ≤ ∑ ω ∈ univ.filter (E t), (S.filter fun p => p.1 = ω).card := sum_le_sum hfib
      _ ≤ ∑ ω, (S.filter fun p => p.1 = ω).card := sum_le_sum_of_subset (subset_univ _)
      _ = S.card := (card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => mem_univ _).symm
  calc _ ≤ (∑ t ∈ range Q, (univ.filter (E t)).card) * (Fintype.card Rho - Q) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ t ∈ range Q, (univ.filter (E t)).card * (Fintype.card Rho - Q) := sum_mul _ _ _
    _ ≤ ∑ _t ∈ range Q, Fintype.card (Encaps Pb Rho Ct Sk × (Pb → Rho)) := sum_le_sum fun t ht => hE t (mem_range.1 ht)
    _ = _ := by simp

end LowerBounds.Timelock.Kem
