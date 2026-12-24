import Quantum.Proof.WalkDefs
import Quantum.Proof.Compressed.LiftSchur
import Common.Prog
/-! # HashChain with a closed part: counts of values and of cells -/
noncomputable section
open Classical Finset
namespace Common.Walk.Closed
open Compressed
variable {C V T : Type} [Fintype C] [Fintype V] [Nonempty V]

theorem chance_of_unif {S : Set V} {x : ℝ} (hx : 0 ≤ x) (h : (unif V).toOuterMeasure S ≤ .ofReal x) :
    (chance S : ℝ) ≤ x := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply] at h
  have h2 := ENNReal.toReal_le_of_le_ofReal hx h
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h2
  unfold chance
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  push_cast
  convert h2
theorem chance_mono {S S' : Set V} (h : S ⊆ S') : (chance S : ℝ) ≤ chance S' := by
  rw [chance_eq, chance_eq]
  gcongr with u
  by_cases hu : u ∈ S
  · simp [hu, h hu]
  · simp only [hu, if_false]; split_ifs <;> norm_num
theorem chance_union (S S' : Set V) : (chance (S ∪ S') : ℝ) ≤ chance S + chance S' := by
  rw [chance_eq, chance_eq, chance_eq, ← add_div, ← sum_add_distrib]
  gcongr with u
  by_cases hu : u ∈ S <;> by_cases hu' : u ∈ S' <;> simp [hu, hu']
theorem chance_empty : (chance (∅ : Set V) : ℝ) = 0 := by simp [chance]
/-- The union bound over a finite set of events. -/
theorem chance_some {ι : Type} (I : Finset ι) (S : ι → Set V) {x : ℝ} (h : ∀ i ∈ I, (chance (S i) : ℝ) ≤ x) :
    (chance {u | ∃ i ∈ I, u ∈ S i} : ℝ) ≤ I.card * x := by
  induction I using Finset.induction_on with
  | empty => simp [chance]
  | insert a I ha ih =>
    have e : {u | ∃ i ∈ insert a I, u ∈ S i} = S a ∪ {u | ∃ i ∈ I, u ∈ S i} := by ext u; simp
    rw [e, card_insert_of_notMem ha]
    refine (chance_union _ _).trans ?_
    have := ih fun i hi => h i (mem_insert_of_mem hi)
    have := h a (mem_insert_self _ _)
    push_cast; linarith

theorem mem_entries {D : DB C V} {a : C × V} : a ∈ entries D ↔ D a.1 = some a.2 := by simp [entries]
theorem mem_put {E : DB C V} {j : C} {u : V} (hj : E j = none) {a : C × V} :
    a ∈ entries (E.put j u) ↔ a = (j, u) ∨ a ∈ entries E := by
  obtain ⟨c, v⟩ := a
  simp only [mem_entries, DB.put, Prod.mk.injEq]
  by_cases hc : c = j
  · subst hc; simp [hj, eq_comm]
  · simp [Function.update_of_ne hc, hc]
theorem mem_drop {D : DB C V} {j : C} {a : C × V} (ha : a ∈ entries D) (hj : a.1 ≠ j) : a ∈ entries (D.drop j) := by
  rw [mem_entries] at ha ⊢
  simpa [DB.drop, Function.update_of_ne hj] using ha
theorem put_drop {D : DB C V} {j : C} {u : V} (h : D j = some u) : (D.drop j).put j u = D := by
  simp only [DB.put, DB.drop, Function.update_idem]
  rw [← h, Function.update_eq_self]
theorem entries_put {E : DB C V} {j : C} (u : V) (hj : E j = none) : entries E ⊆ entries (E.put j u) :=
  fun _ ha => (mem_put hj).2 (.inr ha)
theorem entries_within {D D' : DB C V} (h : D.Within D') : entries D ⊆ entries D' :=
  fun _ ha => mem_entries.2 (h _ _ (mem_entries.1 ha))
theorem entries_one (D : DB C V) : ∀ a ∈ entries D, ∀ b ∈ entries D, a.1 = b.1 → a = b := by
  intro a ha b hb e
  rw [mem_entries] at ha hb
  rw [e, hb] at ha
  exact Prod.ext e (Option.some.inj ha).symm
theorem card_of_encard {p : C → Prop} {s : ℕ} (h : Set.encard {c | p c} ≤ s) : (univ.filter p).card ≤ s := by
  have e : {c | p c} = ((univ.filter p : Finset C) : Set C) := by ext c; simp
  rw [e, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h
theorem card_entries {D : DB C V} {s : ℕ} (h : D.AtMost s) : (entries D).card ≤ s := by
  refine le_trans ?_ (card_of_encard h)
  refine card_le_card_of_injOn Prod.fst (fun a ha => ?_) fun a ha b hb e => entries_one D a ha b hb e
  have := mem_entries.1 (mem_coe.1 ha)
  simp [this]
theorem atMost_of_put {E : DB C V} {j : C} {u : V} {s : ℕ} (hj : E j = none) (h : (E.put j u).AtMost s) : E.AtMost s := by
  refine le_trans (Set.encard_le_encard fun c hc => ?_) h
  have : c ≠ j := fun e => hc (e ▸ hj)
  simpa [DB.put, Function.update_of_ne this] using hc
theorem atMost_of_loose {Rc E : DB C V} {U n : ℕ} (hR : Rc.AtMost n) (hL : Loose Rc E U) : E.AtMost (U + n) := by
  have sub : {c | E c ≠ none} ⊆ {c | E c ≠ none ∧ Rc c = none} ∪ {c | Rc c ≠ none} := fun c hc => by
    by_cases h : Rc c = none
    · exact .inl ⟨hc, h⟩
    · exact .inr h
  refine (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans ?_)
  push_cast
  exact add_le_add hL hR

/-- A new value makes a clash with measure at most s γ. -/
theorem chance_clash (head : V → T) {γ : ℝ} (hγ : 0 ≤ γ) (hs : ∀ t, (chance {y | head y = t} : ℝ) ≤ γ) {E : DB C V} {j : C}
    {s : ℕ} (hj : E j = none) (hE : E.AtMost s) (h0 : ¬ HashChain.Clash head (entries E)) :
    (chance {u | HashChain.Clash head (entries (E.put j u))} : ℝ) ≤ s * γ := by
  refine le_trans (chance_mono (S' := {u | ∃ a ∈ entries E, u ∈ {y | head y = head a.2}}) ?_)
    ((chance_some _ _ fun a _ => hs _).trans (by gcongr; exact_mod_cast card_entries hE))
  rintro u ⟨a, ha, b, hb, hab, e⟩
  rcases (mem_put hj).1 ha with rfl | ha' <;> rcases (mem_put hj).1 hb with rfl | hb'
  · exact (hab rfl).elim
  · exact ⟨b, hb', e⟩
  · exact ⟨a, ha', e.symm⟩
  · exact (h0 ⟨a, ha', b, hb', hab, e⟩).elim
/-- A value has a head that one of at most m cells names with measure at most ν m γ. -/
theorem chance_named (head : V → T) (names : C → Finset T) {γ : ℝ} {ν m : ℕ} (hγ : 0 ≤ γ)
    (hs : ∀ t, (chance {y | head y = t} : ℝ) ≤ γ) (hν : ∀ x, (names x).card ≤ ν) {p : C → Prop}
    (hm : Set.encard {x | p x} ≤ m) : (chance {u | ∃ x, p x ∧ head u ∈ names x} : ℝ) ≤ ν * m * γ := by
  have one (x : C) : (chance {u | head u ∈ names x} : ℝ) ≤ ν * γ := by
    refine le_trans (chance_mono (S' := {u | ∃ t ∈ names x, u ∈ {y | head y = t}}) fun u hu => ⟨_, hu, rfl⟩)
      ((chance_some _ _ fun t _ => hs t).trans (by gcongr; exact_mod_cast hν x))
  refine le_trans (chance_mono (S' := {u | ∃ x ∈ univ.filter p, u ∈ {u | head u ∈ names x}}) ?_)
    ((chance_some _ _ fun x _ => one x).trans ?_)
  · rintro u ⟨x, hx, h⟩; exact ⟨x, by simpa using hx, h⟩
  · have : ((univ.filter p).card : ℝ) ≤ m := by exact_mod_cast card_of_encard hm
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (Nat.cast_nonneg (α := ℝ) ν) hγ)
    linarith
end Common.Walk.Closed
