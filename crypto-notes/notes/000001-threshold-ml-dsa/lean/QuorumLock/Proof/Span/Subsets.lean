import QuorumLock.Proof.Span.FirstCalls
/-! # Subsets of the messages that were called -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock.Adaptive
open Shared.QueryTrees

theorem smallRelation_equiv {F : Type} [Field F] {ι G G' : Type} [DecidableEq G] [DecidableEq G'] {K D : ℕ} (x : ι → F)
    (H : G → Fin K → F) (e : G ≃ G') (h : SmallRelation K D x H) : SmallRelation K D x (fun g' => H (e.symm g')) := by
  obtain ⟨S, grp, lam, h1, h2, h3, h4, h5⟩ := h
  refine ⟨S, fun a => e (grp a), lam, h1, h2, fun g' => ?_, fun g' => ?_, ?_⟩
  · obtain ⟨a, ha, hg⟩ := h3 (e.symm g'); exact ⟨a, ha, by simp [hg]⟩
  · have := h4 (e.symm g')
    refine le_trans (le_of_eq ?_) this
    congr 1; ext a; simp [Equiv.eq_symm_apply]
  · simpa using h5

variable {I X α : Type} [DecidableEq I]

noncomputable def consEnum {n : ℕ} (a : I) (S : Finset I) (ha : a ∉ S) (e : Fin n ≃ S) :
    Fin (n + 1) ≃ (insert a S : Finset I) := by
  refine Equiv.ofBijective (Fin.cases ⟨a, Finset.mem_insert_self _ _⟩
    (fun j => ⟨e j, Finset.mem_insert_of_mem (e j).2⟩)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun j j' hjj => ?_, ?_⟩
  · induction j using Fin.cases <;> induction j' using Fin.cases
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ, Subtype.mk.injEq] at hjj
      exact absurd (hjj ▸ (e _).2) ha
    · simp only [Fin.cases_zero, Fin.cases_succ, Subtype.mk.injEq] at hjj
      exact absurd (hjj.symm ▸ (e _).2) ha
    · simp only [Fin.cases_succ, Subtype.mk.injEq] at hjj
      exact congrArg Fin.succ (e.injective (Subtype.ext hjj))
  · have : S.card = n := by simpa using (Fintype.card_congr e).symm
    simp [Finset.card_insert_of_notMem ha, this]

theorem ofFn_consEnum {n : ℕ} (G : I → X) (a : I) (S : Finset I) (ha : a ∉ S) (e : Fin n ≃ S) :
    List.ofFn (fun j => G (consEnum a S ha e j)) = G a :: List.ofFn (fun j => G (e j)) := by
  rw [List.ofFn_succ]
  simp [consEnum]

theorem subset_ev (G : I → X) : ∀ (t : Alg I X α) (A T : Finset I), Disjoint T A → (∀ a ∈ T, a ∈ t.asked G) →
    ∀ R : List X → Prop, (∀ (n : ℕ) (e : Fin n ≃ T), R (List.ofFn fun j => G (e j))) → Ev G t A T.card R
  | .ret _, A, T, _, hT, R, hR => by
    have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by simpa using hT a ha
    subst hT0
    refine ⟨by simp, ?_⟩
    have := hR 0 (Equiv.equivOfIsEmpty _ _)
    simpa using this
  | .ask a c, A, T, hd, hT, R, hR => by
    simp only [Ev]
    by_cases haA : a ∈ A
    · rw [if_pos haA]
      have haT : a ∉ T := fun h => Finset.disjoint_left.1 hd h haA
      refine subset_ev G (c (G a)) A T hd (fun b hb => ?_) R hR
      have := hT b hb
      simp only [Alg.asked_ask, List.mem_cons] at this
      rcases this with h | h
      · exact absurd (h ▸ hb) haT
      · exact h
    · rw [if_neg haA]
      have hd' : Disjoint (T.erase a) (insert a A) := by
        rw [Finset.disjoint_left]; intro b hb hb'
        rw [Finset.mem_insert] at hb'
        rcases hb' with rfl | hb'
        · simp at hb
        · exact Finset.disjoint_left.1 hd (Finset.mem_of_mem_erase hb) hb'
      have hsub : ∀ b ∈ T.erase a, b ∈ (c (G a)).asked G := by
        intro b hb
        have := hT b (Finset.mem_of_mem_erase hb)
        simp only [Alg.asked_ask, List.mem_cons] at this
        rcases this with h | h
        · exact absurd h (Finset.ne_of_mem_erase hb)
        · exact h
      by_cases haT : a ∈ T
      · right
        have hc : T.card = (T.erase a).card + 1 := (Finset.card_erase_add_one haT).symm
        refine ⟨(T.erase a).card, hc, subset_ev G (c (G a)) (insert a A) (T.erase a) hd' hsub _ fun n e' => ?_⟩
        have hins : insert a (T.erase a) = T := Finset.insert_erase haT
        have hnot : a ∉ T.erase a := by simp
        have key := hR (n + 1) ((consEnum a (T.erase a) hnot e').trans (Equiv.subtypeEquivRight fun b => by rw [hins]))
        have e1 : (List.ofFn fun j => G (((consEnum a (T.erase a) hnot e').trans
            (Equiv.subtypeEquivRight fun b => by rw [hins])) j : I)) =
            List.ofFn (fun j => G (consEnum a (T.erase a) hnot e' j)) := rfl
        rw [e1, ofFn_consEnum] at key
        exact key
      · left
        have hTe : T.erase a = T := Finset.erase_eq_of_notMem haT
        rw [hTe] at hd' hsub
        exact subset_ev G (c (G a)) (insert a A) T hd' hsub R hR

end QuorumLock.Adaptive
