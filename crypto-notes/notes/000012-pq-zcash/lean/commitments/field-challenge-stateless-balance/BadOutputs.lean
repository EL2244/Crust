import Mathlib
import ProofSystem
/-! Lemma A3(a): classical queries to a random oracle meet a bad output with probability at most Q ε. -/
open Finset Function

namespace FieldChallenge
variable {I : Type*} {O : I → Type*} {α : Type*}

/-- a deterministic algorithm that queries an oracle and returns a value -/
inductive Alg (I : Type*) (O : I → Type*) (α : Type*) where
  | ret (a : α)
  | ask (ξ : I) (k : O ξ → Alg I O α)

def Alg.run (H : ∀ ξ, O ξ) : Alg I O α → α
  | ret a => a
  | ask ξ k => (k (H ξ)).run H
/-- the queries, in order -/
def Alg.asked (H : ∀ ξ, O ξ) : Alg I O α → List I
  | ret _ => []
  | ask ξ k => ξ :: (k (H ξ)).asked H

/-- the oracles that are free on the finite set Dom and equal to H₀ elsewhere; a uniform element is a random
oracle on Dom -/
def Oracles (H0 : ∀ ξ, O ξ) (Dom : Finset I) := {H : ∀ ξ, O ξ // ∀ ξ ∉ Dom, H ξ = H0 ξ}

instance (H0 : ∀ ξ, O ξ) (Dom : Finset I) : Nonempty (Oracles H0 Dom) := ⟨⟨H0, fun _ _ => rfl⟩⟩
instance [∀ ξ, Finite (O ξ)] (H0 : ∀ ξ, O ξ) (Dom : Finset I) : Finite (Oracles H0 Dom) :=
  Finite.of_injective (fun H (ξ : Dom) => H.1 ξ) fun H H' e => Subtype.ext (funext fun ξ => by
    by_cases h : ξ ∈ Dom
    · exact congrFun e ⟨ξ, h⟩
    · rw [H.2 ξ h, H'.2 ξ h])

theorem dens_mono {β : Type*} [Finite β] {s t : Set β} (h : s ⊆ t) : dens s ≤ dens t :=
  div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard h) (by positivity)
theorem dens_union {β : Type*} (s t : Set β) : dens (s ∪ t) ≤ dens s + dens t := by
  rw [dens, dens, dens, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_union_le s t) (by positivity)
theorem dens_nonneg {β : Type*} (s : Set β) : 0 ≤ dens s := by unfold dens; positivity

variable [DecidableEq I]
theorem asked_update (H : ∀ ξ, O ξ) (ξ : I) (y : O ξ) : ∀ (T : Alg I O α) (t : ℕ), ξ ∉ (T.asked H).take t →
    (T.asked (update H ξ y)).take (t + 1) = (T.asked H).take (t + 1)
  | .ret _, _, _ => rfl
  | .ask _ _, 0, _ => rfl
  | .ask η k, t + 1, h => by
    simp only [Alg.asked, List.take_succ_cons, List.mem_cons, not_or] at h ⊢
    rw [update_of_ne (Ne.symm h.1), asked_update H ξ y _ t h.2]

/-- Lemma A3(a). The bad set of ξ may depend on the queries made before ξ and on the values of H at other inputs,
and after t queries it has density at most ε t. An algorithm with at most Q queries gets a bad output at a new
query with probability at most the sum of the ε t. -/
theorem bad_outputs [∀ ξ, Finite (O ξ)] (H0 : ∀ ξ, O ξ) (Dom : Finset I) (T : Alg I O α) (Q : ℕ) (ε : ℕ → ℝ)
    (hQ : ∀ H, (T.asked H).length ≤ Q) (hD : ∀ H, ∀ ξ ∈ T.asked H, ξ ∈ Dom)
    (bad : ∀ ξ, List I → (∀ ξ, O ξ) → Set (O ξ)) (inv : ∀ ξ l H y, bad ξ l (update H ξ y) = bad ξ l H)
    (hε : ∀ ξ l H, dens (bad ξ l H) ≤ ε l.length) (ε0 : ∀ t, 0 ≤ ε t) :
    dens {H : Oracles H0 Dom | ∃ t ξ, (T.asked H.1)[t]? = some ξ ∧ ξ ∉ (T.asked H.1).take t ∧
      H.1 ξ ∈ bad ξ ((T.asked H.1).take t) H.1} ≤ ∑ t ∈ range Q, ε t := by
  classical
  have := Fintype.ofFinite (Oracles H0 Dom)
  let N : ℕ → I → Finset (Oracles H0 Dom) := fun t ξ =>
    {H | (T.asked H.1)[t]? = some ξ ∧ ξ ∉ (T.asked H.1).take t}
  let E : ℕ → I → Finset (Oracles H0 Dom) := fun t ξ =>
    {H ∈ N t ξ | H.1 ξ ∈ bad ξ ((T.asked H.1).take t) H.1}
  have one : ∀ t, ∀ ξ ∈ Dom, (#(E t ξ) : ℝ) ≤ ε t * #(N t ξ) := fun t ξ hξ => by
    have := Fintype.ofFinite (O ξ)
    let up : Oracles H0 Dom → O ξ → Oracles H0 Dom := fun H y =>
      ⟨update H.1 ξ y, fun η hη => by rw [update_of_ne fun e : η = ξ => hη (e ▸ hξ), H.2 η hη]⟩
    have st : ∀ H ∈ N t ξ, ∀ y, up H y ∈ N t ξ ∧ (T.asked (up H y).1).take t = (T.asked H.1).take t := by
      intro H hH y
      obtain ⟨a, b⟩ := (mem_filter.1 hH).2
      have e := asked_update H.1 ξ y T t b
      have e1 : (T.asked (up H y).1).take t = (T.asked H.1).take t := by
        simpa [List.take_take] using congrArg (List.take t) e
      refine ⟨mem_filter.2 ⟨mem_univ _, ?_, e1 ▸ b⟩, e1⟩
      simpa [List.getElem?_take, a] using congrArg (·[t]?) e
    have c0 : (0 : ℝ) < Fintype.card (O ξ) := by
      have : Nonempty (O ξ) := ⟨H0 ξ⟩
      exact_mod_cast Fintype.card_pos
    have inj : #(E t ξ ×ˢ (univ : Finset (O ξ))) ≤
        #((N t ξ).sigma fun H => (bad ξ ((T.asked H.1).take t) H.1).toFinset) := by
      refine card_le_card_of_injOn (fun p => ⟨up p.1 p.2, p.1.1 ξ⟩) (fun p hp => ?_) fun p _ p' _ e => ?_
      · obtain ⟨a, b⟩ := mem_filter.1 (mem_product.1 hp).1
        refine mem_sigma.2 ⟨(st _ a _).1, ?_⟩
        simpa only [Set.mem_toFinset, (st _ a _).2, up, inv] using b
      · obtain ⟨e1, e2⟩ := Sigma.mk.inj e
        have e1 := congrArg Subtype.val e1
        refine Prod.ext (Subtype.ext (funext fun η => ?_)) (by simpa [up] using congrFun e1 ξ)
        by_cases h : η = ξ
        · subst h; exact eq_of_heq e2
        · simpa [up, h] using congrFun e1 η
    rw [card_product, card_sigma, card_univ] at inj
    refine le_of_mul_le_mul_right (((Nat.cast_mul _ _).symm.le.trans (Nat.cast_le.2 inj)).trans ?_) c0
    push_cast
    refine (sum_le_card_nsmul _ _ (ε t * Fintype.card (O ξ)) fun H hH => ?_).trans (le_of_eq (by simp; ring))
    have := hε ξ ((T.asked H.1).take t) H.1
    rwa [List.length_take_of_le (List.getElem?_eq_some_iff.1 (mem_filter.1 hH).2.1).1.le, dens,
      Nat.card_eq_fintype_card, div_le_iff₀ c0, Set.ncard_eq_toFinset_card'] at this
  have two : ∀ t, ∑ ξ ∈ Dom, #(N t ξ) ≤ Fintype.card (Oracles H0 Dom) := fun t => by
    rw [← card_biUnion fun ξ _ η _ hne => disjoint_left.2 fun H a b =>
      hne (Option.some.inj ((mem_filter.1 a).2.1.symm.trans (mem_filter.1 b).2.1))]
    exact card_le_univ _
  have c0 : (0 : ℝ) < Fintype.card (Oracles H0 Dom) := by exact_mod_cast Fintype.card_pos
  rw [dens, Nat.card_eq_fintype_card, div_le_iff₀ c0, Set.ncard_eq_toFinset_card']
  calc _ ≤ (#((range Q).biUnion fun t => Dom.biUnion (E t)) : ℝ) := by
        refine Nat.cast_le.2 (card_le_card fun H hH => ?_)
        obtain ⟨t, ξ, a, b, c⟩ := Set.mem_toFinset.1 hH
        exact mem_biUnion.2 ⟨t, mem_range.2 ((List.getElem?_eq_some_iff.1 a).1.trans_le (hQ _)),
          mem_biUnion.2 ⟨ξ, hD _ _ (List.mem_of_getElem? a), by simp [E, N, a, b, c]⟩⟩
    _ ≤ ∑ t ∈ range Q, ∑ ξ ∈ Dom, (#(E t ξ) : ℝ) := by
        exact_mod_cast card_biUnion_le.trans (sum_le_sum fun t _ => card_biUnion_le)
    _ ≤ ∑ t ∈ range Q, ε t * Fintype.card (Oracles H0 Dom) := sum_le_sum fun t _ =>
        (sum_le_sum (one t)).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast two t) (ε0 t))
    _ = _ := by rw [sum_mul]

/-- the case of bad sets of density at most ε that do not depend on the order of the queries: the bound is Q ε -/
theorem bad_outputs' [∀ ξ, Finite (O ξ)] (H0 : ∀ ξ, O ξ) (Dom : Finset I) (T : Alg I O α) (Q : ℕ) (ε : ℝ)
    (hQ : ∀ H, (T.asked H).length ≤ Q) (hD : ∀ H, ∀ ξ ∈ T.asked H, ξ ∈ Dom)
    (bad : ∀ ξ, (∀ ξ, O ξ) → Set (O ξ)) (inv : ∀ ξ H y, bad ξ (update H ξ y) = bad ξ H)
    (hε : ∀ ξ H, dens (bad ξ H) ≤ ε) (ε0 : 0 ≤ ε) :
    dens {H : Oracles H0 Dom | ∃ ξ ∈ T.asked H.1, H.1 ξ ∈ bad ξ H.1} ≤ Q * ε := by
  refine (dens_mono ?_).trans ((bad_outputs H0 Dom T Q (fun _ => ε) hQ hD (fun ξ _ => bad ξ) (fun ξ _ => inv ξ)
    (fun ξ _ => hε ξ) fun _ => ε0).trans (by simp))
  rintro H ⟨ξ, a, b⟩
  refine ⟨(T.asked H.1).idxOf ξ, ξ, List.getElem?_idxOf a, fun h => ?_, b⟩
  exact lt_irrefl _ ((List.mem_take_iff_idxOf_lt a).1 h)

omit [DecidableEq I] in
/-- T makes at most Q queries, all in Dom, and among them those that the verifier reads on T's output -/
structure Alg.Within (T : Alg I O α) (Dom : Finset I) (Q : ℕ) (Reads : (∀ ξ, O ξ) → α → I → Prop) : Prop where
  len : ∀ H, (T.asked H).length ≤ Q
  dom : ∀ H, ∀ ξ ∈ T.asked H, ξ ∈ Dom
  ver : ∀ H ξ, Reads H (T.run H) ξ → ξ ∈ T.asked H

theorem wins_le [∀ ξ, Finite (O ξ)] (H0 : ∀ ξ, O ξ) {Dom Q Reads} {T : Alg I O α} (hT : T.Within Dom Q Reads)
    (Wins : (∀ ξ, O ξ) → α → Prop) (ε : ℝ) (bad : ∀ ξ, (∀ ξ, O ξ) → Set (O ξ))
    (inv : ∀ ξ H y, bad ξ (update H ξ y) = bad ξ H) (hε : ∀ ξ H, dens (bad ξ H) ≤ ε) (ε0 : 0 ≤ ε)
    (det : ∀ H a, (∀ ξ, Reads H a ξ → H ξ ∉ bad ξ H) → ¬ Wins H a) :
    dens {H : Oracles H0 Dom | Wins H.1 (T.run H.1)} ≤ Q * ε :=
  le_trans (dens_mono fun H hH => by
    by_contra hc; exact det _ _ (fun ξ a b => hc ⟨ξ, hT.ver _ _ a, b⟩) hH)
    (bad_outputs' H0 Dom T Q ε hT.len hT.dom bad inv hε ε0)

/-- the queries of l before the first ξ -/
def before (l : List I) (ξ : I) : List I := l.take (l.idxOf ξ)
theorem before_or {l : List I} {ξ η : I} (a : ξ ∈ l) (b : η ∈ l) (h : ξ ≠ η) : ξ ∈ before l η ∨ η ∈ before l ξ := by
  rw [before, before, List.mem_take_iff_idxOf_lt a, List.mem_take_iff_idxOf_lt b]
  exact lt_or_gt_of_ne fun e => h ((List.idxOf_inj a).1 e)

theorem wins_le_before [∀ ξ, Finite (O ξ)] (H0 : ∀ ξ, O ξ) {Dom Q Reads} {T : Alg I O α} (hT : T.Within Dom Q Reads)
    (Wins : (∀ ξ, O ξ) → α → Prop) (ε : ℕ → ℝ) (bad : ∀ ξ, List I → (∀ ξ, O ξ) → Set (O ξ))
    (inv : ∀ ξ l H y, bad ξ l (update H ξ y) = bad ξ l H) (hε : ∀ ξ l H, dens (bad ξ l H) ≤ ε l.length)
    (ε0 : ∀ t, 0 ≤ ε t)
    (det : ∀ H a l, (∀ ξ, Reads H a ξ → ξ ∈ l) → (∀ ξ ∈ l, H ξ ∉ bad ξ (before l ξ) H) → ¬ Wins H a) :
    dens {H : Oracles H0 Dom | Wins H.1 (T.run H.1)} ≤ ∑ t ∈ range Q, ε t :=
  le_trans (dens_mono fun H hH => by
    by_contra hc
    exact det _ _ _ (hT.ver _) (fun ξ a b => hc ⟨_, ξ, List.getElem?_idxOf a,
      fun h => lt_irrefl _ ((List.mem_take_iff_idxOf_lt a).1 h), b⟩) hH)
    (bad_outputs H0 Dom T Q ε hT.len hT.dom bad inv hε ε0)

#print axioms bad_outputs
#print axioms bad_outputs'
end FieldChallenge
