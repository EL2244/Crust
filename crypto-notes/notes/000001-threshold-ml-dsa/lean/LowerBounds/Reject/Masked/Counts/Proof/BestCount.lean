import LowerBounds.Reject.Masked.Counts.Statement
/-! # Counting subsets by their four cells against two sets -/
namespace LowerBounds.Reject.Masked.Counts.BestPart
open Finset

variable {α : Type} [DecidableEq α]

theorem sum_union {s t : Finset α} (h : Disjoint s t) (F : Finset α → Finset α → ℝ) :
    ∑ B ∈ (s ∪ t).powerset, F (B ∩ s) (B ∩ t) = ∑ A ∈ s.powerset, ∑ A' ∈ t.powerset, F A A' := by
  rw [← sum_product']
  refine sum_nbij' (fun B => (B ∩ s, B ∩ t)) (fun p => p.1 ∪ p.2) (fun B _ => by simp) (fun p hp => ?_) (fun B hB => ?_)
    (fun p hp => ?_) fun _ _ => rfl
  · simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hB)]
  · simp only [mem_product, mem_powerset] at hp
    have h1 : p.2 ∩ s = ∅ := disjoint_iff_inter_eq_empty.1 (h.symm.mono_left hp.2)
    have h2 : p.1 ∩ t = ∅ := disjoint_iff_inter_eq_empty.1 (h.mono_left hp.1)
    ext1 <;> simp [union_inter_distrib_right, inter_eq_left.2 hp.1, inter_eq_left.2 hp.2, h1, h2]

omit [DecidableEq α] in
theorem sum_card (s : Finset α) (f : ℕ → ℝ) :
    ∑ A ∈ s.powerset, f #A = ∑ x ∈ range (#s + 1), ((#s).choose x : ℝ) * f x := by
  simp [sum_powerset_apply_card]

theorem sum_two {s t : Finset α} (h : Disjoint s t) (F : ℕ → ℕ → ℝ) :
    ∑ B ∈ (s ∪ t).powerset, F #(B ∩ s) #(B ∩ t) =
      ∑ x ∈ range (#s + 1), ((#s).choose x : ℝ) * ∑ y ∈ range (#t + 1), ((#t).choose y : ℝ) * F x y := by
  rw [sum_union h fun A A' => F #A #A', ← sum_card s fun x => ∑ y ∈ range (#t + 1), ((#t).choose y : ℝ) * F x y]
  exact sum_congr rfl fun A _ => sum_card t _

/-- A sum over all subsets of a function of the sizes in the four cells of `J` and `P`. -/
theorem sum_four [Fintype α] (J P : Finset α) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ B : Finset α, F #(B ∩ (J ∩ P)) #(B ∩ (J \ P)) #(B ∩ (P \ J)) #(B ∩ (Jᶜ \ P)) =
      ∑ x ∈ range (#(J ∩ P) + 1), ((#(J ∩ P)).choose x : ℝ) * ∑ y ∈ range (#(J \ P) + 1), ((#(J \ P)).choose y : ℝ) *
        ∑ z ∈ range (#(P \ J) + 1), ((#(P \ J)).choose z : ℝ) *
          ∑ w ∈ range (#(Jᶜ \ P) + 1), ((#(Jᶜ \ P)).choose w : ℝ) * F x y z w := by
  have e1 : J = J ∩ P ∪ J \ P := by ext; simp; tauto
  have e2 : Jᶜ = P \ J ∪ Jᶜ \ P := by ext; simp; tauto
  have d1 : Disjoint (J ∩ P) (J \ P) := disjoint_left.2 fun a h h' => (mem_sdiff.1 h').2 (mem_inter.1 h).2
  have d2 : Disjoint (P \ J) (Jᶜ \ P) := disjoint_left.2 fun a h h' => (mem_sdiff.1 h').2 (mem_sdiff.1 h).1
  have key := sum_union (disjoint_compl_right (a := J))
    fun A A' => F #(A ∩ (J ∩ P)) #(A ∩ (J \ P)) #(A' ∩ (P \ J)) #(A' ∩ (Jᶜ \ P))
  rw [union_compl, powerset_univ] at key
  have k1 : ∀ B : Finset α, B ∩ J ∩ (J ∩ P) = B ∩ (J ∩ P) := fun B => by ext; simp
  have k2 : ∀ B : Finset α, B ∩ J ∩ (J \ P) = B ∩ (J \ P) := fun B => by ext; simp
  have k3 : ∀ B : Finset α, B ∩ Jᶜ ∩ (P \ J) = B ∩ (P \ J) := fun B => by ext; simp
  have k4 : ∀ B : Finset α, B ∩ Jᶜ ∩ (Jᶜ \ P) = B ∩ (Jᶜ \ P) := fun B => by ext; simp
  simp only [k1, k2, k3, k4] at key
  rw [key, ← sum_two d1 fun x y => ∑ z ∈ range (#(P \ J) + 1), ((#(P \ J)).choose z : ℝ) *
    ∑ w ∈ range (#(Jᶜ \ P) + 1), ((#(Jᶜ \ P)).choose w : ℝ) * F x y z w, ← e1]
  exact sum_congr rfl fun A _ => by rw [← sum_two d2, ← e2]

theorem card_cells [Fintype α] (J P B : Finset α) :
    #(B ∩ J) = #(B ∩ (J ∩ P)) + #(B ∩ (J \ P)) ∧ #(B ∩ P) = #(B ∩ (J ∩ P)) + #(B ∩ (P \ J)) ∧
      #B = #(B ∩ (J ∩ P)) + #(B ∩ (J \ P)) + #(B ∩ (P \ J)) + #(B ∩ (Jᶜ \ P)) := by
  have a1 : #(B ∩ J) = #(B ∩ (J ∩ P)) + #(B ∩ (J \ P)) := by
    rw [← card_inter_add_card_sdiff (B ∩ J) P, inter_assoc, inter_sdiff_assoc]
  have a2 : #(B ∩ P) = #(B ∩ (J ∩ P)) + #(B ∩ (P \ J)) := by
    rw [← card_inter_add_card_sdiff (B ∩ P) J, inter_assoc, inter_sdiff_assoc, inter_comm P J]
  have a3 : #(B \ J) = #(B ∩ (P \ J)) + #(B ∩ (Jᶜ \ P)) := by
    rw [← card_inter_add_card_sdiff (B \ J) P]
    congr 2 <;> ext <;> simp <;> tauto
  exact ⟨a1, a2, by rw [← card_inter_add_card_sdiff B J, a1, a3]; ring⟩

/-- A sum over the values `y` with `x + y = k` has one term. -/
theorem sum_pick (b x k : ℕ) (g : ℕ → ℝ) :
    ∑ y ∈ range (b + 1), (b.choose y : ℝ) * (if x + y = k then g y else 0) =
      if x ≤ k then (b.choose (k - x) : ℝ) * g (k - x) else 0 := by
  split_ifs with h
  · rw [sum_eq_single (k - x) (fun y _ hy => by rw [if_neg (by omega), mul_zero]) fun hk => ?_, if_pos (by omega)]
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega), Nat.cast_zero, zero_mul]
  · exact sum_eq_zero fun y _ => by rw [if_neg (by omega), mul_zero]

/-- A sum over the sets of `k` elements as a sum over all sets. -/
theorem sum_sets {N k : ℕ} (g : Finset (Fin N) → ℝ) :
    ∑ B : Sets N k, g B.1 = ∑ B : Finset (Fin N), if #B = k then g B else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) g).symm

/-- Two pairs of sets with equal sizes and equal overlaps differ by a permutation. -/
theorem exists_perm [Fintype α] {J J' K K' : Finset α} (h1 : #J = #K) (h2 : #J' = #K') (h3 : #(J ∩ J') = #(K ∩ K')) :
    ∃ σ : Equiv.Perm α, J.map σ.toEmbedding = K ∧ J'.map σ.toEmbedding = K' := by
  classical
  have c : ∀ A A' : Finset α, ∀ p : Bool × Bool, Fintype.card {a // (decide (a ∈ A), decide (a ∈ A')) = p} =
      match p with
      | (true, true) => #(A ∩ A')
      | (true, false) => #A - #(A ∩ A')
      | (false, true) => #A' - #(A ∩ A')
      | (false, false) => Fintype.card α - (#A + #A' - #(A ∩ A')) := by
    rintro A A' ⟨_ | _, _ | _⟩ <;> rw [Fintype.card_subtype]
    · rw [← card_union_add_card_inter, Nat.add_sub_cancel, ← card_compl]; congr 1; ext; simp
    · rw [inter_comm, ← card_sdiff_add_card_inter A' A, Nat.add_sub_cancel]; congr 1; ext; simp; tauto
    · rw [← card_sdiff_add_card_inter A A', Nat.add_sub_cancel]; congr 1; ext; simp
    · congr 1; ext; simp
  let e : α ≃ α := Equiv.ofFiberEquiv (f := fun a => (decide (a ∈ J), decide (a ∈ J')))
    (g := fun a => (decide (a ∈ K), decide (a ∈ K'))) fun p => Fintype.equivOfCardEq (by
      rw [c, c, h1, h2, h3])
  have he : ∀ a, (e a ∈ K ↔ a ∈ J) ∧ (e a ∈ K' ↔ a ∈ J') := fun a => by
    have := Equiv.ofFiberEquiv_map (f := fun a => (decide (a ∈ J), decide (a ∈ J')))
      (g := fun a => (decide (a ∈ K), decide (a ∈ K'))) (fun p => Fintype.equivOfCardEq (by rw [c, c, h1, h2, h3])) a
    simpa only [Prod.mk.injEq, decide_eq_decide] using this
  refine ⟨e, ?_, ?_⟩ <;> ext a <;> rw [mem_map_equiv]
  · rw [← (he _).1, Equiv.apply_symm_apply]
  · rw [← (he _).2, Equiv.apply_symm_apply]

end LowerBounds.Reject.Masked.Counts.BestPart
