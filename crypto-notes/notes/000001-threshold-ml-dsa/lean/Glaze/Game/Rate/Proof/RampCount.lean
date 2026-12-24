import Mathlib
/-! # Sums over the sets that hold one party, by size and by the number of signers -/
namespace Glaze.Game.Rate
open Finset
variable {α R : Type} [DecidableEq α] [Fintype α] [CommSemiring R]

theorem sum_holding {A B S : Finset α} {i : α} (hi : i ∈ S) (hA : A ⊆ S) (hB : Disjoint B S) (iA : i ∉ A) (F : ℕ → ℕ → R) :
    ∑ G with i ∈ G ∧ G ⊆ insert i (A ∪ B), F #G #(G ∩ S) =
      ∑ a ∈ range (#A + 1), ∑ b ∈ range (#B + 1), (#A).choose a * (#B).choose b * F (a + b + 1) (a + 1) := by
  have iB : i ∉ B := fun h => disjoint_left.1 hB h hi
  have AB : ∀ x, x ∈ A → x ∉ B := fun x a b => disjoint_left.1 hB b (hA a)
  have : ∑ G with i ∈ G ∧ G ⊆ insert i (A ∪ B), F #G #(G ∩ S) = ∑ z ∈ A.powerset ×ˢ B.powerset, F (#z.1 + #z.2 + 1) (#z.1 + 1) := by
    refine (sum_nbij' (fun z => insert i (z.1 ∪ z.2)) (fun G => (G ∩ A, G ∩ B)) ?_ ?_ ?_ ?_ ?_).symm
    · intro z hz
      simp only [mem_product, mem_powerset] at hz
      simp only [mem_filter, mem_univ, true_and, mem_insert_self]
      exact insert_subset_insert _ (union_subset_union hz.1 hz.2)
    · intro G _
      simp
    · intro z hz
      simp only [mem_product, mem_powerset] at hz
      refine Prod.ext ?_ ?_ <;> ext x <;> simp only [mem_inter, mem_insert, mem_union]
      · exact ⟨fun ⟨h, a⟩ => h.elim (fun e => absurd (e ▸ a) iA) (·.elim id fun b => absurd (hz.2 b) (AB x a)),
          fun h => ⟨.inr (.inl h), hz.1 h⟩⟩
      · exact ⟨fun ⟨h, b⟩ => h.elim (fun e => absurd (e ▸ b) iB) (·.elim (fun a => absurd b (AB x (hz.1 a))) id),
          fun h => ⟨.inr (.inr h), hz.2 h⟩⟩
    · intro G hG
      simp only [mem_filter, mem_univ, true_and] at hG
      ext x
      simp only [mem_inter, mem_insert, mem_union]
      refine ⟨fun h => h.elim (fun e => e ▸ hG.1) (·.elim (·.1) (·.1)), fun h => ?_⟩
      have := hG.2 h
      simp only [mem_insert, mem_union] at this
      tauto
    · intro z hz
      simp only [mem_product, mem_powerset] at hz
      have d : Disjoint z.1 z.2 := disjoint_left.2 fun x a b => AB x (hz.1 a) (hz.2 b)
      have n : i ∉ z.1 ∪ z.2 := fun h => (mem_union.1 h).elim (fun a => iA (hz.1 a)) fun b => iB (hz.2 b)
      have e : insert i (z.1 ∪ z.2) ∩ S = insert i z.1 := by
        ext x
        simp only [mem_inter, mem_insert, mem_union]
        exact ⟨fun ⟨h, s⟩ => h.imp_right (·.elim id fun b => absurd s (disjoint_left.1 hB (hz.2 b))),
          fun h => h.elim (fun e => ⟨.inl e, e ▸ hi⟩) fun a => ⟨.inr (.inl a), hA (hz.1 a)⟩⟩
      rw [e, card_insert_of_notMem n, card_union_of_disjoint d, card_insert_of_notMem fun a => iA (hz.1 a)]
  rw [this, sum_product]
  rw [sum_congr rfl fun x _ => sum_powerset_apply_card (x := B) fun b => F (#x + b + 1) (#x + 1), sum_powerset_apply_card fun a => ∑ b ∈ range (#B + 1), (#B).choose b • F (a + b + 1) (a + 1)]
  simp only [nsmul_eq_mul, mul_sum, mul_assoc]

/-- All sets that hold `i`. -/
theorem sum_holding_all {S : Finset α} {i : α} (hi : i ∈ S) (F : ℕ → ℕ → R) : ∑ G with i ∈ G, F #G #(G ∩ S) =
    ∑ a ∈ range #S, ∑ b ∈ range (Fintype.card α - #S + 1), (#S - 1).choose a * (Fintype.card α - #S).choose b * F (a + b + 1) (a + 1) := by
  have := sum_holding (A := S.erase i) (B := Sᶜ) hi (erase_subset _ _) disjoint_compl_left (notMem_erase _ _) F
  rw [card_erase_of_mem hi, card_compl, Nat.sub_add_cancel (card_pos.2 ⟨i, hi⟩)] at this
  rw [← this]
  refine sum_congr (filter_congr fun G _ => ⟨fun h => ⟨h, fun x _ => ?_⟩, (·.1)⟩) fun _ _ => rfl
  by_cases x = i <;> by_cases x ∈ S <;> simp [*]

/-- The sets that hold `i` and lie in `V`. -/
theorem sum_holding_in {S V : Finset α} {i : α} (hi : i ∈ S) (hV : i ∈ V) (F : ℕ → ℕ → R) :
    ∑ G with i ∈ G ∧ G ⊆ V, F #G #(G ∩ S) = ∑ a ∈ range #(V ∩ S), ∑ b ∈ range (#V - #(V ∩ S) + 1),
      (#(V ∩ S) - 1).choose a * (#V - #(V ∩ S)).choose b * F (a + b + 1) (a + 1) := by
  have m : i ∈ V ∩ S := mem_inter.2 ⟨hV, hi⟩
  have := sum_holding (A := (V ∩ S).erase i) (B := V \ S) hi ((erase_subset _ _).trans inter_subset_right) sdiff_disjoint
    (notMem_erase _ _) F
  rw [card_erase_of_mem m, Nat.sub_add_cancel (card_pos.2 ⟨i, m⟩), show #(V \ S) = #V - #(V ∩ S) by
    have := card_sdiff_add_card_inter V S; omega] at this
  rw [← this, show insert i ((V ∩ S).erase i ∪ V \ S) = V by ext x; by_cases x = i <;> by_cases x ∈ S <;> simp [*]]

/-- A set of `g` parties that holds `i` and `a` signers. -/
theorem exists_group {S : Finset α} {i : α} (hi : i ∈ S) {g a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ #S) (h3 : a ≤ g)
    (h4 : g - a ≤ Fintype.card α - #S) : ∃ G, i ∈ G ∧ #G = g ∧ #(G ∩ S) = a := by
  obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (s := S.erase i) (n := a - 1) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨B, hB, cB⟩ := exists_subset_card_eq (s := Sᶜ) (n := g - a) (by rwa [card_compl])
  have iA : i ∉ A := fun h => notMem_erase _ _ (hA h)
  have sA : insert i A ⊆ S := insert_subset hi (hA.trans (erase_subset _ _))
  have dB : Disjoint B S := disjoint_left.2 fun x b s => mem_compl.1 (hB b) s
  refine ⟨insert i A ∪ B, by simp, ?_, ?_⟩
  · rw [card_union_of_disjoint (dB.symm.mono_left sA), card_insert_of_notMem iA]; omega
  · rw [union_inter_distrib_right, inter_eq_left.2 sA, disjoint_iff_inter_eq_empty.1 dB, union_empty, card_insert_of_notMem iA]; omega
end Glaze.Game.Rate
