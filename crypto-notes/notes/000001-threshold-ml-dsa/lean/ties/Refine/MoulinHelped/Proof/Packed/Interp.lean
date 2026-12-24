import Refine.MoulinHelped.Proof.Packed.Math.Split
open Moulin MoulinMajority
/-! # Lagrange weights as the code forms them

The code forms the weight of node a among a list of nodes at x as the inverse of the product of the node's differences
to the others, times the product of the differences of x to the others. This is the model's weight of the node among the
same nodes, read mod P. -/
noncomputable section
namespace Refine.Helped.Packed
open Classical Finset MoulinHelped
open Refine.Helped.Pk (weightG belowG prod_filter_ne)
variable {ι : Type}

/-- The weight at e of node a of the list L, mod P, is the code's weight of its place among the points of L. -/
theorem weight_fst_list (x : ι → ℕ) {L : List ι} (hL : L.Nodup) {s : Finset ι} (hs : ∀ j, j ∈ s ↔ j ∈ L)
    {a : ℕ} (ha : a < L.length) (e : ℕ) :
    (weight x s L[a] e).1 = weightG (L.map fun j => ((x j : ℕ) : Fp)) a (e : Fp) := by
  obtain rfl : s = L.toFinset := by ext j; rw [hs, List.mem_toFinset]
  unfold weight weightG belowG
  rw [prod_filter_ne, prod_filter_ne, Prod.fst_prod, ← prod_inv_distrib, ← prod_mul_distrib]
  simp only [List.length_map]
  have e1 : L.toFinset.erase L[a] = ((range L.length).erase a).image fun b => L.getD b (L[a]) := by
    ext j
    simp only [mem_erase, List.mem_toFinset, mem_image, mem_range]
    constructor
    · rintro ⟨hne, hj⟩
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hj
      refine ⟨b, ⟨fun h => hne (by subst h; rfl), hb⟩, by rw [List.getD_eq_getElem _ _ hb]⟩
    · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ hb]
      exact ⟨fun h => hba ((hL.getElem_inj_iff).1 h), List.getElem_mem hb⟩
  rw [e1, prod_image]
  · apply prod_congr rfl
    intro b hb
    simp only [mem_erase, mem_range] at hb
    have g1 : L.getD b L[a] = L[b] := List.getD_eq_getElem _ _ hb.2
    have g2 : (L.map fun j => ((x j : ℕ) : Fp)).getD b 0 = ((x L[b] : ℕ) : Fp) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hb.2), List.getElem_map]
    have g3 : (L.map fun j => ((x j : ℕ) : Fp)).getD a 0 = ((x L[a] : ℕ) : Fp) := by
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map]
    rw [g1, g2, g3, Prod.fst_mul, Prod.fst_inv, Prod.fst_sub, Prod.fst_sub, Prod.fst_natCast, Prod.fst_natCast,
      Prod.fst_natCast, mul_comm]
  · intro b hb c hc h
    simp only [coe_erase, coe_range, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff] at hb hc
    simp only [List.getD_eq_getElem _ _ hb.1, List.getD_eq_getElem _ _ hc.1] at h
    exact (hL.getElem_inj_iff).1 h

/-- The value at e through the nodes of L, mod P, as the code's weighted sum over places. -/
theorem through_fst_list (x : ι → ℕ) {L : List ι} (hL : L.Nodup) {s : Finset ι} (hs : ∀ j, j ∈ s ↔ j ∈ L)
    (v : ι → Twin) (e : ℕ) :
    (through x s v e).1 = ∑ a : Fin L.length,
      weightG (L.map fun j => ((x j : ℕ) : Fp)) a (e : Fp) * (v L[a]).1 := by
  have e1 : s = L.toFinset := by ext j; rw [hs, List.mem_toFinset]
  unfold through
  rw [Prod.fst_sum]
  conv_lhs => rw [e1]
  rw [List.sum_toFinset _ hL, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_eq_mul, Prod.fst_mul, ← e1, weight_fst_list x hL hs a.2]
  rfl
end Refine.Helped.Packed
