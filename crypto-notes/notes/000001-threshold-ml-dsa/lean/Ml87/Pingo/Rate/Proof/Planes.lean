import Ml87.Pingo.Rate.Proof.Packs0
/-! # Four sets and the two planes -/
noncomputable section
namespace Ml87.Pingo.Rate
open Finset _root_.Pingo Common Common.Spectrum Coin
open Rime.Turns.Covers (four fano affine)

/-- The share of a piece in the rest of party `i` of the set `A`. -/
def weight {N : ℕ} (A : Finset (Fin N)) (i : Fin N) (u : Finset (Fin N)) : ℚ := if i ∈ u then 1 / #(A ∩ u) else 0
/-- The sets of three that meet each member of `H`. -/
def seats {N : ℕ} (H : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := (powersetCard 3 univ).filter fun A => ∀ u ∈ H, (A ∩ u).Nonempty
def Even {N : ℕ} (H : Finset (Finset (Fin N))) (lo hi : ℚ) (n : ℕ) : Prop := #H ≤ 12 ∧ #(seats H) * 3 ≤ n ∧ ∀ A ∈ powersetCard 3 univ, (∀ u ∈ H, (A ∩ u).Nonempty) → ∀ i ∈ A,
  lo ≤ ∑ u ∈ H, weight A i u ^ 2 ∧ ∑ u ∈ H, weight A i u ^ 2 ≤ hi
instance {N : ℕ} (H : Finset (Finset (Fin N))) (lo hi n) : Decidable (Even H lo hi n) := by unfold Even; infer_instance
theorem plane (pieces : OnPieces) {r : Row × ℕ} (row : r ∈ rows) (three : r.1.active = 3) {H : Finset (Finset (Fin r.1.N))} (hides : Lists.Hides r.1.f H)
    {c : Pack} (hc : c.check r = true) {n : ℕ} (h : Even H c.lo c.hi n) {R : ℚ} (hR : 0 ≤ R ∧ 1 ≤ (1 - n * c.total) * R) {R' : ℝ} (eR : R = R') : ListRated r H R' := by
  intro _
  have at' (p : (seats H).sigma fun A => A) := mem_filter.1 (mem_sigma.1 p.2).1
  refine listRated_of pieces row hides (list_rate row hc (J := (seats H).sigma fun A => A) (fun p => weight p.1.1 p.1.2) (h.1.trans (by norm_num))
    (fun p => h.2.2 _ (at' p).1 (at' p).2 _ (mem_sigma.1 p.2).2) (fun p u hu => ?_) (fun A hA meet i hi => ⟨⟨⟨A, i⟩, mem_sigma.2 ⟨mem_filter.2
      ⟨mem_powersetCard.2 ⟨subset_univ _, hA.trans three⟩, meet⟩, hi⟩⟩, fun _ _ => rfl⟩) ?_ hR eR)
  · have lo := ((at' p).2 u hu).card_pos
    have hi := (card_le_card (inter_subset_left (s₂ := u))).trans_eq (mem_powersetCard.1 (at' p).1).2
    unfold weight
    generalize #(p.1.1 ∩ u) = k at lo hi
    split_ifs
    · interval_cases k <;> norm_num
    · exact .inl rfl
  · rw [Fintype.card_coe, card_sigma]
    exact (sum_le_card_nsmul _ _ 3 fun A hA => (mem_powersetCard.1 (mem_filter.1 hA).1).2.le).trans h.2.1
theorem even_four : Even (four.image compl) 1 (5 / 4) 18 := by decide +kernel
theorem even_fano : Even (fano.image compl) (29 / 18) (29 / 18) 84 := by decide +kernel
theorem even_affine : Even (affine.image compl) (7 / 3) (7 / 3) 216 := by decide +kernel
theorem planesRated_of (pieces : OnPieces) : PlanesRated := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _
  · exact plane (r := rows[0]) pieces (List.getElem_mem _) rfl (show Lists.Hides 2 (four.image compl) by unfold Lists.Hides; decide +kernel) check0 (n := 18)
      even_four (R := 1.49) (by decide +kernel) (by norm_num)
  · exact plane (r := rows[1]) pieces (List.getElem_mem _) rfl (show Lists.Hides 2 (fano.image compl) by unfold Lists.Hides; decide +kernel) check1 (n := 84)
      even_fano (R := 1.58) (by decide +kernel) (by norm_num)
  · exact plane (r := rows[2]) pieces (List.getElem_mem _) rfl (show Lists.Hides 2 (affine.image compl) by unfold Lists.Hides; decide +kernel) check2 (n := 216)
      even_affine (R := 1.42) (by decide +kernel) (by norm_num)

end Ml87.Pingo.Rate
