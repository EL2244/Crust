import Ml87.Pingo.Rate.Proof.Packs1
import Ml87.Pingo.Rate.Proof.Packs2
import Ml87.Pingo.Proof.Lists.Teams
import Ml87.Pingo.Proof.Lists.Turns
/-! # Teams, and pairs with a triangle -/
noncomputable section
namespace Ml87.Pingo.Rate
open Finset _root_.Pingo Common Common.Spectrum Coin

theorem apart_of {N : ℕ} {H : Finset (Finset (Fin N))} {A : Finset (Fin N)} (h : ∀ u ∈ H, (A ∩ u).Nonempty) : ∀ U ∈ Lists.blocks H, ¬ A ⊆ U := by
  intro U hU sub
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hU
  obtain ⟨i, hi⟩ := h u hu
  exact mem_compl.1 (sub (mem_inter.1 hi).1) (mem_inter.1 hi).2
theorem team (pieces : OnPieces) {r : Row × ℕ} (row : r ∈ rows) (count : r.1.active = r.1.f + 1) (f8 : r.1.f = 8) {c : Pack} (hc : c.check r = true)
    (lo : c.lo = 1 ∧ c.hi = 1) (hR : 1 ≤ (1 - (9 : ℕ) * c.total) * 1.57) (g : ℕ) (team : Fin (r.1.f + 1) → Finset (Fin r.1.N)) (ok : Lists.TeamsPass g team) :
    ListRated r (univ.image team) 1.57 := by
  intro _
  obtain ⟨hides, iff, all, -⟩ := Lists.Proof.teams _ _ g team ok
  refine listRated_of pieces row hides (list_rate row hc (J := Fin (r.1.f + 1)) (fun j u => if u = team j then 1 else 0)
    (card_image_le.trans (by simp [f8])) (fun j => ?_) (fun j u _ => by split_ifs <;> simp) (fun A hA meet i hi => ?_) (n := 9) (by simp [f8]) (R := 1.57) ⟨by norm_num, hR⟩ (by norm_num))
  · simp [lo.1, lo.2]
  · obtain ⟨j, hj⟩ := ok.2.2 i
    refine ⟨j, fun u hu => ?_⟩
    obtain ⟨k, -, rfl⟩ := mem_image.1 hu
    have one := (iff A).1 (all A (hA.trans count) (apart_of meet)) k
    by_cases e : team k = team j
    · rw [if_pos e, if_pos (e ▸ hj), one]; norm_num
    · rw [if_neg e, if_neg fun hk => disjoint_left.1 (ok.1 k j fun c => e (c ▸ rfl)) hk hj]
theorem teamsRated_of (pieces : OnPieces) : TeamsRated := by
  simp only [TeamsRated, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨@team pieces _ (List.getElem_mem _) rfl rfl _ check8 ⟨rfl, rfl⟩ (by decide +kernel), @team pieces _ (List.getElem_mem _) rfl rfl _ check9 ⟨rfl, rfl⟩ (by decide +kernel),
    @team pieces _ (List.getElem_mem _) rfl rfl _ check10 ⟨rfl, rfl⟩ (by decide +kernel)⟩

theorem pairs (pieces : OnPieces) {r : Row × ℕ} (row : r ∈ rows) (count : r.1.active = r.1.f + 1) (f1 : 1 ≤ r.1.f ∧ r.1.f ≤ 8) {c : Pack} (hc : c.check r = true)
    (lo : c.lo = 1 ∧ c.hi = 5 / 4) (hR : 1 ≤ (1 - (r.1.f - 1 + 6 : ℕ) * c.total) * 1.6) (pair : Fin (r.1.f - 1) → Finset (Fin r.1.N)) (tri : Finset (Fin r.1.N))
    (ok : Lists.PairsPass pair tri) : ListRated r (Lists.sides pair tri) 1.6 := by
  intro _
  obtain ⟨-, hides, iff, all, -⟩ := Lists.Proof.pairs _ _ pair tri f1.1 ok
  obtain ⟨two, three, apart, away, cover⟩ := ok
  have side {u} (hu : u ∈ Lists.sides pair tri) {i} (hi : i ∈ tri) (h : i ∈ u) : u ⊆ tri ∧ #u = 2 := (mem_union.1 hu).elim
    (fun hu => by obtain ⟨k, -, rfl⟩ := mem_image.1 hu; exact absurd hi (disjoint_left.1 (away k) h)) mem_powersetCard.1
  refine listRated_of pieces row hides (list_rate row hc (J := Fin (r.1.f - 1) ⊕ tri.offDiag)
    (Sum.elim (fun j u => if u = pair j then 1 else 0) fun p u => if p.1.1 ∈ u then if p.1.2 ∈ u then 1 / 2 else 1 else 0)
    ((card_union_le ..).trans ((add_le_add card_image_le (card_powersetCard ..).le).trans (by rw [three]; simp; omega))) (fun j => ?_)
    (fun j u _ => by cases j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp) (fun A hA meet i hi => ?_) (n := r.1.f - 1 + 6)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, offDiag_card, three]) (R := 1.6) ⟨by norm_num, hR⟩ (by norm_num))
  · rw [lo.1, lo.2]
    rcases j with j | ⟨⟨i, j⟩, hp⟩
    · have : pair j ∈ Lists.sides pair tri := mem_union_left _ (mem_image_of_mem _ (mem_univ j))
      simp [this]; norm_num
    · obtain ⟨hi, hj, ne⟩ := mem_offDiag.1 hp
      obtain ⟨k, hk⟩ := card_eq_one.1 (show #((tri.erase i).erase j) = 1 by rw [card_erase_of_mem (mem_erase.2 ⟨ne.symm, hj⟩), card_erase_of_mem hi, three])
      have k0 : k ∈ (tri.erase i).erase j := hk ▸ mem_singleton_self k
      obtain ⟨kj, k1⟩ := mem_erase.1 k0
      obtain ⟨ki, kt⟩ := mem_erase.1 k1
      have e : {u ∈ Lists.sides pair tri | i ∈ u} = {{i, j}, {i, k}} := by
        ext u
        simp only [mem_filter, mem_insert, mem_singleton]
        refine ⟨fun ⟨hu, h⟩ => ?_, ?_⟩
        · obtain ⟨sub, c2⟩ := side hu hi h
          obtain ⟨l, hl⟩ := card_eq_one.1 (show #(u.erase i) = 1 by rw [card_erase_of_mem h, c2])
          have l0 : l ∈ u.erase i := hl ▸ mem_singleton_self l
          rw [← insert_erase h, hl]
          by_cases c : l = j
          · exact .inl (c ▸ rfl)
          · have m : l ∈ (tri.erase i).erase j := mem_erase.2 ⟨c, mem_erase.2 ⟨(mem_erase.1 l0).1, sub (mem_erase.1 l0).2⟩⟩
            rw [hk, mem_singleton] at m
            exact .inr (m ▸ rfl)
        · rintro (rfl | rfl) <;> refine ⟨mem_union_right _ (mem_powersetCard.2 ⟨?_, card_pair ?_⟩), mem_insert_self ..⟩
          exacts [insert_subset hi (singleton_subset_iff.2 hj), ne, insert_subset hi (singleton_subset_iff.2 kt), ki.symm]
      have d : ({i, j} : Finset _) ≠ {i, k} := fun c => by
        have : j ∈ ({i, k} : Finset _) := c ▸ mem_insert_of_mem (mem_singleton_self j)
        simp [ne.symm, kj.symm] at this
      have s : ∑ u ∈ Lists.sides pair tri, (if i ∈ u then if j ∈ u then 1 / 2 else 1 else 0 : ℚ) ^ 2 = 5 / 4 := by
        simp only [ite_pow, zero_pow two_ne_zero]
        rw [← sum_filter, e, sum_pair d]
        simp [ne.symm, kj.symm]; norm_num
      exact ⟨le_of_le_of_eq (by norm_num) s.symm, s.le⟩
  · obtain ⟨one, both⟩ := (iff A).1 (all A (hA.trans count) (apart_of meet))
    rcases cover i with ht | ⟨j, hj⟩
    · obtain ⟨l, hl⟩ := card_eq_one.1 (show #((A ∩ tri).erase i) = 1 by rw [card_erase_of_mem (mem_inter.2 ⟨hi, ht⟩), both])
      have l0 : l ∈ (A ∩ tri).erase i := hl ▸ mem_singleton_self l
      have li := (mem_erase.1 l0).1
      refine ⟨.inr ⟨(i, l), mem_offDiag.2 ⟨ht, (mem_inter.1 (mem_erase.1 l0).2).2, li.symm⟩⟩, fun u hu => ?_⟩
      simp only [Sum.elim_inr]
      split_ifs with h h'
      · rw [show A ∩ u = {i, l} by rw [← inter_eq_right.2 (side hu ht h).1, ← inter_assoc, ← insert_erase (mem_inter.2 ⟨hi, ht⟩), hl,
          inter_eq_left.2 (insert_subset h (singleton_subset_iff.2 h'))], card_pair li.symm]; norm_num
      · rw [show A ∩ u = {i} by rw [← inter_eq_right.2 (side hu ht h).1, ← inter_assoc, ← insert_erase (mem_inter.2 ⟨hi, ht⟩), hl,
          insert_inter_of_mem h, singleton_inter_of_notMem h']; rfl, card_singleton]; norm_num
      · rfl
    · refine ⟨.inl j, fun u hu => ?_⟩
      simp only [Sum.elim_inl]
      by_cases e : u = pair j
      · rw [if_pos e, e, if_pos hj, one]; norm_num
      · rw [if_neg e, if_neg fun h => (mem_union.1 hu).elim (fun hu => ?_) fun hu => disjoint_left.1 (away j) hj ((mem_powersetCard.1 hu).1 h)]
        obtain ⟨k, -, rfl⟩ := mem_image.1 hu
        exact disjoint_left.1 (apart k j fun c => e (c ▸ rfl)) h hj
theorem pairsRated_of (pieces : OnPieces) : PairsRated := by
  simp only [PairsRated, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨@pairs pieces _ (List.getElem_mem _) rfl (by decide) _ check5 ⟨rfl, rfl⟩ (by decide +kernel), @pairs pieces _ (List.getElem_mem _) rfl (by decide) _ check6 ⟨rfl, rfl⟩ (by decide +kernel),
    @pairs pieces _ (List.getElem_mem _) rfl (by decide) _ check7 ⟨rfl, rfl⟩ (by decide +kernel)⟩
end Ml87.Pingo.Rate
