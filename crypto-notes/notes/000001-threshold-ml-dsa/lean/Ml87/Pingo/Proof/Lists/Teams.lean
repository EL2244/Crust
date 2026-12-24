import Ml87.Pingo.Statement.Lists
/-! # Teams, counts and seeds -/
namespace Ml87.Pingo.Lists.Proof
open Finset Rime.Turns.Covers Polynomial
variable {N f : ℕ}

theorem free_iff (H : Finset (Finset (Fin N))) (W : Finset (Fin N)) : (∀ U ∈ blocks H, ¬ W ⊆ U) ↔ ∀ h ∈ H, (W ∩ h).Nonempty := by
  simp only [blocks, forall_mem_image, subset_compl_iff_disjoint_right, not_disjoint_iff_nonempty_inter]
theorem length_eq (H : Finset (Finset (Fin N))) (W : Finset (Fin N)) (i : Fin N) :
    length (blocks H) W i = ∑ h ∈ H with i ∈ h, 1 / (#(W ∩ h) : ℚ) ^ 2 := by
  rw [length, blocks, filter_image, sum_image fun _ _ _ _ e => compl_injective e]
  simp only [mem_compl, not_not, sdiff_compl, inf_eq_inter]
theorem mem_workers {B : Finset (Finset (Fin N))} {m : ℚ} {W : Finset (Fin N)} :
    W ∈ workers f B m ↔ #W = f + 1 ∧ (∀ U ∈ B, ¬ W ⊆ U) ∧ ∀ i ∈ W, length B W i ≤ m := by
  simp only [workers, mem_filter, mem_powersetCard_univ]
theorem card_parts {ι : Type} [Fintype ι] [DecidableEq ι] {part : ι → Finset (Fin N)} (d : ∀ u v, u ≠ v → Disjoint (part u) (part v)) (W : Finset (Fin N)) :
    #(W ∩ univ.biUnion part) = ∑ u, #(W ∩ part u) := by
  rw [inter_biUnion, card_biUnion fun u _ v _ e => (d u v e).mono inter_subset_right inter_subset_right]
theorem ones {ι : Type} [Fintype ι] {x : ι → ℕ} (h : ∀ u, 1 ≤ x u) (s : ∑ u, x u ≤ Fintype.card ι) (u : ι) : x u = 1 :=
  ((sum_eq_sum_iff_of_le fun u _ => h u).1 (le_antisymm (sum_le_sum fun u _ => h u) (by simpa using s)) u (mem_univ u)).symm
section
variable {g : ℕ} {team : Fin (f + 1) → Finset (Fin N)}
theorem TeamsPass.card (h : TeamsPass g team) (W : Finset (Fin N)) : #W = ∑ u, #(W ∩ team u) := by
  rw [← card_parts h.1, show univ.biUnion team = univ from eq_univ_of_forall fun i => by simpa using h.2.2 i, inter_univ]
theorem teams : Teams := by
  intro N f g team h H
  have card := TeamsPass.card h
  obtain ⟨d, s, c⟩ := h
  have meet (W) : (∀ U ∈ blocks H, ¬ W ⊆ U) ↔ ∀ u, 1 ≤ #(W ∩ team u) := by simp only [free_iff, H, forall_mem_image, mem_univ, forall_const, one_le_card]
  have one (W) (w : #W = f + 1) (m : ∀ U ∈ blocks H, ¬ W ⊆ U) := ones ((meet W).1 m) (by rw [← card, w, Fintype.card_fin])
  have all (W) : W ∈ workers f (blocks H) 1 ↔ ∀ u, #(W ∩ team u) = 1 := by
    refine mem_workers.trans ⟨fun w => one W w.1 w.2.1, fun w => ⟨by simp [card W, w], (meet W).2 fun u => (w u).ge, fun i _ => ?_⟩⟩
    obtain ⟨u, hu⟩ := c i
    rw [length_eq, show {h ∈ H | i ∈ h} = {team u} from eq_singleton_iff_unique_mem.2 ⟨by simp [H, hu], fun x hx => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
      by_contra n
      exact disjoint_left.1 (d v u fun e => n (e ▸ rfl)) (mem_filter.1 hx).2 hu⟩, sum_singleton, w u]
    simp
  refine ⟨fun C hC => ?_, all, fun W w m => (all W).2 (one W w m), ?_, fun S hS m => ?_⟩
  · by_contra! n
    have := sum_le_sum fun u (_ : u ∈ univ) => one_le_card.2 (inter_comm (team u) C ▸ not_disjoint_iff_nonempty_inter.1 (n _ (mem_image_of_mem _ (mem_univ u))))
    rw [← card] at this; simp at this; omega
  · choose x hx using fun u => one_le_card.1 (s u).1
    refine ⟨univ.image x, (all _).2 fun u => card_eq_one.2 ⟨x u, eq_singleton_iff_unique_mem.2 ⟨by simp [hx], fun y hy => ?_⟩⟩⟩
    obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_inter.1 hy).1
    by_contra n
    exact disjoint_left.1 (d v u fun e => n (e ▸ rfl)) (hx v) (mem_inter.1 hy).2
  · obtain ⟨u, hu⟩ : ∃ u, #(S ∩ team u) = 1 := by
      by_contra! n
      have := sum_le_sum fun u (_ : u ∈ univ) => show 2 ≤ #(S ∩ team u) by have := one_le_card.2 (m u); have := n u; omega
      rw [← card] at this; simp at this; omega
    obtain ⟨i, hi⟩ := card_eq_one.1 hu
    refine ⟨i, fun W w sub => ?_⟩
    obtain ⟨j, hj⟩ := one_le_card.1 ((all W).1 w u).ge
    exact mem_singleton.1 (hi ▸ inter_subset_inter_right sub hj) ▸ (mem_inter.1 hj).1
/-- The sets that meet each team, counted by size. -/
theorem meeting_eq (h : TeamsPass g team) (T : ℕ) : (meeting T team : ℤ) = (∏ u, ((1 + X) ^ #(team u) - 1 : ℤ[X])).coeff T := by
  have one (s : Finset (Fin N)) : ((1 + X) ^ #s - 1 : ℤ[X]) = ∑ t ∈ s.powerset.erase ∅, X ^ #t := by
    rw [add_comm, ← sum_pow_mul_eq_add_pow, ← add_sum_erase _ _ (empty_mem_powerset s)]; simp
  have e : ∑ x ∈ Fintype.piFinset fun u => (team u).powerset.erase ∅, ∏ u, (X : ℤ[X]) ^ #(x u) =
      ∑ S : Finset (Fin N) with ∀ u, (S ∩ team u).Nonempty, X ^ #S := by
    have back {x : Fin (f + 1) → Finset (Fin N)} (hx : ∀ u, x u ⊆ team u) (u) : univ.biUnion x ∩ team u = x u := by
      ext i
      simp only [mem_inter, mem_biUnion, mem_univ, true_and]
      refine ⟨fun ⟨⟨v, a⟩, b⟩ => ?_, fun a => ⟨⟨u, a⟩, hx u a⟩⟩
      by_contra n
      exact disjoint_left.1 (h.1 v u fun e => n (e ▸ a)) (hx v a) b
    refine sum_bij' (fun x _ => univ.biUnion x) (fun S _ u => S ∩ team u) (fun x hx => ?_) (fun S hS => ?_) (fun x hx => ?_) (fun S _ => ?_) fun x hx => ?_
    all_goals try simp only [Fintype.mem_piFinset, mem_erase, mem_powerset, mem_filter, mem_univ, true_and, ← nonempty_iff_ne_empty] at *
    · exact fun u => (back (fun u => (hx u).2) u).symm ▸ (hx u).1
    · exact fun u => ⟨hS u, inter_subset_right⟩
    · exact funext (back fun u => (hx u).2)
    · ext i; simpa using fun _ => h.2.2 i
    · rw [prod_pow_eq_pow_sum, TeamsPass.card h]; simp only [back fun u => (hx u).2]
  simp only [one]
  rw [prod_univ_sum, e, finsetSum_coeff, meeting]
  simp only [coeff_X_pow, sum_boole, filter_filter, powersetCard_eq_filter, powerset_univ, and_comm, eq_comm]
end
theorem counts : Counts := by
  refine ⟨fun g team h s => ⟨?_, by decide +kernel⟩, fun g team h s => ⟨?_, by decide +kernel⟩⟩
  · have e (Y : ℤ[X]) : ∏ u : Fin 9, (Y ^ (if u.val < 7 then 3 else 2) - 1) = Y ^ 25 - 2 * Y ^ 23 - 7 * Y ^ 22 + Y ^ 21 + 14 * Y ^ 20 + 21 * Y ^ 19 - 7 * Y ^ 18 - 42 * Y ^ 17 - 35 * Y ^ 16 + 21 * Y ^ 15 + 70 * Y ^ 14 + 35 * Y ^ 13 - 35 * Y ^ 12 - 70 * Y ^ 11 - 21 * Y ^ 10 + 35 * Y ^ 9 + 42 * Y ^ 8 + 7 * Y ^ 7 - 21 * Y ^ 6 - 14 * Y ^ 5 - Y ^ 4 + 7 * Y ^ 3 + 2 * Y ^ 2 - 1 := by
      simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num; ring
    have := meeting_eq h 17
    simp only [s, e, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_one_add_X_pow, coeff_one] at this
    exact Int.natCast_inj.1 (this.trans (by decide +kernel : _ = ((720711 : ℕ) : ℤ)))
  · have e (Y : ℤ[X]) : ∏ _u : Fin 9, (Y ^ 3 - 1) = Y ^ 27 - 9 * Y ^ 24 + 36 * Y ^ 21 - 84 * Y ^ 18 + 126 * Y ^ 15 - 126 * Y ^ 12 + 84 * Y ^ 9 - 36 * Y ^ 6 + 9 * Y ^ 3 - 1 := by
      simp only [prod_const, card_univ, Fintype.card_fin]; ring
    have := meeting_eq h 17
    simp only [s, e, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_one_add_X_pow, coeff_one] at this
    exact Int.natCast_inj.1 (this.trans (by decide +kernel : _ = ((5535297 : ℕ) : ℤ)))
theorem read_eq (g : ℕ) (G : Finset (Fin N)) : read g G = powersetCard (N - g) Gᶜ := by
  ext U; simp only [read, mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_right, and_comm]
theorem seeds : Seeds := by
  intro N g hg
  have c (G : Finset (Fin N)) : #Gᶜ = N - #G := by rw [card_compl, Fintype.card_fin]
  refine ⟨fun G X _ G1 => ⟨fun h => ?_, fun h U hU => ?_⟩, fun G => ⟨fun e => ?_, fun l => ?_⟩, fun i g1 => ?_⟩
  · by_contra! n
    obtain ⟨U, a, b, e⟩ := exists_subsuperset_card_eq (subset_compl_iff_disjoint_right.2 (disjoint_iff_inter_eq_empty.2 n.1)) n.2
      (show N - g ≤ #Gᶜ by rw [c]; omega)
    obtain ⟨i, x, y⟩ := h U (read_eq g G ▸ mem_powersetCard.2 ⟨b, e⟩)
    exact y (a x)
  · obtain ⟨a, b⟩ := mem_powersetCard.1 (read_eq g G ▸ hU)
    rcases h with ⟨i, hi⟩ | h
    · exact ⟨i, (mem_inter.1 hi).1, fun x => mem_compl.1 (a x) (mem_inter.1 hi).2⟩
    · exact exists_mem_notMem_of_card_lt_card (b ▸ h)
  · rw [read_eq, ← e, ← c, powersetCard_self]
  · have := card_le_univ G
    rw [Fintype.card_fin] at this
    rw [read_eq, powersetCard_eq_empty, c]; omega
  · rw [read_eq, read_eq, card_powersetCard, card_powersetCard, c, card_singleton]
    exact Nat.choose_symm_of_eq_add (by omega)
end Ml87.Pingo.Lists.Proof
