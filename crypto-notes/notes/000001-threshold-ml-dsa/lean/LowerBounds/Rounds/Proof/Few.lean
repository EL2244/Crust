import LowerBounds.Rounds.Proof.Network
/-! The coordinator with several corrupt signers: average over the sets of corrupt hosts. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- Of the subsets of `G` with `f` elements, a share `f / |G|` holds a given element. -/
theorem card_holding {α : Type} [DecidableEq α] (G : Finset α) {g : α} (hg : g ∈ G) (f : ℕ) :
    G.card * ((G.powersetCard (f + 1)).filter (g ∈ ·)).card = (G.powersetCard (f + 1)).card * (f + 1) := by
  have : ((G.powersetCard (f + 1)).filter (g ∈ ·)).card = ((G.erase g).powersetCard f).card := by
    refine card_bij' (fun F _ => F.erase g) (fun F _ => insert g F) ?_ ?_ ?_ ?_
    · intro F hF
      obtain ⟨h1, h2⟩ := mem_filter.1 hF
      obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
      exact mem_powersetCard.2 ⟨erase_subset_erase _ h3, by rw [card_erase_of_mem h2, h4]; rfl⟩
    · intro F hF
      obtain ⟨h3, h4⟩ := mem_powersetCard.1 hF
      have : g ∉ F := fun h => notMem_erase g G (h3 h)
      exact mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hg (h3.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem this, h4]⟩, mem_insert_self _ _⟩
    · intro F hF; exact insert_erase (mem_filter.1 hF).2
    · intro F hF; exact erase_insert fun h => notMem_erase g G ((mem_powersetCard.1 hF).1 h)
  obtain ⟨k, hk⟩ : ∃ k, G.card = k + 1 := ⟨G.card - 1, by have := card_pos.2 ⟨g, hg⟩; omega⟩
  rw [this, card_powersetCard, card_powersetCard, card_erase_of_mem hg, hk, Nat.add_sub_cancel,
    Nat.add_one_mul_choose_eq]

theorem few_corrupt65_proof : FewCorrupt65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N f D K q Q T σ η P B m m' sets μ μ' hinj hD hb hB hf hfn hK0 hKq
    hQ hη hσ hom hbits
  let G : Finset (Fin n) := univ.erase N.coord
  have hGn : G.card = n - 1 := by simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hG : (G.card : ℝ) = n - 1 := by rw [hGn, Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by rw [← hG]; exact_mod_cast (by omega : 0 < G.card)
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  obtain ⟨F₀, hF₀⟩ : sets.Nonempty := powersetCard_nonempty.2 (by change f ≤ G.card; omega)
  let a : Finset (Fin n) → M → ℝ := fun F ν => N.hashes D (· ∈ F) (N.Moves D (N.outside F) T ν) ν
  have hsum : ∀ ν, sets.card * (f * (σ - η) / (n - 1)) ≤ ∑ F ∈ sets, a F ν := fun ν => by
    have h1 := (sub_le_sub (hσ ν) (hom ν)).trans (someone_hashes_proof n Ω Key St Msg M W Y C Z N D q _ _ _
      fun ω R => (hb F₀ hF₀ ω _ R).1)
    calc sets.card * (f * (σ - η) / (n - 1)) = sets.card * f / (n - 1) * (σ - η) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    simp only [a, Network.hashes, pr_eq]
    rw [← avg_mul_left, ← avg_sum]
    refine avg_mono fun x => ?_
    by_cases hx : ∃ w, (N.fmt (N.key x.1)).Lands x.2 (N.sig D ν x.1 x.2) w ∧
        (∀ F ∈ sets, N.Asks D (· ∈ F) ν x.1 x.2 w → N.Moves D (N.outside F) T ν x.1 x.2 w) ∧
        N.Asks D (· ≠ N.coord) ν x.1 x.2 w
    swap
    · rw [ind_neg hx, mul_zero]; exact sum_nonneg fun _ _ => ind_nonneg
    rw [ind_pos hx, mul_one]
    obtain ⟨w, hl, h2, g, hg, hm⟩ := hx
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    have hc : (G.card : ℝ) * (sets.filter (g ∈ ·)).card = sets.card * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_holding G (mem_erase.2 ⟨hg, mem_univ _⟩) k
    calc (sets.card : ℝ) * ((k + 1 : ℕ) : ℝ) / (n - 1) = (sets.filter (g ∈ ·)).card := by
          rw [← hc, hG]; field_simp
      _ = ∑ F ∈ sets, ind (g ∈ F) := by
          rw [card_filter]; push_cast
          exact sum_congr rfl fun F _ => by unfold ind; split_ifs <;> rfl
      _ ≤ _ := sum_le_sum fun F hF => ind_mono fun h => ⟨w, hl, h2 F hF ⟨g, h, hm⟩, g, h, hm⟩
  obtain ⟨F, hF, hbest⟩ : ∃ F ∈ sets, m * (f * (σ - η) / (n - 1)) ≤ ∑ i, a F (μ i) := by
    refine exists_le_of_sum_le ⟨F₀, hF₀⟩ ?_
    rw [sum_const, nsmul_eq_mul, sum_comm]
    calc (sets.card : ℝ) * (m * (f * (σ - η) / (n - 1))) = ∑ _i : Fin m, sets.card * (f * (σ - η) / (n - 1)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ => hsum _
  obtain ⟨Λ, hΛ, hp⟩ := listing_proof n Ω Key St Msg M W Y C Z Cl N D K q (N.outside F) (· ∈ F) T
    (fun j g hj hg => hD j g hj.1 (mem_erase.1 ((mem_powersetCard.1 hF).1 hg)).1 fun e => hj.2 (e ▸ hg)) (hb F hF)
  exact ⟨F, hF, Λ, hΛ, levels_proof.1 Ω _ M W Y C Z Cl _ K q Q Λ T _ μ μ' hinj (fun v => hB v.1) hK0 hKq hQ
    (div_pos (mul_pos hf' (sub_pos.2 hη)) hn') (hbest.trans (sum_le_sum fun i _ => hp _)) hbits⟩

end LowerBounds.Rounds
