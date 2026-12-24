import LowerBounds.Rounds.Statement.Voters
import LowerBounds.Rounds.Proof.Network
/-! `f + 1` voters hash the point. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

theorem voters_proof : Voters := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N D q f E μ S hf hq
  have : Inhabited St := ⟨N.init (Classical.arbitrary Ω) N.coord⟩
  -- For each set, the omitted query bounds the chance that no voter of S outside it queries the point.
  have each : ∀ U ∈ S.powersetCard f, pr (fun x : Ω × (W → Y) => ∃ w, (N.fmt (N.key x.1)).Lands x.2
      ((N.session μ (N.Useful D) (N.init x.1) D).run x.2) w ∧
        ∀ l, (l ∈ S ∧ l ∉ U) → (w, l) ∉ (N.session μ (N.Useful D) (N.init x.1) D).tr x.2) ≤
      N.omitted D (fun h => h ∈ S ∧ h ∉ U) q μ := by
    intro U _
    simp only [Network.omitted, pr_eq, avg_prod (α := Ω)]
    rw [← avg_sum]
    refine avg_mono fun ω => ?_
    have om := omitted_query_proof (Fin n) W Y C Z (N.fmt (N.key ω)) (fun h => h ∈ S ∧ h ∉ U)
      (N.session μ (N.Useful D) (N.init ω) D) q fun R => List.countP_le_length.trans (hq ω R)
    simpa only [pr_eq] using om
  refine le_trans ?_ (sum_le_sum each)
  simp only [pr_eq]
  rw [← avg_sum]
  refine avg_mono fun x => ?_
  by_cases hs : ∃ w, (N.fmt (N.key x.1)).Lands x.2 ((N.session μ (fun _ _ => True) (N.init x.1) D).run x.2) w ∧
      E x.1 w ∧ #{g ∈ S | (w, g) ∈ (N.session μ (N.Useful D) (N.init x.1) D).tr x.2} ≤ f
  · rw [ind_pos hs]
    obtain ⟨w, h1, -, h3⟩ := hs
    have c1 := (light_cone_proof n Ω Key St Msg M W Y C Z N D (fun _ => False) N.coord μ (N.init x.1) x.2).1
    obtain ⟨U, hQC, hCS, hCc⟩ := Finset.exists_subsuperset_card_eq (filter_subset _ S) h3 hf
    have hC : U ∈ S.powersetCard f := mem_powersetCard.2 ⟨hCS, hCc⟩
    have one : ind (∃ w, (N.fmt (N.key x.1)).Lands x.2 ((N.session μ (N.Useful D) (N.init x.1) D).run x.2) w ∧
        ∀ l, (l ∈ S ∧ l ∉ U) → (w, l) ∉ (N.session μ (N.Useful D) (N.init x.1) D).tr x.2) = 1 := by
      refine ind_pos ⟨w, c1 ▸ h1, fun l hl hm => hl.2 (hQC (mem_filter.2 ⟨hl.1, hm⟩))⟩
    rw [← one]
    exact single_le_sum (f := fun U => ind (∃ w, (N.fmt (N.key x.1)).Lands x.2
      ((N.session μ (N.Useful D) (N.init x.1) D).run x.2) w ∧
        ∀ l, (l ∈ S ∧ l ∉ U) → (w, l) ∉ (N.session μ (N.Useful D) (N.init x.1) D).tr x.2))
      (fun _ _ => ind_nonneg) hC
  · rw [ind_neg hs]
    exact sum_nonneg fun _ _ => ind_nonneg

theorem one_escapes_proof : OneEscapes := by
  intro α _ S H f hS hH
  rw [Finset.card_le_one]
  intro C1 h1 C2 h2
  obtain ⟨h1a, h1b⟩ := mem_filter.1 h1
  obtain ⟨h2a, h2b⟩ := mem_filter.1 h2
  obtain ⟨h1s, h1c⟩ := mem_powersetCard.1 h1a
  obtain ⟨h2s, h2c⟩ := mem_powersetCard.1 h2a
  -- Both lie in S \ H, which has at most f elements.
  have hsd : (S \ H).card ≤ f := by
    have := card_sdiff_add_card_inter S H
    omega
  have s1 : C1 ⊆ S \ H := fun a ha => mem_sdiff.2 ⟨h1s ha, disjoint_left.1 h1b ha⟩
  have s2 : C2 ⊆ S \ H := fun a ha => mem_sdiff.2 ⟨h2s ha, disjoint_left.1 h2b ha⟩
  have e1 := eq_of_subset_of_card_le s1 (by omega)
  have e2 := eq_of_subset_of_card_le s2 (by omega)
  rw [e1, e2]

end LowerBounds.Rounds
