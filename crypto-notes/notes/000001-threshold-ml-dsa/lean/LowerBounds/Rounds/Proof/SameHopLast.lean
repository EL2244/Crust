import LowerBounds.Rounds.Statement.SameHopLast
import LowerBounds.Rounds.Proof.SameHop
/-! Silence at the last votes alone: the owners of the point answer before they can know who falls silent. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)
  (own : Key → W → Finset (Fin n)) (f : ℕ) (μ : M) (ω : Ω) (R : W → Y) [Fintype W]

/-- A full certificate whose owners avoid the set silent from tick 2 lies at a point that all its owners but the
assembler query in the run with nobody silent. -/
theorem full_last {B₁ : Finset (Fin n)} {a : Fin n} {w : W} (hF : N.Forms own f μ ∅ B₁ ω R a w)
    (hd : Disjoint (own (N.key ω) w) B₁) (hq : ∀ h ∈ own (N.key ω) w, h ≠ a → (w, h) ∈ (N.hop μ ω ∅ B₁ a).tr R) :
    w ∈ N.late own f μ ω R ∅ := by
  have big := hF.2.2.2
  simp only [hop, Tree.tr_map, mem_tr] at hq
  have two : ∀ h ∈ own (N.key ω) w, h ≠ a → w ∈ N.pts μ ω R ∅ h := fun h hh hne => by
    obtain ⟨r, -, hm⟩ := hq h hh hne
    have h1 := (N.asks_acts μ R hm).1
    have hr : r ≤ 2 := h1.2.resolve_right hne
    have hB : h ∉ B₁ := disjoint_left.1 hd hh
    refine mem_filter.2 ⟨mem_univ _, (N.mem_tr μ R 3).2 ⟨r, by omega,
      N.asks_mono μ R _ (fun r' hr' h' => ?_) (by simp [Speaks]) hm⟩⟩
    have : ¬2 ≤ r' := by omega
    have : r' ≤ 2 := by omega
    simp [Speaks, *]
  refine mem_filter.2 ⟨mem_univ _, big, disjoint_empty_right _, ?_⟩
  have : ((own (N.key ω) w).erase a).card ≤ ((∅ : Finset (Fin n))ᶜ.filter fun h => w ∈ N.pts μ ω R ∅ h).card :=
    card_le_card fun h hh => mem_filter.2 ⟨by simp, two h (mem_of_mem_erase hh) (ne_of_mem_erase hh)⟩
  have := pred_card_le_card_erase (s := own (N.key ω) w) (a := a)
  omega
end Network

theorem every_silent_proof : EverySilent := by
  intro n Ω Key St Msg M W Y C Z _ N own f j K μ ω R hK hall
  have := N.count_late own f μ ω R hK ∅ j
  rw [filter_true_of_mem fun B₁ h₁ => by
      obtain ⟨a, w, hF, hd, hq⟩ := hall B₁ (by simpa using h₁)
      exact ⟨w, N.full_last own f μ ω R hF hd hq, hd⟩,
    card_powersetCard, card_compl, card_empty, Fintype.card_fin, Nat.sub_zero, Nat.sub_zero] at this
  simpa [compl_empty] using this

theorem same_hop_last_proof : SameHopLast := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N own f j K q μ η ε hj hf hK hq hη0 hη hε
  have c0 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have c2 : (0 : ℝ) < (n - f - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - f - 1)
  -- Outside the bypass events the certificate is full.
  have one : ∀ B₁, pr (fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w) ≤
      avg (fun x : Ω × (W → Y) => ind (N.Full own f μ x.1 x.2 ∅ B₁)) + n ^ 2 * η := fun B₁ => by
    let E : Fin n → Fin n → Ω × (W → Y) → Prop := fun a h x => a ≠ h ∧ ∃ w,
      ((N.fmt (N.key x.1)).owned (own (N.key x.1)) h).Lands x.2 ((N.hop μ x.1 ∅ B₁ a).run x.2) w ∧
        ∀ l, l = h → (w, l) ∉ (N.hop μ x.1 ∅ B₁ a).tr x.2
    have hE : ∀ a h, pr (E a h) ≤ η := fun a h => by
      by_cases hne : a ≠ h
      swap
      · rw [pr_eq]; exact avg_le fun x => (ind_neg fun e => hne e.1).trans_le hη0
      refine le_trans ?_ (hη ∅ B₁ a h hne)
      simp only [Network.bypass, pr_eq, avg_prod (α := Ω)]
      rw [← avg_sum]
      refine avg_mono fun ω => ?_
      have om := omitted_query_proof (Fin n) W Y C Z ((N.fmt (N.key ω)).owned (own (N.key ω)) h) (· = h)
        (N.hop μ ω ∅ B₁ a) q fun R => List.countP_le_length.trans (hq ω R ∅ B₁ a)
      simp only [pr_eq] at om
      exact (avg_mono fun R => ind_mono fun e => e.2).trans om
    calc _ ≤ avg fun x : Ω × (W → Y) => ind (N.Full own f μ x.1 x.2 ∅ B₁) + ind (∃ a ∈ univ, ∃ h ∈ univ, E a h x) := by
          rw [pr_eq]
          refine avg_mono fun x => ind_le_add ?_
          rintro ⟨a, w, hF⟩ hn
          refine ⟨a, w, hF, fun h hh hne => ?_⟩
          by_contra hm
          obtain ⟨z, h1, h2⟩ := hF.2.2.1
          exact hn ⟨a, mem_univ _, h, mem_univ _, hne.symm, w, ⟨z, h1, by simp [Format.owned, h2, hh]⟩,
            fun l hl => hl ▸ hm⟩
      _ ≤ _ := by
          rw [avg_add, ← pr_eq (fun x => ∃ a ∈ univ, ∃ h ∈ univ, E a h x)]
          refine add_le_add le_rfl ((pr_exists_le _ _).trans ?_)
          calc _ ≤ ∑ _a : Fin n, ∑ _h : Fin n, η :=
                sum_le_sum fun a _ => (pr_exists_le _ _).trans (sum_le_sum fun h _ => hE a h)
            _ = _ := by simp; ring
  -- A full certificate either has a silent owner, or lies at a point of the set fixed with nobody silent.
  have split : ∀ B₁ (x : Ω × (W → Y)), ind (N.Full own f μ x.1 x.2 ∅ B₁) ≤
      ind (∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w ∧ ¬Disjoint (own (N.key x.1) w) B₁) +
        ind (∃ w ∈ N.late own f μ x.1 x.2 ∅, Disjoint (own (N.key x.1) w) B₁) := fun B₁ x =>
    ind_le_add fun ⟨a, w, hF, hq⟩ hn => by
      by_cases hd : Disjoint (own (N.key x.1) w) B₁
      · exact absurd ⟨w, N.full_last own f μ x.1 x.2 hF hd hq, hd⟩ hn
      · exact ⟨a, w, hF, hd⟩
  have pt : ∀ x : Ω × (W → Y), ∑ B₁ ∈ powersetCard j (univ : Finset (Fin n)),
      ind (∃ w ∈ N.late own f μ x.1 x.2 ∅, Disjoint (own (N.key x.1) w) B₁) ≤
        n * K * f.choose j / (n - f - 1 : ℕ) := fun x => by
    rw [sum_ind_card, le_div_iff₀ c2]
    have := N.count_late own f μ x.1 x.2 hK ∅ j
    simp only [compl_empty, card_empty, Nat.sub_zero] at this
    rw [mul_comm]
    have h2 := (Nat.cast_le (α := ℝ)).2 this
    push_cast at h2
    convert h2 using 3 <;> first | rfl | (congr 1; ext; simp)
  rw [div_le_iff₀ c0]
  calc _ ≤ ∑ B₁ ∈ powersetCard j (univ : Finset (Fin n)), (pr (fun x : Ω × (W → Y) =>
        ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w ∧ ¬Disjoint (own (N.key x.1) w) B₁) +
        avg (fun x : Ω × (W → Y) => ind (∃ w ∈ N.late own f μ x.1 x.2 ∅, Disjoint (own (N.key x.1) w) B₁)) +
          n ^ 2 * η) := by
        refine sum_le_sum fun B₁ _ => (one B₁).trans (add_le_add ?_ le_rfl)
        rw [pr_eq, ← avg_add]
        exact avg_mono fun x => split B₁ x
    _ ≤ ∑ _B₁ ∈ powersetCard j (univ : Finset (Fin n)), (ε + n ^ 2 * η) +
        n * K * f.choose j / (n - f - 1 : ℕ) := by
        simp only [sum_add_distrib]
        rw [add_right_comm]
        refine add_le_add (add_le_add (sum_le_sum fun B₁ hB => hε B₁ hB) le_rfl) ?_
        rw [← avg_sum]
        exact avg_le fun x => pt x
    _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold lastRate
        field_simp
        ring

end LowerBounds.Rounds
