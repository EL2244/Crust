import LowerBounds.Rounds.Proof.SameHopErrors
/-! The counts of Corollary 17 with their errors: a union over the silent sets, a cover, and the busiest party. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- If each of the events `G i` fails with chance at most `δ`, what they give together fails with at most the sum. -/
theorem all_hold {α ι : Type} [Fintype α] [Nonempty α] (I : Finset ι) (G : ι → α → Prop) (P : α → Prop) (δ : ℝ)
    (hG : ∀ i ∈ I, 1 - δ ≤ pr (G i)) (hP : ∀ x, (∀ i ∈ I, G i x) → P x) : 1 - I.card * δ ≤ pr P := by
  have compl : ∀ E : α → Prop, pr (fun x => ¬E x) = 1 - pr E := fun E => by
    rw [pr_eq, pr_eq]; simp_rw [ind_not]; rw [avg_sub, avg_const]
  have h1 : pr (fun x => ¬P x) ≤ ∑ i ∈ I, pr fun x => ¬G i x := by
    refine le_trans (pr_mono fun x hx => ?_) (pr_exists_le I _)
    by_contra hn
    exact hx (hP x fun i hi => by_contra fun h => hn ⟨i, hi, h⟩)
  have h2 : ∑ i ∈ I, pr (fun x => ¬G i x) ≤ I.card * δ :=
    (sum_le_sum (g := fun _ => δ) fun i hi => by rw [compl]; linarith [hG i hi]).trans (by rw [sum_const, nsmul_eq_mul])
  rw [compl] at h1
  linarith

/-- If each point of `X` lies in the load of `k` parties of `T`, some party of `T` carries a share `k/|T|` of `X`. -/
theorem busiest {α W : Type} (T : Finset α) (hT : T.Nonempty) (X : Finset W) (load : α → Finset W) (k : ℕ)
    (h : ∀ w ∈ X, k ≤ (T.filter fun a => w ∈ load a).card) : ∃ a ∈ T, k * X.card ≤ T.card * (load a).card := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image T (fun a => (load a).card) hT
  refine ⟨a, ha, ?_⟩
  rw [mul_comm]
  exact card_mul_le_card_mul (s := X) (t := T) (fun w a => w ∈ load a) h fun b hb =>
    (card_le_card fun w hw => (mem_filter.1 hw).2).trans (hmax b hb)

/-- Owner sets that leave at most `k` elements of `U`, one of which avoids each `j`-set of `U`, are many. -/
theorem cover_count {α W : Type} [DecidableEq α] (U : Finset α) (X : Finset W) (own : W → Finset α) (j k : ℕ)
    (h : ∀ w ∈ X, (U \ own w).card ≤ k) (hc : ∀ B ∈ powersetCard j U, ∃ w ∈ X, Disjoint (own w) B) :
    schonheim U.card k j ≤ X.card := by
  refine (schonheim_proof α j U k (X.image fun w => U \ own w) (fun B hB => ?_) fun S hS => ?_).trans card_image_le
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hB
    exact ⟨sdiff_subset, h w hw⟩
  · obtain ⟨w, hw, hd⟩ := hc S hS
    exact ⟨_, mem_image.2 ⟨w, hw, rfl⟩, subset_sdiff.2 ⟨(mem_powersetCard.1 hS).1, hd.symm⟩⟩

theorem every_silent_chance_proof : EverySilentChance := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N own f j q μ η εb εc hq hη0 hη hε hc
  have := all_hold (powersetCard j (univ : Finset (Fin n)))
    (fun B₁ (x : Ω × (W → Y)) => ∃ w ∈ N.ready own f μ x.1 x.2, Disjoint (own (N.key x.1) w) B₁)
    (fun x => schonheim n f j ≤ (N.ready own f μ x.1 x.2).card ∧
      ∃ h, (n - f - 1) * schonheim n f j ≤ n * (N.answered μ x.1 x.2 ∅ 3 h).card) (εc + j * εb + n ^ 2 * η)
    (fun B₁ hB => by
      have := (hc B₁ hB).trans (N.forms_le own f μ hq hη0 hη (mem_powersetCard.1 hB).2
        (silent_owner_proof n Ω Key St Msg M W Y C Z N own f μ B₁) (hε B₁ hB))
      linarith)
    fun x hall => by
      have cover := cover_count univ (N.ready own f μ x.1 x.2) (own (N.key x.1)) j f (fun w hw => by
        have := (mem_filter.1 hw).2.1
        rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]; omega) hall
      obtain ⟨h, -, hh⟩ := busiest univ ⟨N.coord, mem_univ _⟩ (N.ready own f μ x.1 x.2) (N.answered μ x.1 x.2 ∅ 3)
        (n - f - 1) fun w hw => by
          obtain ⟨big, a, ha⟩ := (mem_filter.1 hw).2
          have h1 : ((own (N.key x.1) w).erase a).card ≤ (univ.filter fun h => w ∈ N.answered μ x.1 x.2 ∅ 3 h).card :=
            card_le_card fun h hh => mem_filter.2 ⟨mem_univ _, ha h (mem_of_mem_erase hh) (ne_of_mem_erase hh)⟩
          have := pred_card_le_card_erase (s := own (N.key x.1) w) (a := a)
          refine le_trans (by omega) (h1.trans (le_of_eq (by congr)))
      rw [card_univ, Fintype.card_fin] at cover hh
      exact ⟨cover, h, (Nat.mul_le_mul_left _ cover).trans hh⟩
  rwa [card_powersetCard, card_univ, Fintype.card_fin] at this

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)
  (own : Key → W → Finset (Fin n)) (f : ℕ) (μ : M) (ω : Ω) (R : W → Y) [Fintype W]

/-- The points that someone answers before tick 2, when nobody is silent. -/
def first : Finset W := {w | n ≤ (own (N.key ω) w).card + f ∧ ∃ h, w ∈ N.answered μ ω R ∅ 2 h}
/-- The points whose owners avoid `B₀`, and which all owners but one answer before tick 3. -/
def second (B₀ : Finset (Fin n)) : Finset W := univ.filter fun w => n ≤ (own (N.key ω) w).card + f ∧
  Disjoint (own (N.key ω) w) B₀ ∧ n - f - 1 ≤ (B₀ᶜ.filter fun h => w ∈ N.answered μ ω R B₀ 3 h).card
/-- A certificate forms at a point that all its owners but the assembler answer. -/
def Answered (B₀ B₁ : Finset (Fin n)) : Prop := ∃ a w, N.Forms own f μ B₀ B₁ ω R a w ∧
  ∀ h ∈ own (N.key ω) w, h ≠ a → N.AnswersHop μ ω R B₀ B₁ a h w

theorem full_first {B₀ B₁ : Finset (Fin n)} (hc : N.coord ∉ B₀) (hF : N.Answered own f μ ω R B₀ B₁) :
    (∃ w ∈ N.first own f μ ω R, Disjoint (own (N.key ω) w) B₀) ∨
      ∃ w ∈ N.second own f μ ω R B₀, Disjoint (own (N.key ω) w) B₁ := by
  obtain ⟨a, w, ⟨a0, a1, -, big⟩, hq⟩ := hF
  have d0 : Disjoint (own (N.key ω) w) B₀ := disjoint_left.2 fun h hh hB => by
    obtain ⟨r, -, h1, h2, -⟩ := N.answers_mono μ _ R w (hq h hh fun e => a0 (e ▸ hB))
    have := N.connected.pos_dist_of_ne (u := N.coord) (v := h) fun e => hc (e ▸ hB)
    exact h1.1.1 ⟨hB, by omega⟩
  by_cases hE : ∃ h, w ∈ N.answered μ ω R ∅ 2 h
  · exact Or.inl ⟨w, mem_filter.2 ⟨mem_univ _, big, hE⟩, d0⟩
  · have two : ∀ h ∈ own (N.key ω) w, h ≠ a → h ∉ B₁ ∧ w ∈ N.answered μ ω R B₀ 3 h := fun h hh hne => by
      obtain ⟨r, -, h1, -, hm⟩ := N.answers_mono μ _ R w (hq h hh hne)
      have : ¬r ≤ 1 := fun hr => hE ⟨h, mem_filter.2 ⟨mem_univ _, N.answers_le μ _ _ R w (by omega)
        (hm _ (fun r' hr' h' => by
          obtain rfl : r' = 0 := by omega
          simp [Speaks]) (by simp [Speaks]))⟩⟩
      obtain rfl : r = 2 := by have := h1.2.resolve_right hne; omega
      refine ⟨fun hB => h1.1.2 ⟨hB, le_rfl⟩, mem_filter.2 ⟨mem_univ _, hm _ (fun r' hr' h' => ?_) ⟨h1.1.1, by simp⟩⟩⟩
      have : ¬2 ≤ r' := by omega
      simp [Speaks, this, hr'.le]
    refine Or.inr ⟨w, mem_filter.2 ⟨mem_univ _, big, d0, ?_⟩, disjoint_left.2 fun h hh hB => ?_⟩
    · have : ((own (N.key ω) w).erase a).card ≤ (B₀ᶜ.filter fun h => w ∈ N.answered μ ω R B₀ 3 h).card :=
        card_le_card fun h hh => mem_filter.2 ⟨mem_compl.2 (disjoint_left.1 d0 (mem_of_mem_erase hh)),
          (two h (mem_of_mem_erase hh) (ne_of_mem_erase hh)).2⟩
      have := pred_card_le_card_erase (s := own (N.key ω) w) (a := a)
      omega
    · exact (two h hh fun e => a1 (e ▸ hB)).1 hB
end Network

theorem every_split_sharp_proof : EverySplitSharp := by
  intro n Ω Key St Msg M W Y C Z _ N own f j₀ j₁ μ ω R hall
  by_cases hE : ∀ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∃ w ∈ N.first own f μ ω R, Disjoint (own (N.key ω) w) B₀
  · have cover := cover_count (univ.erase N.coord) (N.first own f μ ω R) (own (N.key ω)) j₀ f (fun w hw => by
      have h1 := (mem_filter.1 hw).2.1
      have h2 : (univ.erase N.coord \ own (N.key ω) w).card ≤ (own (N.key ω) w)ᶜ.card :=
        card_le_card fun h hh => mem_compl.2 (mem_sdiff.1 hh).2
      rw [card_compl, Fintype.card_fin] at h2; omega) hE
    obtain ⟨h, -, hh⟩ := busiest univ ⟨N.coord, mem_univ _⟩ (N.first own f μ ω R) (N.answered μ ω R ∅ 2) 1 fun w hw => by
      obtain ⟨h, hh⟩ := (mem_filter.1 hw).2.2
      exact card_pos.2 ⟨h, mem_filter.2 ⟨mem_univ _, hh⟩⟩
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at cover
    rw [card_univ, Fintype.card_fin, one_mul] at hh
    exact Or.inl ⟨h, cover.trans hh⟩
  · simp only [not_forall] at hE
    obtain ⟨B₀, hB, hn⟩ := hE
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hB
    have hc : N.coord ∉ B₀ := fun h => by simpa using hsub h
    have cover := cover_count B₀ᶜ (N.second own f μ ω R B₀) (own (N.key ω)) j₁ (f - j₀) (fun w hw => by
      obtain ⟨h1, h2, -⟩ := (mem_filter.1 hw).2
      have e : B₀ᶜ \ own (N.key ω) w = (own (N.key ω) w ∪ B₀)ᶜ := by ext; simp [and_comm]
      rw [e, card_compl, card_union_of_disjoint h2, Fintype.card_fin]; omega)
      fun B₁ h₁ => (N.full_first own f μ ω R hc (hall B₀ hB B₁ h₁)).resolve_left hn
    obtain ⟨h, hm, hh⟩ := busiest B₀ᶜ ⟨N.coord, mem_compl.2 hc⟩ (N.second own f μ ω R B₀) (N.answered μ ω R B₀ 3) (n - f - 1)
      fun w hw => (mem_filter.1 hw).2.2.2.trans (card_le_card fun h hh => mem_filter.2 (mem_filter.1 hh))
    rw [card_compl, Fintype.card_fin, hcard] at cover hh
    exact Or.inr ⟨B₀, hB, h, mem_compl.1 hm, (Nat.mul_le_mul_left _ cover).trans hh⟩

theorem every_split_chance_proof : EverySplitChance := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N own f j₀ j₁ q μ η εc hq hη0 hη hc
  have := all_hold ((powersetCard j₀ (univ.erase N.coord)).sigma fun B₀ => powersetCard j₁ B₀ᶜ)
    (fun i (x : Ω × (W → Y)) => N.Answered own f μ x.1 x.2 i.1 i.2) (fun x => N.Loaded f j₀ j₁ μ x.1 x.2) (εc + n ^ 2 * η)
    (fun i hi => by
      obtain ⟨h0, h1⟩ := mem_sigma.1 hi
      have := (hc i.1 h0 i.2 h1).trans ((pr_or_add (E := fun x : Ω × (W → Y) => N.Answered own f μ x.1 x.2 i.1 i.2)
        (F := fun x => N.Missed own f μ x.1 x.2 i.1 i.2) fun x ⟨a, w, hF⟩ hn =>
          ⟨a, w, hF, fun h hh hne => by_contra fun hm => hn ⟨a, w, hF, h, hh, hne, hm⟩⟩).trans
        (add_le_add le_rfl (N.missed_le own f μ hq hη0 hη i.1 i.2)))
      linarith)
    fun x hall => every_split_sharp_proof n Ω Key St Msg M W Y C Z N own f j₀ j₁ μ x.1 x.2
      fun B₀ h0 B₁ h1 => hall ⟨B₀, B₁⟩ (mem_sigma.2 ⟨h0, h1⟩)
  rw [card_sigma, sum_congr rfl (g := fun _ => (n - j₀).choose j₁) fun B₀ hB => by
      rw [card_powersetCard, card_compl, Fintype.card_fin, (mem_powersetCard.1 hB).2],
    sum_const, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul] at this
  exact this

end LowerBounds.Rounds
