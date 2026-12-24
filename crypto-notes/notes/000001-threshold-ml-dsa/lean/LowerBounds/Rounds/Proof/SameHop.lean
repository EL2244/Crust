import LowerBounds.Rounds.Statement.SameHop
import LowerBounds.Rounds.Proof.Network
import LowerBounds.Rounds.Proof.FreshOmitted
/-! The same-hop bound: early queries do not see who falls silent later, and few owner sets avoid a silent set. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- Few `j`-sets of `U` avoid one of the owner sets, if each owner set leaves at most `k` elements of `U`. -/
theorem avoid_count {α W : Type} [DecidableEq α] (U : Finset α) (G : Finset W) (own : W → Finset α) (j k : ℕ)
    (h : ∀ w ∈ G, (U \ own w).card ≤ k) :
    ((powersetCard j U).filter fun B => ∃ w ∈ G, Disjoint (own w) B).card ≤ G.card * k.choose j := by
  refine (card_le_card (t := G.biUnion fun w => powersetCard j (U \ own w)) fun B hB => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun w hw => ?_)
  · obtain ⟨h1, w, hw, hd⟩ := mem_filter.1 hB
    obtain ⟨h2, h3⟩ := mem_powersetCard.1 h1
    exact mem_biUnion.2 ⟨w, hw, mem_powersetCard.2 ⟨subset_sdiff.2 ⟨h2, hd.symm⟩, h3⟩⟩
  · rw [card_powersetCard]; exact Nat.choose_le_choose _ (h w hw)

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)
  (own : Key → W → Finset (Fin n)) (f : ℕ) (μ : M) (ω : Ω) (R : W → Y)

theorem cfg_congr {A A' : ℕ → Fin n → Prop} (st : Fin n → St) : ∀ r, (∀ r' < r, ∀ h, A r' h ↔ A' r' h) →
    N.cfg μ R A st r = N.cfg μ R A' st r
  | 0, _ => rfl
  | r + 1, h => by
    have e := cfg_congr st r fun r' hr => h r' (by omega)
    rw [cfg_succ, cfg_succ]
    simp only [turn, e, h r (by omega)]

theorem asks_mono {A A' : ℕ → Fin n → Prop} (st : Fin n → St) {r : ℕ} {h : Fin n} {x : W × Fin n}
    (e : ∀ r' < r, ∀ h, A r' h ↔ A' r' h) (ha : A' r h) (hx : x ∈ N.asks μ R A st r h) :
    x ∈ N.asks μ R A' st r h := by
  unfold asks at hx ⊢
  rw [← N.cfg_congr μ R st r e]
  split_ifs at hx with hc
  · rw [if_pos ⟨ha, hc.2⟩]; exact hx
  · simp at hx

theorem asks_acts {A : ℕ → Fin n → Prop} {st : Fin n → St} {r : ℕ} {h : Fin n} {x : W × Fin n}
    (hx : x ∈ N.asks μ R A st r h) : A r h ∧ N.G.dist N.coord h ≤ r := by
  unfold asks at hx
  split_ifs at hx with hc
  · exact ⟨hc.1, N.wakes_le μ R A st r h hc.2⟩
  · simp at hx

variable [Fintype W]
/-- The points that `h` queries up to tick 2 when `B₀` alone is silent. -/
def pts (B₀ : Finset (Fin n)) (h : Fin n) : Finset W :=
  univ.filter fun w => (w, h) ∈ (N.upTo μ (Speaks B₀ ∅) (N.init ω) 3).tr R
/-- The points that someone queries when nobody is silent. -/
def early : Finset W := (univ.biUnion (N.pts μ ω R ∅)).filter fun w => n ≤ (own (N.key ω) w).card + f
/-- The points whose owners avoid `B₀`, and which all owners but one query. -/
def late (B₀ : Finset (Fin n)) : Finset W := univ.filter fun w => n ≤ (own (N.key ω) w).card + f ∧
  Disjoint (own (N.key ω) w) B₀ ∧ n - f - 1 ≤ (B₀ᶜ.filter fun h => w ∈ N.pts μ ω R B₀ h).card
/-- A certificate forms at a point that all its owners but the assembler query. -/
def Full (B₀ B₁ : Finset (Fin n)) : Prop := ∃ a w, N.Forms own f μ B₀ B₁ ω R a w ∧
  ∀ h ∈ own (N.key ω) w, h ≠ a → (w, h) ∈ (N.hop μ ω B₀ B₁ a).tr R

variable {K : ℕ}
theorem pts_le (hK : N.Busiest μ K) (B₀ : Finset (Fin n)) (h : Fin n) : (N.pts μ ω R B₀ h).card ≤ K := by
  refine le_trans ?_ (hK ω R B₀ h)
  rw [List.countP_eq_length_filter, ← List.length_map (f := Prod.fst)]
  refine le_trans (card_le_card fun w hw => List.mem_toFinset.2 ?_) (List.toFinset_card_le _)
  exact List.mem_map.2 ⟨(w, h), List.mem_filter.2 ⟨(mem_filter.1 hw).2, by simp⟩, rfl⟩

theorem early_le (hK : N.Busiest μ K) : (N.early own f μ ω R).card ≤ n * K :=
  (card_filter_le _ _).trans ((card_biUnion_le_card_mul _ _ K fun h _ => N.pts_le μ ω R hK ∅ h).trans (by simp))

theorem late_le (hK : N.Busiest μ K) (B₀ : Finset (Fin n)) :
    (N.late own f μ ω R B₀).card * (n - f - 1) ≤ (n - B₀.card) * K := by
  have := card_mul_le_card_mul (s := N.late own f μ ω R B₀) (t := B₀ᶜ) (fun w h => w ∈ N.pts μ ω R B₀ h)
    (m := n - f - 1) (n := K) (fun w hw => (mem_filter.1 hw).2.2.2) fun h _ =>
      (card_le_card fun w hw => (mem_filter.1 hw).2).trans (N.pts_le μ ω R hK B₀ h)
  rwa [card_compl, Fintype.card_fin] at this

theorem full_cases {B₀ B₁ : Finset (Fin n)} (hc : N.coord ∉ B₀) (hF : N.Full own f μ ω R B₀ B₁) :
    (∃ w ∈ N.early own f μ ω R, Disjoint (own (N.key ω) w) B₀) ∨
      ∃ w ∈ N.late own f μ ω R B₀, Disjoint (own (N.key ω) w) B₁ := by
  obtain ⟨a, w, ⟨a0, a1, -, big⟩, hq⟩ := hF
  simp only [hop, Tree.tr_map, mem_tr] at hq
  have d0 : Disjoint (own (N.key ω) w) B₀ := disjoint_left.2 fun h hh hB => by
    obtain ⟨r, -, hm⟩ := hq h hh fun e => a0 (e ▸ hB)
    obtain ⟨h1, h2⟩ := N.asks_acts μ R hm
    have := N.connected.pos_dist_of_ne (u := N.coord) (v := h) fun e => hc (e ▸ hB)
    exact h1.1.1 ⟨hB, by omega⟩
  by_cases hE : ∃ h, ∃ r ≤ 1, (w, h) ∈ N.asks μ R (fun r h => Speaks B₀ B₁ r h ∧ (r ≤ 2 ∨ h = a)) (N.init ω) r h
  · obtain ⟨h, r, hr, hm⟩ := hE
    refine Or.inl ⟨w, mem_filter.2 ⟨mem_biUnion.2 ⟨h, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, big⟩, d0⟩
    refine (N.mem_tr μ R 3).2 ⟨r, by omega, N.asks_mono μ R _ (fun r' hr' h' => ?_) (by simp [Speaks]) hm⟩
    obtain rfl : r' = 0 := by omega
    simp [Speaks]
  · have two : ∀ h ∈ own (N.key ω) w, h ≠ a → h ∉ B₁ ∧ w ∈ N.pts μ ω R B₀ h := fun h hh hne => by
      obtain ⟨r, hr, hm⟩ := hq h hh hne
      have h1 := (N.asks_acts μ R hm).1
      have : ¬r ≤ 1 := fun hr => hE ⟨h, r, hr, hm⟩
      obtain rfl : r = 2 := by have := h1.2.resolve_right hne; omega
      refine ⟨fun hB => h1.1.2 ⟨hB, le_rfl⟩, mem_filter.2 ⟨mem_univ _, (N.mem_tr μ R 3).2 ⟨2, by omega,
        N.asks_mono μ R _ (fun r' hr' h' => ?_) ⟨h1.1.1, by simp⟩ hm⟩⟩⟩
      have : ¬2 ≤ r' := by omega
      simp [Speaks, this, hr'.le]
    refine Or.inr ⟨w, mem_filter.2 ⟨mem_univ _, big, d0, ?_⟩, disjoint_left.2 fun h hh hB => ?_⟩
    · have : ((own (N.key ω) w).erase a).card ≤ (B₀ᶜ.filter fun h => w ∈ N.pts μ ω R B₀ h).card :=
        card_le_card fun h hh => mem_filter.2 ⟨mem_compl.2 (disjoint_left.1 d0 (mem_of_mem_erase hh)),
          (two h (mem_of_mem_erase hh) (ne_of_mem_erase hh)).2⟩
      have := pred_card_le_card_erase (s := own (N.key ω) w) (a := a)
      omega
    · exact (two h hh fun e => a1 (e ▸ hB)).1 hB

theorem count_early (hK : N.Busiest μ K) (j₀ : ℕ) : ((powersetCard j₀ (univ.erase N.coord)).filter fun B =>
    ∃ w ∈ N.early own f μ ω R, Disjoint (own (N.key ω) w) B).card ≤ n * K * f.choose j₀ := by
  refine (avoid_count _ _ _ j₀ f fun w hw => ?_).trans (Nat.mul_le_mul_right _ (N.early_le own f μ ω R hK))
  have h1 := (mem_filter.1 hw).2
  have h2 : (univ.erase N.coord \ own (N.key ω) w).card ≤ (own (N.key ω) w)ᶜ.card :=
    card_le_card fun h hh => mem_compl.2 (mem_sdiff.1 hh).2
  rw [card_compl, Fintype.card_fin] at h2; omega

theorem count_late (hK : N.Busiest μ K) (B₀ : Finset (Fin n)) (j₁ : ℕ) :
    (n - f - 1) * ((powersetCard j₁ B₀ᶜ).filter fun B =>
      ∃ w ∈ N.late own f μ ω R B₀, Disjoint (own (N.key ω) w) B).card ≤
      (n - B₀.card) * K * (f - B₀.card).choose j₁ := by
  have := avoid_count B₀ᶜ (N.late own f μ ω R B₀) (own (N.key ω)) j₁ (f - B₀.card) fun w hw => by
    obtain ⟨h1, h2, -⟩ := (mem_filter.1 hw).2
    have e : B₀ᶜ \ own (N.key ω) w = (own (N.key ω) w ∪ B₀)ᶜ := by ext; simp [and_comm]
    rw [e, card_compl, card_union_of_disjoint h2, Fintype.card_fin]; omega
  calc _ ≤ (n - f - 1) * ((N.late own f μ ω R B₀).card * (f - B₀.card).choose j₁) := Nat.mul_le_mul_left _ this
    _ = (N.late own f μ ω R B₀).card * (n - f - 1) * (f - B₀.card).choose j₁ := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (N.late_le own f μ ω R hK B₀)
end Network

theorem every_split_proof : EverySplit := by
  intro n Ω Key St Msg M W Y C Z _ N own f j₀ j₁ K μ ω R hK hall
  by_cases hE : ∀ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∃ w ∈ N.early own f μ ω R, Disjoint (own (N.key ω) w) B₀
  · have := N.count_early own f μ ω R hK j₀
    rw [filter_true_of_mem hE, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact Or.inl this
  · simp only [not_forall] at hE
    obtain ⟨B₀, hB, hn⟩ := hE
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hB
    have := N.count_late own f μ ω R hK B₀ j₁
    rw [filter_true_of_mem fun B₁ h₁ => (N.full_cases own f μ ω R (fun h => by simpa using hsub h)
      (hall B₀ hB B₁ h₁)).resolve_left hn, card_powersetCard, card_compl, Fintype.card_fin, hcard] at this
    exact Or.inr this

theorem sum_ind_card {α : Type} (s : Finset α) (E : α → Prop) : ∑ a ∈ s, ind (E a) = (s.filter E).card := by
  simp only [ind, sum_boole]

theorem same_hop_proof : SameHop := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N own f j₀ j₁ K q μ η hj hf hK hq hη0 hη
  have c0 : (0 : ℝ) < (n - 1).choose j₀ := by exact_mod_cast Nat.choose_pos (by omega)
  have c1 : (0 : ℝ) < (n - j₀).choose j₁ := by exact_mod_cast Nat.choose_pos (by omega)
  have c2 : (0 : ℝ) < (n - f - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - f - 1)
  have one : ∀ B₀ B₁, pr (fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ B₀ B₁ x.1 x.2 a w) ≤
      avg (fun x : Ω × (W → Y) => ind (N.Full own f μ x.1 x.2 B₀ B₁)) + n ^ 2 * η := fun B₀ B₁ => by
    let E : Fin n → Fin n → Ω × (W → Y) → Prop := fun a h x => a ≠ h ∧ ∃ w,
      ((N.fmt (N.key x.1)).owned (own (N.key x.1)) h).Lands x.2 ((N.hop μ x.1 B₀ B₁ a).run x.2) w ∧
        ∀ l, l = h → (w, l) ∉ (N.hop μ x.1 B₀ B₁ a).tr x.2
    have hE : ∀ a h, pr (E a h) ≤ η := fun a h => by
      by_cases hne : a ≠ h
      swap
      · rw [pr_eq]; exact avg_le fun x => (ind_neg fun e => hne e.1).trans_le hη0
      refine le_trans ?_ (hη B₀ B₁ a h hne)
      simp only [Network.bypass, pr_eq, avg_prod (α := Ω)]
      rw [← avg_sum]
      refine avg_mono fun ω => ?_
      have om := omitted_query_proof (Fin n) W Y C Z ((N.fmt (N.key ω)).owned (own (N.key ω)) h) (· = h)
        (N.hop μ ω B₀ B₁ a) q fun R => List.countP_le_length.trans (hq ω R B₀ B₁ a)
      simp only [pr_eq] at om
      exact (avg_mono fun R => ind_mono fun e => e.2).trans om
    calc _ ≤ avg fun x : Ω × (W → Y) => ind (N.Full own f μ x.1 x.2 B₀ B₁) + ind (∃ a ∈ univ, ∃ h ∈ univ, E a h x) := by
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
  have pt : ∀ ω R, ∑ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∑ B₁ ∈ powersetCard j₁ B₀ᶜ,
      ind (N.Full own f μ ω R B₀ B₁) ≤ K * hopRate n f j₀ j₁ * ((n - 1).choose j₀ * (n - j₀).choose j₁) := by
    intro ω R
    have inner : ∀ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∑ B₁ ∈ powersetCard j₁ B₀ᶜ,
        ind (N.Full own f μ ω R B₀ B₁) ≤ ind (∃ w ∈ N.early own f μ ω R, Disjoint (own (N.key ω) w) B₀) *
          (n - j₀).choose j₁ + (n - j₀ : ℕ) * K * (f - j₀).choose j₁ / (n - f - 1 : ℕ) := fun B₀ hB => by
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hB
      calc _ ≤ ∑ B₁ ∈ powersetCard j₁ B₀ᶜ, (ind (∃ w ∈ N.early own f μ ω R, Disjoint (own (N.key ω) w) B₀) +
            ind (∃ w ∈ N.late own f μ ω R B₀, Disjoint (own (N.key ω) w) B₁)) :=
            sum_le_sum fun B₁ _ => ind_le_add fun h hn =>
              (N.full_cases own f μ ω R (fun h => by simpa using hsub h) h).resolve_right hn
        _ ≤ _ := by
            rw [sum_add_distrib, sum_const, card_powersetCard, card_compl, Fintype.card_fin, hcard, nsmul_eq_mul,
              mul_comm, sum_ind_card]
            refine add_le_add le_rfl ((le_div_iff₀ c2).2 ?_)
            have := N.count_late own f μ ω R hK B₀ j₁
            rw [hcard, mul_comm] at this
            convert (Nat.cast_le (α := ℝ)).2 this using 1 <;> push_cast <;> congr
    refine (sum_le_sum inner).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_ind_card, sum_const, card_powersetCard, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (((powersetCard j₀ (univ.erase N.coord)).filter fun B =>
        ∃ w ∈ N.early own f μ ω R, Disjoint (own (N.key ω) w) B).card : ℝ) ≤ n * K * f.choose j₀ := by
      exact_mod_cast N.count_early own f μ ω R hK j₀
    have e : K * hopRate n f j₀ j₁ * ((n - 1).choose j₀ * (n - j₀).choose j₁) =
        n * K * f.choose j₀ * (n - j₀).choose j₁ +
          (n - 1).choose j₀ * ((n - j₀ : ℕ) * K * (f - j₀).choose j₁ / (n - f - 1 : ℕ)) := by
      unfold hopRate; field_simp
    rw [e]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ c1.le) le_rfl
    exact le_trans (le_of_eq (by congr)) h1
  rw [div_le_iff₀ (mul_pos c0 c1), add_mul]
  refine (sum_le_sum fun B₀ _ => sum_le_sum fun B₁ _ => one B₀ B₁).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · simp only [← avg_sum]
    exact avg_le fun x => pt x.1 x.2
  · rw [sum_congr rfl (g := fun _ => ((n - j₀).choose j₁ : ℝ) * (n ^ 2 * η)) fun B₀ hB => by
      rw [sum_const, card_powersetCard, card_compl, Fintype.card_fin, (mem_powersetCard.1 hB).2, nsmul_eq_mul],
      sum_const, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem hop_numbers_proof : HopNumbers := by
  have a : Nat.choose 99 23 = 19146258135816088501224 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have b : Nat.choose 33 23 = 92561040 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have c : Nat.choose 77 10 = 1096993404430 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have d : Nat.choose 24 6 = 134596 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have e : Nat.choose 8 6 = 28 := by decide
  have g : Nat.choose 19 2 = 171 := by decide
  refine ⟨⟨?_, fun K h => ?_⟩, ?_, fun K h => ?_⟩
  · simp only [hopRate, Nat.reduceSub, a, b, c, Nat.choose_self]; norm_num
  · rw [a, b, c, Nat.choose_self] at h; omega
  · simp only [hopRate, Nat.reduceSub, d, e, g, Nat.choose_self]; norm_num
  · rw [d, e, g, Nat.choose_self] at h; omega

end LowerBounds.Rounds
