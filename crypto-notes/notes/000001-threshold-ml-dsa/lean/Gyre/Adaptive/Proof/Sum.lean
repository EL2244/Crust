import Gyre.Adaptive.Proof.Glue
import Gyre.Engine.Proof.Sum
import Gyre.Engine.Proof.GyreGood
import Gyre.Engine.Proof.Natural
/-! # From the heart of the proof to the claims -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {F F' : Finset (Party p)} {s s' : State p}

theorem Change.mono (hF : F ⊆ F') (h : Change Γ H E ω F s s') : Change Γ H E ω F' s s' := by
  cases h with
  | say j sid y hj hl => exact .say j sid y (hF hj) hl
  | deal n x M γ a b c d e f => exact .deal n x M γ a b c d e fun i hi => f i fun h => hi (hF h)
  | test n x M D hd a b c d e f =>
    refine .test n x M D hd a b c d e fun i => ?_
    have := f i
    split
    · rename_i hi
      rw [if_pos hi] at this
      obtain ⟨g, k, hk, h1, h2⟩ := this
      exact ⟨g, k, hk, h1.imp (fun h => ⟨hF h.1, h.2⟩) id, h2⟩
    · rename_i hi; rwa [if_neg hi] at this
  | vouch n x M k a b c => exact .vouch n x M k a b c
  | showOpen n x M v note k a b c => exact .showOpen n x M v note k a b c
  | tellOpen n x M v k a b c => exact .tellOpen n x M v k a b c
  | _ => constructor <;> assumption
theorem Later.mono (hF : F ⊆ F') (h : Later Γ H E ω F s s') : Later Γ H E ω F' s s' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.mono hF)
/-- Each state at the end of a real run is reachable with the fallen parties as the bound. -/
theorem real_reached (𝒜 : Adversary p) (ω : Coins p) : ∀ y ∈ (Env.closed.law (real Γ H E 𝒜 ω)).support,
    y.2.1.2.coins = ω ∧ #y.2.1.2.fallen ≤ p.f ∧ Reached Γ H E ω y.2.1.2.fallen y.2.1.1 := by
  intro y hy
  rw [real, law_aside, PMF.mem_support_map_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  refine lawWith_serve_inv (Inv := fun (y : (State p × Inner p) × Unit) _ =>
    y.1.2.coins = ω ∧ #y.1.2.fallen ≤ p.f ∧ Reached Γ H E ω y.1.2.fallen y.1.1) (fun x y t hs r hr => ?_) 𝒜
    ⟨rfl, Nat.zero_le _, Relation.ReflTransGen.refl⟩ r hr
  obtain ⟨⟨s, u⟩, ⟨⟩⟩ := y
  obtain ⟨⟨v, ⟨s', u'⟩, ⟨⟩⟩, t'⟩ := r
  obtain ⟨a, -, b, c, d⟩ := host_change (Γ := Γ) (H := H) (E := E) (mv := x) (r := v) (s := s) (s' := s') (u := u) (u' := u')
    fun hl => lawWith_leaves hl t _ hr rfl
  obtain ⟨rfl, h2, h3⟩ := hs
  exact ⟨a, c h2, (Later.mono b h3).tail (d _ Subset.rfl)⟩
theorem game_mean (NG N : ℕ) (𝒜 : Adversary p) : Env.closed.law (game Γ H E NG N 𝒜) True =
    mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y =>
      Common.ind (Valid H (y.1.1.rho, E y.1.1.rho) y.1.1.t y.1.2.1 y.1.2.2 ∧ (∃ i, (y.2.1.1.stored i y.1.1).isSome) ∧
        ¬ Excused y.2.1.1 y.2.1.2.fallen y.1.1 y.1.2.1 ∧ y.2.1.1.born.length ≤ NG ∧ (y.2.1.1.first.map (·.2.2)).sum ≤ N) := by
  rw [← mean_ind_true]
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (Env.closed.law_sample_seq _ fun ω => real Γ H E 𝒜 ω)).trans ?_
  rw [mean_bind]
  refine mean_congr _ fun ω _ => mean_congr _ fun y _ => ?_
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (law_accepts H (y.1.1.rho, E y.1.1.rho) y.1.1.t y.1.2.1 y.1.2.2)).trans ?_
  rw [mean_pure]
  exact (congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)
theorem luck_mean (𝒜 : Adversary p) {qG a : ℕ} (hp : p.Ok) (hb : Bounded 𝒜 qG a) :
    (mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => Common.ind (Lucky Γ H E ω y.2.1.1)) ≤
      ENNReal.ofReal ((qG + p.N * a) * luck p) := by
  refine mean_le _ fun ω _ => le_trans (le_of_eq ?_) (luck_le Γ H E hp 𝒜 hb ω)
  rw [← mean_ind_true, Env.law_map, mean_map]
theorem won_or (G : Γ.Good) (𝒜 : Adversary p) (NG N : ℕ) (hp : p.Ok) (h0 : p.C = ∅) (ω : Coins p) :
    ∀ y ∈ (Env.closed.law (real Γ H E 𝒜 ω)).support,
      (Valid H (y.1.1.rho, E y.1.1.rho) y.1.1.t y.1.2.1 y.1.2.2 ∧ (∃ i, (y.2.1.1.stored i y.1.1).isSome) ∧
        ¬ Excused y.2.1.1 y.2.1.2.fallen y.1.1 y.1.2.1 ∧ y.2.1.1.born.length ≤ NG ∧ (y.2.1.1.first.map (·.2.2)).sum ≤ N) →
      (∃ g ∈ range NG, Won Γ H E g N ω y.1 y.2.1.1 y.2.1.2.fallen) ∨ Lucky Γ H E ω y.2.1.1 := by
  rintro y hy ⟨hv, ⟨i, hi⟩, hx, hb, hn⟩
  by_cases hL : Lucky Γ H E ω y.2.1.1
  · exact Or.inr hL
  obtain ⟨-, h1, h2⟩ := real_reached 𝒜 ω y hy
  have B := Reached.basic ⟨hp, h0, h1⟩ (skel_of_natural Engine.natural G) h2
  have hmem : y.1.1.members ∈ y.2.1.1.born := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hi
    exact (B.stored _ _ v (stored_mem hv)).1
  obtain ⟨g, hg⟩ := List.getElem?_of_mem hmem
  exact Or.inl ⟨g, mem_range.2 ((List.getElem?_eq_some_iff.1 hg).1.trans_le hb), hv, ⟨i, hi⟩, hx, hg, hn, hL⟩
theorem toMiddle (hC : Carries) (G : Γ.Good) (𝒜 : Adversary p) (NG N qG a : ℕ) (hp : p.Ok) (h0 : p.C = ∅) (hb : Bounded 𝒜 qG a) :
    (World.plain H E).Pr (game Γ H E NG N 𝒜) ≤ ∑ g ∈ range NG, middleWins G H E g N 𝒜 + (qG + p.N * a) * luck p := by
  have hm : ∀ g, 0 ≤ middleWins G H E g N 𝒜 := fun g => Env.pr_nonneg _ _
  have hl : 0 ≤ ((qG : ℝ) + p.N * a) * luck p := mul_nonneg (by positivity) (luck_nonneg p)
  refine Env.closed.pr_le_ofReal (add_nonneg (sum_nonneg fun g _ => hm g) hl) ?_
  rw [game_mean, ENNReal.ofReal_add (sum_nonneg fun g _ => hm g) hl, ENNReal.ofReal_sum_of_nonneg fun g _ => hm g]
  refine le_trans ?_ (add_le_add (sum_le_sum fun g _ => hC p Γ G H E 𝒜 g N hp h0) (luck_mean (Γ := Γ) (H := H) (E := E) 𝒜 hp hb))
  rw [← mean_sum, ← mean_add]
  refine mean_mono _ fun ω _ => ?_
  exact le_trans (mean_ind_mono _ (won_or G 𝒜 NG N hp h0 ω))
    ((mean_ind_or_le _ _ _).trans (add_le_add_left (mean_ind_exists_le _ _ _) _))
theorem realizes_of (hC : Carries) : Realizes := fun _ H E 𝒜 NG N qG a ok h0 hb =>
  ⟨(toMiddle hC gyreGood 𝒜 NG N qG a ok h0 hb).trans_eq
    (by simp only [middle_online H E _ N gyreGood (opens_of gyreGood (.refl _) fun _ _ _ => rfl)]), fun g => starts H E g N 𝒜⟩
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L ok h0 hb hL => by
  obtain ⟨h1, h2⟩ := h p H E 𝒜 NG N qG a ok h0 hb
  refine h1.trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => (Online.unforgeable H E N L _ (h2 g) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
end Gyre.Adaptive
