import Gyre.Band.Reshare.Strong.Proof.End
/-! # From the real strong game to the late reduction on draws made ahead -/
noncomputable section
namespace Gyre.Reshare.BandStrong
open Common Classical Finset
open Gyre.Circuit (Circ KeyDraw Reduce.unif_key)
open Gyre.Engine (Setup Party View Event Coins Plan Suite Note Twin keyVec opensFrom Valid)
open Gyre.Band.Engine (band openings good)
open Gyre.Engine.Strong (fed pieces keyOf dOf twin_trans front_three range_getD)
open Gyre.Engine.BandStrong (Draw publicPart parts accepted result third views fulls entries results Late Two' lateHost askView serve_views
  set_facts flat_views views_short openAt_get openAt_opened openAt_length opensFrom_eq third_length)
open Gyre.Reshare.Strong (keyOnly Memory look Has look_cons has_cons twin_free mark_first game_calls')
open Gyre.Band.Released (Entry openAt)
open Gyre.Engine (closed_pr_map closed_law_bind law_accepts law_aside_via oneSided leaves_mono mean_split mean_tsum)
open Gyre.Engine.BandStrong (LateWin)
open scoped ENNReal
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

def lateGame (g N : ℕ) (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → Draw) :
    Prog Empty (fun _ => Unit) ((Name p × Bytes × Sig) × State p × LSide p) :=
  aside Ask.law (𝒜.serve (hostLate H E g ω k δ) (⟨[], [], [], [], []⟩, (([], 0), []), []))
def lateWins (g N : ℕ) (𝒜 : Adversary p) : ℝ := Env.closed.Pr do
  let x ← sample (unif (Coins p × KeyDraw × (Fin N → Draw)))
  let y ← lateGame H E g N 𝒜 x.1 x.2.1 x.2.2
  pure (LateWin H E x.2.1 y.1.2.1 y.1.2.2 y.2.2.2)
def Won' (g N : ℕ) (ω : Coins p) (y : (Name p × Bytes × Sig) × State p × Unit) : Prop :=
  Valid H (y.1.1.key.1, E y.1.1.key.1) y.1.1.key.2 y.1.2.1 y.1.2.2 ∧ Descends g y.2.1 y.1.1 ∧ (∃ i, (y.2.1.stored i y.1.1).isSome) ∧
    ¬ Given H E ω y.2.1 y.1.1.root y.1.2.1 y.1.2.2 ∧ Counted band H E g N ω y.2.1
variable {H E}
theorem carries' (hT : ThetaExists) (hP : StepParts) (hR : StepRelease) (hN : StepReceive) (hO : StepOther) (𝒜 : Adversary p) (g N : ℕ)
    (π : Record p) : ∃ Θ : Coins p × KeyDraw × (Fin N → Draw) ≃ Coins p × KeyDraw × (Fin N → Draw), ∀ x,
    Env.closed.Pr ((fun y => Won' H E g N (Θ x).1 y ∧ record band H E g y.2.1 = π) <$> real band H E 𝒜 (Θ x).1) ≤
    Env.closed.Pr ((fun y => LateWin H E x.2.1 y.1.2.1 y.1.2.2 y.2.2.2 ∧ record band H E g y.2.1 = π) <$>
      lateGame H E g N 𝒜 x.1 x.2.1 x.2.2) := by
  have hope : ∀ ω y, Reached band H E ω y.2.1 → Won' H E g N ω y ∧ record band H E g y.2.1 = π →
      Hopeful band H E g N π ω y.2.1 := fun ω y hy h =>
    ⟨hy, y.2.1, .refl, h.2, h.1.2.2.2.2⟩
  by_cases hf : π.Formed (Γ := band) H E N
  swap
  · refine ⟨.refl _, fun x => le_trans (le_of_eq ?_) (Env.pr_nonneg _ _)⟩
    rw [closed_pr_map, (mean_ind_eq_zero _ _).2 fun y hy h =>
      hf (hopefulFormed p band good H E g N π _ _ (hope _ y (real_reached 𝒜 _ y hy) h))]
    rfl
  obtain ⟨Θ, hΘ⟩ := hT p band good H E N π hf
  refine ⟨Θ, fun x => ?_⟩
  have hL := hΘ x
  generalize (Θ x).1 = ω₁ at hL ⊢
  obtain ⟨ω₂, k, δ⟩ := x
  have e : Env.closed.law (real band H E 𝒜 ω₁) =
      Env.closed.law (aside Ask.law (𝒜.serve (hostReal (Γ := band) H E π ω₁ ω₂) (.empty, ()))) := by
    refine (law_aside_via _ (shifted (Γ := band) H E π ω₁ ω₂) (shifted_law π ω₁ ω₂) (fun
      | .inl e => e.elim
      | .inr z => shifted (Γ := band) H E π ω₁ ω₂ z <$> call (R := Two (fun _ : Empty => Unit) Ask.Reply) (.inr z))
      (fun _ => rfl) _).trans ?_
    rw [via_serve]
    rfl
  rw [closed_pr_map, e, ← closed_pr_map]
  refine oneSided _ _ _ _ _ _ _ Ask.law (hostReal (Γ := band) H E π ω₁ ω₂) (hostLate H E g ω₂ k δ)
    (fun s s' => Reached band H E ω₁ s.1 ∧ ∃ z, Beside (Γ := band) H E g ω₁ ω₂ s.1 s'.1 z ∧ Tied H E g s.1 z s'.2)
    (fun s => ∃ s', Later band H E ω₁ s.1 s' ∧ record band H E g s' = π ∧ Counted band H E g N ω₁ s') _ _ ?_ ?_ ?_ 𝒜 _ _ ⟨.refl, (([], 0), 0, []), ?_, ?_⟩
  · rintro mv ⟨s, ⟨⟩⟩ hs
    exact leaves_mono (fun y hy ⟨s', h1, h2⟩ => hs ⟨s', .head hy h1, h2⟩) (hostReal_next π ω₁ ω₂ mv s)
  · rintro mv ⟨s, ⟨⟩⟩ ⟨s', zl⟩ hg ⟨hr, z, hb, ht⟩
    have tw : Twin (fun y y' => Hopeful band H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧
        Beside (Γ := band) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)
        (hostReal (Γ := band) H E π ω₁ ω₂ mv (s, ())) (hostMiddle band H E good g ω₂ k δ mv (s', z)) := by
      have a := fun h => hP p band good H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      have b := fun h => hR p band good H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      have c := fun h => hO p band good H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      have d := fun h => hN p band good H E g N π ω₁ ω₂ k δ hL mv h s s' z ⟨hr, hg⟩ hb
      by_contra hn
      exact hn (c fun h => h.elim (fun h => hn (a (.inl h))) fun h => h.elim (fun h => hn (a (.inr h))) fun h =>
        h.elim (fun h => hn (b h)) fun h => hn (d h))
    refine (twin_trans tw (twin_late hL ⟨hr, hg⟩ hb ht mv)).with_leaves (hostReal_next π ω₁ ω₂ mv s) ?_
    rintro a b hn ⟨y, hab, e₁, e₂, e₃⟩ ha
    obtain ⟨f₁, f₂⟩ := hab ⟨hr.tail hn, ha⟩
    refine ⟨f₁.trans e₁, hr.tail hn, y.2.2, e₂ ▸ f₂, e₃ _ (Later.extends (.single hn)) ?_⟩
    rw [f₂.state]
  · rintro b ⟨s, ⟨⟩⟩ h
    refine ⟨⟨s, .refl, h.2, h.1.2.2.2.2⟩, ?_⟩
    rintro ⟨s', zl⟩ ⟨hr, z, hb, ht⟩
    obtain ⟨i, hi⟩ := h.1.2.2.1
    have hh := hope ω₁ (b, s, ()) hr h
    obtain ⟨e1, -⟩ := keyIs p band good H E g N π ω₁ ω₂ k δ s b.1 hL hh h.1.2.1 i hi
    refine ⟨⟨?_, fun ⟨e, he, ho, hm, hs⟩ => h.1.2.2.2.1 (given_of hh hb ht hi h.1.2.1 he ho hm hs)⟩, ?_⟩
    · have := h.1.1
      rwa [e1] at this
    · have hs : s' = _ := hb.state
      subst hs
      exact h.2
  · exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, _, _, _, _, h, _⟩ => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, Iff.rfl⟩, fun _ _ _ h => absurd h List.not_mem_nil, fun _ _ h => by cases h⟩
theorem game_mean' (NG N : ℕ) (𝒜 : Adversary p) : Env.closed.law (game H E NG N 𝒜) True =
    mean (unif (Coins p)) fun ω => mean (Env.closed.law (real band H E 𝒜 ω)) fun y =>
      Common.ind (Valid H (y.1.1.key.1, E y.1.1.key.1) y.1.1.key.2 y.1.2.1 y.1.2.2 ∧ (∃ i, (y.2.1.stored i y.1.1).isSome) ∧
        y.1.1.Fit ∧ y.2.1.Protects y.1.1.root ∧ ¬ Given H E ω y.2.1 y.1.1.root y.1.2.1 y.1.2.2 ∧ y.2.1.born.length ≤ NG ∧ (y.2.1.first.map (·.2.2)).sum ≤ N) := by
  rw [← mean_ind_true]
  refine (congrArg (mean · Common.ind) (Env.closed.law_sample_seq _ _)).trans ?_
  rw [mean_bind]
  refine mean_congr _ fun ω _ => ?_
  refine (congrArg (mean · Common.ind) (closed_law_bind (real band H E 𝒜 ω) _)).trans ?_
  rw [mean_bind]
  refine mean_congr _ fun y _ => ?_
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (law_accepts H (y.1.1.key.1, E y.1.1.key.1) y.1.1.key.2 y.1.2.1 y.1.2.2)).trans ?_
  rw [mean_pure]
  exact (congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)
section
variable (hT : ThetaExists) (hP : StepParts) (hR : StepRelease) (hN : StepReceive) (hO : StepOther)
include hT hP hR hN hO
theorem won_le' (𝒜 : Adversary p) (g N : ℕ) :
    (mean (unif (Coins p)) fun ω => mean (Env.closed.law (real band H E 𝒜 ω)) fun y => Common.ind (Won' H E g N ω y)) ≤
      ENNReal.ofReal (lateWins H E g N 𝒜) := by
  rw [lateWins, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
  have h1 : (mean (unif (Coins p)) fun ω => mean (Env.closed.law (real band H E 𝒜 ω)) fun y => Common.ind (Won' H E g N ω y)) =
      mean (unif (Coins p × KeyDraw × (Fin N → Draw))) fun x =>
        mean (Env.closed.law (real band H E 𝒜 x.1)) fun y => Common.ind (Won' H E g N x.1 y) := by
    rw [mean_unif_prod]; simp only [mean_const]
  have h2 : ∀ x : Coins p × KeyDraw × (Fin N → Draw), mean (Env.closed.law (do
      let y ← lateGame H E g N 𝒜 x.1 x.2.1 x.2.2
      pure (LateWin H E x.2.1 y.1.2.1 y.1.2.2 y.2.2.2))) Common.ind =
      mean (Env.closed.law (lateGame H E g N 𝒜 x.1 x.2.1 x.2.2)) fun y =>
        Common.ind (LateWin H E x.2.1 y.1.2.1 y.1.2.2 y.2.2.2) := fun x => by
    rw [closed_law_bind, mean_bind]
    exact mean_congr _ fun y _ => (congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)
  rw [h1, mean_congr _ fun x _ => (h2 x).trans (mean_split (Env.closed.law (lateGame H E g N 𝒜 x.1 x.2.1 x.2.2)) _
      fun y => record band H E g y.2.1),
    mean_congr _ fun (x : Coins p × KeyDraw × (Fin N → Draw)) _ =>
      mean_split (Env.closed.law (real band H E 𝒜 x.1)) (fun y => Won' H E g N x.1 y) fun y => record band H E g y.2.1,
    mean_tsum, mean_tsum]
  refine ENNReal.tsum_le_tsum fun π => ?_
  obtain ⟨Θ, hΘ⟩ := carries' (H := H) (E := E) hT hP hR hN hO 𝒜 g N π
  rw [← mean_unif_equiv Θ]
  refine mean_mono _ fun x _ => ?_
  have := hΘ x
  rw [closed_pr_map, closed_pr_map] at this
  exact (ENNReal.toReal_le_toReal (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)).1 this
/-- For every adversary, with no count of its calls. -/
theorem toLate (𝒜 : Adversary p) (NG N : ℕ) :
    (World.plain H E).Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, lateWins H E g N 𝒜 + luckChance band H E 𝒜 := by
  have hm : ∀ g, 0 ≤ lateWins H E g N 𝒜 := fun g => Env.pr_nonneg _ _
  have hl : 0 ≤ luckChance band H E 𝒜 := Env.pr_nonneg _ _
  refine Env.closed.pr_le_ofReal (add_nonneg (sum_nonneg fun g _ => hm g) hl) ?_
  have luck_eq : ENNReal.ofReal (luckChance band H E 𝒜) =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real band H E 𝒜 ω)) fun y => Common.ind (Lucky band H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_map, mean_map]
  rw [game_mean', ENNReal.ofReal_add (sum_nonneg fun g _ => hm g) hl, ENNReal.ofReal_sum_of_nonneg fun g _ => hm g, luck_eq]
  refine le_trans ?_ (add_le_add_left (sum_le_sum fun g _ => won_le' hT hP hR hN hO 𝒜 g N) _)
  rw [← mean_sum, ← mean_add]
  refine mean_mono _ fun ω _ => ?_
  refine le_trans (mean_ind_mono _ (E' := fun y => (∃ g ∈ range NG, Won' H E g N ω y) ∨ Lucky band H E ω y.2.1) ?_)
    ((mean_ind_or_le _ _ _).trans (add_le_add_left (mean_ind_exists_le _ _ _) _))
  rintro y hy ⟨hv, ⟨i, hi⟩, hf, hP, hx, hb, hn⟩
  by_cases hL : Lucky band H E ω y.2.1
  · exact Or.inr hL
  have inv := (invariant p band good H E ω).2 _ (real_reached 𝒜 ω y hy) hL
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 hi
  have st := inv.stored _ _ _ (stored_mem hv') hf
  obtain ⟨g, hg⟩ := List.getElem?_of_mem st.2.2.2.2.2.1
  exact Or.inl ⟨g, mem_range.2 ((List.getElem?_eq_some_iff.1 hg).1.trans_le hb), hv, ⟨hg, hf⟩, ⟨i, hi⟩, hx, hL, hn,
    _, y.1.1.root_root, ⟨by rw [Name.root_root]; exact hg, hP.1⟩, st.2.2.2.2.2.2.1, hP⟩
end
end Gyre.Reshare.BandStrong
