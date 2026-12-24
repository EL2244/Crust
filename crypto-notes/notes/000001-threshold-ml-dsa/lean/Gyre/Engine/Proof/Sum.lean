import Gyre.Engine.Proof.Inv
import Gyre.Engine.Proof.Oracle
/-! # From single records to the whole game -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
open scoped ENNReal
variable {p : Setup} {α β ι : Type}

theorem closed_law_bind (c : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    Env.closed.law (c >>= f) = (Env.closed.law c).bind fun a => Env.closed.law (f a) := by
  induction c with
  | ret a =>
    show Env.closed.law (f a) = (Env.closed.law (pure a)).bind _
    rw [Env.law_pure, PMF.pure_bind]
  | draw l k ih =>
    exact (Env.closed.law_sample_seq l fun b => k b >>= f).trans ((congrArg l.bind (funext ih)).trans
      ((PMF.bind_bind _ _ _).symm.trans (congrArg (PMF.bind · _) (Env.closed.law_sample_seq l k).symm)))
  | ask x _ _ => exact x.elim
theorem closed_pr_map (c : Prog Empty (fun _ => Unit) α) (φ : α → Prop) :
    Env.closed.Pr (φ <$> c) = (mean (Env.closed.law c) fun a => ind (φ a)).toReal := by
  rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
/-- Under a fixed hash the verifier is a proposition. -/
theorem law_accepts (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) (s : Sig) :
    Env.closed.law (accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of a t) m s) =
      .pure (Valid H a t m s) := by
  obtain ⟨P, hP⟩ : ∃ P : Prop, accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of a t) m s = pure P :=
    ⟨_, rfl⟩
  rw [Valid, Env.Pr, hP, Env.law_pure]
  congr 1
  by_cases h : P
  · simp [eq_true h]
  · simp [eq_false h, PMF.pure_apply]
theorem mean_split (l : PMF α) (E : α → Prop) (r : α → ι) :
    mean l (fun a => ind (E a)) = ∑' π, mean l fun a => ind (E a ∧ r a = π) := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (r a) fun b hb => ind_neg fun h => hb h.2.symm]
  simp
theorem mean_tsum (l : PMF α) (g : ι → α → ℝ≥0∞) : mean l (fun a => ∑' π, g π a) = ∑' π, mean l (g π) := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
/-- Each state at the end of a real run is reachable. -/
theorem real_reached (𝒜 : Adversary p) (ω : Coins p) :
    ∀ y ∈ (Env.closed.law (real Γ H E 𝒜 ω)).support, Reached Γ H E ω y.2.1 := by
  intro y hy
  have e : (Ask.law : (x : Ask p) → PMF x.Reply) = Ask.law := rfl
  rw [real, law_aside, PMF.mem_support_map_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  refine lawWith_serve_inv (Inv := fun (s : State p × Unit) _ => Reached Γ H E ω s.1) (fun x s t hs r hr => ?_) 𝒜
    Relation.ReflTransGen.refl r hr
  exact hs.tail ⟨x, r.1.1, fun hl => lawWith_leaves hl t r hr rfl⟩
theorem game_mean (NG N : ℕ) (𝒜 : Adversary p) : Env.closed.law (game Γ H E NG N 𝒜) True =
    mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y =>
      ind (Valid H (y.1.1.rho, E y.1.1.rho) y.1.1.t y.1.2.1 y.1.2.2 ∧ (∃ i, (y.2.1.stored i y.1.1).isSome) ∧
        ¬ y.2.1.Excused y.1.1 y.1.2.1 ∧ y.2.1.born.length ≤ NG ∧ (y.2.1.first.map (·.2.2)).sum ≤ N) := by
  rw [← mean_ind_true]
  refine (congrArg (mean · ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (Env.closed.law_sample_seq _ fun ω => real Γ H E 𝒜 ω)).trans ?_
  rw [mean_bind]
  refine mean_congr _ fun ω _ => mean_congr _ fun y _ => ?_
  refine (congrArg (mean · ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (law_accepts H (y.1.1.rho, E y.1.1.rho) y.1.1.t y.1.2.1 y.1.2.2)).trans ?_
  rw [mean_pure]
  exact (congrArg (mean · ind) (Env.closed.law_pure _)).trans (mean_pure _ _)
/-- Wins under key number `g` are wins of the middle game. -/
theorem won_le (hC : Carries) (G : Γ.Good) (hp : p.Ok) (𝒜 : Adversary p) (g N : ℕ) :
    (mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => ind (Won Γ H E g N ω y)) ≤
      ENNReal.ofReal (middleWins G H E g N 𝒜) := by
  let _ := G.fin; let _ := G.inh
  rw [middleWins, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
  have h1 : (mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => ind (Won Γ H E g N ω y)) =
      mean (unif (Coins p × KeyDraw × (Fin N → G.Draw))) fun x =>
        mean (Env.closed.law (real Γ H E 𝒜 x.1)) fun y => ind (Won Γ H E g N x.1 y) := by
    rw [mean_unif_prod]; simp only [mean_const]
  have h2 : ∀ x : Coins p × KeyDraw × (Fin N → G.Draw), mean (Env.closed.law (do
      let y ← middle G H E g N 𝒜 x.1 x.2.1 x.2.2
      pure (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2))) ind =
      mean (Env.closed.law (middle G H E g N 𝒜 x.1 x.2.1 x.2.2)) fun y =>
        ind (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2) := fun x => by
    rw [closed_law_bind, mean_bind]
    exact mean_congr _ fun y _ => (congrArg (mean · ind) (Env.closed.law_pure _)).trans (mean_pure _ _)
  rw [h1, mean_congr _ fun x _ => (h2 x).trans (mean_split (Env.closed.law (middle G H E g N 𝒜 x.1 x.2.1 x.2.2)) _
      fun y => record Γ H E g y.2.1),
    mean_congr _ fun (x : Coins p × KeyDraw × (Fin N → G.Draw)) _ =>
      mean_split (Env.closed.law (real Γ H E 𝒜 x.1)) (fun y => Won Γ H E g N x.1 y) fun y => record Γ H E g y.2.1,
    mean_tsum, mean_tsum]
  refine ENNReal.tsum_le_tsum fun π => ?_
  obtain ⟨Θ, hΘ⟩ := hC p Γ G H E 𝒜 g N π hp
  rw [← mean_unif_equiv Θ]
  refine mean_mono _ fun x _ => ?_
  have := hΘ x
  rw [closed_pr_map, closed_pr_map] at this
  exact (ENNReal.toReal_le_toReal (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)).1 this
theorem toMiddleAll (hC : Carries) (hI : Invariant) : ToMiddleAll := by
  intro p Γ G H E 𝒜 NG N hp
  have hm : ∀ g, 0 ≤ middleWins G H E g N 𝒜 := fun g => Env.pr_nonneg _ _
  have hl : 0 ≤ luckChance Γ H E 𝒜 := Env.pr_nonneg _ _
  refine Env.closed.pr_le_ofReal (add_nonneg (sum_nonneg fun g _ => hm g) hl) ?_
  have luck_eq : ENNReal.ofReal (luckChance Γ H E 𝒜) =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => ind (Lucky Γ H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_map, mean_map]
  rw [game_mean, ENNReal.ofReal_add (sum_nonneg fun g _ => hm g) hl, ENNReal.ofReal_sum_of_nonneg fun g _ => hm g, luck_eq]
  refine le_trans ?_ (add_le_add_left (sum_le_sum fun g _ => won_le hC G hp 𝒜 g N) _)
  rw [← mean_sum, ← mean_add]
  refine mean_mono _ fun ω _ => ?_
  refine le_trans (mean_ind_mono _ (E' := fun y => (∃ g ∈ range NG, Won Γ H E g N ω y) ∨ Lucky Γ H E ω y.2.1) ?_)
    ((mean_ind_or_le _ _ _).trans (add_le_add_left (mean_ind_exists_le _ _ _) _))
  rintro y hy ⟨hv, ⟨i, hi⟩, hx, hb, hn⟩
  by_cases hL : Lucky Γ H E ω y.2.1
  · exact Or.inr hL
  have inv := (hI p Γ G H E ω hp).2 _ (real_reached 𝒜 ω y hy) hL
  have hmem : y.1.1.members ∈ y.2.1.born := by
    rw [State.stored, Option.isSome_map, Option.isSome_iff_exists] at hi
    obtain ⟨⟨j, name, v⟩, hf⟩ := hi
    have h1 := List.find?_some hf
    simp only [decide_eq_true_eq] at h1
    exact h1.2 ▸ (inv.stored j name v (List.mem_of_find?_eq_some hf)).2.2.1
  obtain ⟨g, hg⟩ := List.getElem?_of_mem hmem
  exact Or.inl ⟨g, mem_range.2 ((List.getElem?_eq_some_iff.1 hg).1.trans_le hb), hv, ⟨i, hi⟩, hx, hg, hn, hL⟩
theorem luckChance_le (hL : LuckBound) (𝒜 : Adversary p) {qG a : ℕ} (hp : p.Ok) (hb : Bounded 𝒜 qG a) :
    luckChance Γ H E 𝒜 ≤ (qG + p.N * a) * luck p := by
  have h0 : 0 ≤ ((qG : ℝ) + p.N * a) * luck p := by unfold luck; positivity
  refine Env.closed.pr_le_ofReal h0 ?_
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_le _ fun ω _ => ?_
  rw [mean_ind_true, ← Env.ofReal_pr]
  exact ENNReal.ofReal_le_ofReal (hL p Γ H E 𝒜 qG a ω hp hb)
theorem toMiddle (hA : ToMiddleAll) (hL : LuckBound) : ToMiddle := fun p Γ G H E 𝒜 NG N _ _ hp hb =>
  (hA p Γ G H E 𝒜 NG N hp).trans (add_le_add_right (luckChance_le hL 𝒜 hp hb) _)
end Gyre.Engine
