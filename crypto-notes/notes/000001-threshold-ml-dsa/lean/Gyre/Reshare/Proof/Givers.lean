import Gyre.Reshare.Givers
import Gyre.Reshare.Proof.Delivers
import Gyre.Reshare.Proof.Top
/-! # Honest givers agree, and the wider game -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- Honest givers disagree only by luck. -/
theorem disagree_lucky (G : Γ.Good) (r : Reached Γ H E ω s) (h : s.Disagree Γ H E ω) : Lucky Γ H E ω s := by
  obtain ⟨old, new, n, M, V, j, fit, h⟩ := h
  by_contra hL
  have B := (reaches p Γ G H E ω).2 _ r
  let S : Finset (Party p) := {i | (i, ((⟨.reshare old new, n⟩ : Task p), M), Statement.shares V []) ∈ s.said}
  rcases S.eq_empty_or_nonempty with e | ne
  · exact h ⟨0, fun k => ⟨old.com.cut_zero, fun i hi => (notMem_empty i (e ▸ mem_filter.2 ⟨mem_univ _, hi⟩)).elim⟩⟩
  obtain ⟨-, P, hP⟩ := B.fitting G hL fit ne (fun i hi => (mem_filter.1 hi).2) j
  refine h ⟨P, fun k => ⟨(hP k).1, fun i hi => ?_⟩⟩
  obtain ⟨x, -, -, hx, -⟩ := B.giver hi
  rw [(hP k).2 i (mem_filter.2 ⟨mem_univ _, hi⟩), if_neg (B.listed hx).2.2.2.1]
namespace Givers
/-- The rule for winning in the ordinary game. -/
def Wins (H : Bytes → Out) (E : Rho → Mat) (NG N : ℕ) (y : Name p × Bytes × Sig) (s : State p) : Prop :=
  Valid H (y.1.key.1, E y.1.key.1) y.1.key.2 y.2.1 y.2.2 ∧ (∃ i, (s.stored i y.1).isSome) ∧
    y.1.Fit ∧ s.Protects y.1.root ∧ ¬ s.Excused y.1.root y.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N
theorem run_mean (𝒜 : Adversary p) (φ : Coins p × (Name p × Bytes × Sig) × State p → ℝ≥0∞) :
    mean (Env.closed.law (run Γ H E 𝒜)) φ =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => φ (ω, y.1, y.2.1) := by
  refine (congrArg (mean · φ) (Env.closed.law_sample_seq _ _)).trans ?_
  rw [mean_bind]
  refine mean_congr _ fun ω _ => ?_
  refine (congrArg (mean · φ) (closed_law_bind (real Γ H E 𝒜 ω) _)).trans ?_
  rw [mean_bind]
  exact mean_congr _ fun y _ => (congrArg (mean · φ) (Env.closed.law_pure _)).trans (mean_pure _ _)
theorem game_mean (NG N : ℕ) (𝒜 : Adversary p) : Env.closed.law (game Γ H E NG N 𝒜) True =
    mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y =>
      Common.ind (Wins H E NG N y.1 y.2.1 ∨ y.2.1.Disagree Γ H E ω) := by
  rw [← mean_ind_true]
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind, run_mean]
  refine mean_congr _ fun ω _ => mean_congr _ fun y _ => ?_
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (law_accepts H (y.1.1.key.1, E y.1.1.key.1) y.1.1.key.2 y.1.2.1 y.1.2.2)).trans ?_
  rw [mean_pure]
  exact (congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)
theorem luck_mean (𝒜 : Adversary p) : ENNReal.ofReal (luckChance Γ H E 𝒜) =
    mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => Common.ind (Lucky Γ H E ω y.2.1) := by
  rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
  simp only [Env.law_map, mean_map]

theorem agree (G : Γ.Good) : Agree Γ := by
  intro p H E 𝒜 qG a hb
  refine le_trans ?_ (luckBound p Γ H E 𝒜 qG a hb)
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  rw [luck_mean, ← mean_ind_true]
  refine (congrArg (mean · Common.ind) (Env.closed.law_map _ _)).trans_le ?_
  rw [mean_map, run_mean]
  exact mean_mono _ fun ω _ => mean_mono _ fun y hy => ind_mono (disagree_lucky G (real_reached 𝒜 ω y hy))
theorem wider (Γ : Suite) : Wider Γ := by
  intro p H E 𝒜 NG N
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  refine le_trans ?_ (Env.closed.ofReal_pr (game Γ H E NG N 𝒜)).ge
  rw [Reshare.game_mean, game_mean]
  exact mean_mono _ fun ω _ => mean_mono _ fun y _ => ind_mono Or.inl
/-- A win of the wider game is a win of a middle game, or luck. -/
theorem toMiddle (hC : Carries) (G : Γ.Good) (𝒜 : Adversary p) (NG N : ℕ) :
    (World.plain H E).Pr (game Γ H E NG N 𝒜) ≤ ∑ g ∈ range NG, middleWins Γ H E G g N 𝒜 + luckChance Γ H E 𝒜 := by
  have hm : ∀ g, 0 ≤ middleWins Γ H E G g N 𝒜 := fun g => Env.pr_nonneg _ _
  have hl : 0 ≤ luckChance Γ H E 𝒜 := Env.pr_nonneg _ _
  refine Env.closed.pr_le_ofReal (add_nonneg (sum_nonneg fun g _ => hm g) hl) ?_
  rw [game_mean, ENNReal.ofReal_add (sum_nonneg fun g _ => hm g) hl, ENNReal.ofReal_sum_of_nonneg fun g _ => hm g, luck_mean]
  refine le_trans ?_ (add_le_add_left (sum_le_sum fun g _ => won_le hC G 𝒜 g N) _)
  rw [← mean_sum, ← mean_add]
  refine mean_mono _ fun ω _ => ?_
  refine le_trans (mean_ind_mono _ (E' := fun y => (∃ g ∈ range NG, Won Γ H E g N ω y) ∨ Lucky Γ H E ω y.2.1) ?_)
    ((mean_ind_or_le _ _ _).trans (add_le_add_left (mean_ind_exists_le _ _ _) _))
  rintro y hy (⟨hv, ⟨i, hi⟩, hf, hP, hx, hb, hn⟩ | h)
  swap; · exact .inr (disagree_lucky G (real_reached 𝒜 ω y hy) h)
  by_cases hL : Lucky Γ H E ω y.2.1
  · exact Or.inr hL
  have inv := (invariant p Γ G H E ω).2 _ (real_reached 𝒜 ω y hy) hL
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 hi
  have st := inv.stored i _ v (stored_mem hv') hf
  obtain ⟨g, hg⟩ := List.getElem?_of_mem st.2.2.2.2.2.1
  exact Or.inl ⟨g, mem_range.2 ((List.getElem?_eq_some_iff.1 hg).1.trans_le hb), hv, ⟨hg, hf⟩, ⟨i, hi⟩, hx, hL, hn,
    _, y.1.1.root_root, ⟨by rw [Name.root_root]; exact hg, hP.1⟩, st.2.2.2.2.2.2.1, hP⟩
theorem realizes_of (hC : Carries) : Realizes := fun p H E 𝒜 NG N qG a hb =>
  ((toMiddle hC gyreGood 𝒜 NG N).trans (add_le_add_right (luckBound p gyre H E 𝒜 qG a hb) _)).trans_eq
    (by simp only [middle_online H E _ N gyreGood (opens_of gyreGood (.refl _) fun _ _ _ => rfl)])
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L hb hL => by
  refine (h p H E 𝒜 NG N qG a hb).trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => (Online.unforgeable H E N L _ (starts H E g N 𝒜) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
end Givers
end Gyre.Reshare
