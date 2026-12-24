import LowerBounds.Rounds.Proof.OneOracleEvents
import LowerBounds.Rounds.Proof.Few
/-! On one member of the family, a session that signs does so at a point that a host beside the coordinator queries, or
at one that only the coordinator queries; and each host beside the coordinator lies in a share `f/(n-1)` of the
coalitions. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

theorem pr_or_le' {α : Type} [Fintype α] (E F : α → Prop) : pr (fun x => E x ∨ F x) ≤ pr E + pr F := by
  rw [pr_eq, pr_eq, pr_eq, ← avg_add]
  exact avg_mono fun x => ind_le_add fun h hn => h.resolve_right hn

theorem share_pr {α ι : Type} [Fintype α] (s : Finset ι) (c : ℝ) (A : α → Prop) (B : ι → α → Prop)
    (hpt : ∀ x, A x → c ≤ ∑ i ∈ s, ind (B i x)) : c * pr A ≤ ∑ i ∈ s, pr (B i) := by
  simp only [pr_eq]
  rw [← avg_mul_left, ← avg_sum]
  refine avg_mono fun x => ?_
  by_cases hx : A x
  · rw [ind_pos hx, mul_one]; exact hpt x hx
  · rw [ind_neg hx, mul_zero]; exact sum_nonneg fun _ _ => ind_nonneg

theorem share_pr_div {α ι : Type} [Fintype α] (s : Finset ι) (hs : (0 : ℝ) < s.card) (c : ℝ) (A : α → Prop)
    (B : ι → α → Prop) (hpt : ∀ x, A x → c * s.card ≤ ∑ i ∈ s, ind (B i x)) :
    c * pr A ≤ (∑ i ∈ s, pr (B i)) / s.card := by
  rw [le_div_iff₀ hs]
  have := share_pr s (c * s.card) A B hpt
  linarith [mul_right_comm c (pr A) (s.card : ℝ)]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D f : ℕ)

/-- The session signs, each coalition with a querier can move the signature, and a host beside the coordinator queries
the point in a useful step. -/
def famSgQ (r : Fam ℓ nb) (μ : Str 64) (ω : Ω) (H : Str 64 → W1 → Str 48) : Prop :=
  let s := S.famSetup r ω H
  let O := S.famO r ω μ H
  ∃ σ w, (S.session (r.2 μ) (fun _ _ => True) s.1.2 D).run O = some σ ∧
    (famFmt X₀ b c₀ r s.1.1).Lands (H μ) (some σ) w ∧
    (∀ F ∈ S.sets f, (∃ e ∈ (S.session (r.2 μ) (S.net.Useful D) s.1.2 D).tr O, e.2 ∈ F ∧ asPoint e.1 = some (μ, w)) →
      Moves X₀ b c₀ T (S.view F s.1) w ((famFmt X₀ b c₀ r s.1.1).chal σ.1) σ.2) ∧
    ∃ e ∈ (S.session (r.2 μ) (S.net.Useful D) s.1.2 D).tr O, e.2 ≠ S.coord ∧ asPoint e.1 = some (μ, w)

variable [Fintype Ω]

/-- **Someone or the coordinator alone.** -/
theorem fam_someone (r : Fam ℓ nb) :
    pr (fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famSignsOk X₀ b c₀ T D f r x.1 x.2.1 x.2.2) ≤
      pr (fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famSgQ X₀ b c₀ T D f r x.1 x.2.1 x.2.2) +
      pr (fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famLoneE X₀ b c₀ D r x.1 x.2.1 x.2.2) := by
  refine le_trans (pr_mono ?_) (pr_or_le' _ _)
  rintro ⟨μ, ω, H⟩ ⟨σ, w, hrun, hl, hmv, hs⟩
  by_cases hq : ∃ e ∈ (S.session (r.2 μ) (S.net.Useful D) (S.famSetup r ω H).1.2 D).tr (S.famO r ω μ H),
      e.2 ≠ S.coord ∧ asPoint e.1 = some (μ, w)
  · exact Or.inl ⟨σ, w, hrun, hl, hmv, hq⟩
  · refine Or.inr ⟨σ, w, hrun, hl, hs, fun e he hp => ?_⟩
    by_contra hne
    exact hq ⟨e, he, hne, hp⟩

/-- **Each host's share.** A session at whose point a host beside the coordinator queries gives the event of each
coalition that holds that host, and these are a share `f/(n-1)` of all. -/
theorem fam_share (hf : 0 < f) (hfn : f + 1 < n) (r : Fam ℓ nb) :
    f / (n - 1) * pr (fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famSgQ X₀ b c₀ T D f r x.1 x.2.1 x.2.2) ≤
      (∑ F ∈ S.sets f, pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
        S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2) / (S.sets f).card := by
  let G : Finset (Fin n) := univ.erase S.coord
  have hGn : G.card = n - 1 := by simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hG : (G.card : ℝ) = n - 1 := by rw [hGn, Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by rw [← hG]; exact_mod_cast (by omega : 0 < G.card)
  have hsets : (0 : ℝ) < (S.sets f).card := by
    have : (S.sets f).Nonempty := powersetCard_nonempty.2 (by change f ≤ G.card; omega)
    exact_mod_cast this.card_pos
  refine share_pr_div _ hsets _ _ _ fun x hx => ?_
  obtain ⟨μ, ω, H⟩ := x
  obtain ⟨σ, w, hrun, hl, hmv, e, he, hne, hp⟩ := hx
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  have hc : (G.card : ℝ) * ((S.sets (k + 1)).filter (e.2 ∈ ·)).card = (S.sets (k + 1)).card * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_holding G (mem_erase.2 ⟨hne, mem_univ _⟩) k
  calc ((k + 1 : ℕ) : ℝ) / (n - 1) * (S.sets (k + 1)).card = ((S.sets (k + 1)).filter (e.2 ∈ ·)).card := by
        have hc' := hc
        rw [hG] at hc'
        rw [div_mul_eq_mul_div, div_eq_iff hn'.ne']
        linarith [hc']
    _ = ∑ F ∈ S.sets (k + 1), ind (e.2 ∈ F) := by
        rw [card_filter]; push_cast
        exact sum_congr rfl fun F _ => by unfold ind; split_ifs <;> rfl
    _ ≤ _ := sum_le_sum fun F hF => ind_mono fun h =>
        ⟨σ, w, hrun, hl, hmv F hF ⟨e, he, h, hp⟩, e, he, h, hp⟩

end Signer
end LowerBounds.Rounds
