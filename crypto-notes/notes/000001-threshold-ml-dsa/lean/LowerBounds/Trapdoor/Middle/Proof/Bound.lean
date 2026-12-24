import LowerBounds.Trapdoor.Middle.Proof.Games
import Common.Tools.Calls
/-! # Part (b): from the games to the bound -/
noncomputable section
namespace LowerBounds.Trapdoor.Middle
open Classical Function Common

theorem games_claim : GamesClaim := fun _ _ _ _ _ _ _ hs =>
  ⟨unbounded_forges hs, inner_le, middle_le hs, game_eq⟩

theorem bound_claim : BoundClaim := by
  intro Γ X P M Salt ι _ _ _ V₁ ρ₁ V₂ ρ₂ S L D₁ D₂ G D q η δ J hs ht hδ he hJ hq hp hh
  have hf := unbounded_forges hs ht hδ
  have hc : ∀ p₁ p₂ pp, (unbounded S p₁ p₂ pp).Calls (fun _ => true) q := fun p₁ p₂ pp sk₁ sk₂ c => by
    rcases c with _ | c
    exacts [trivial, Prog.Calls.map (hq ..)]
  rcases hp (unbounded S) hc (by linarith) with h | h | ⟨i, h⟩
  · have h1 := inner_le D₁ L
    have hN : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
    have e : 1 / J = 1 / (2 * J) + 1 / (2 * J) := by field_simp; ring
    have h2 : 1 / (2 * J) ≤ (Fintype.card M + 1) / (Fintype.card Salt : ℝ) := by linarith [hh.1]
    rw [div_le_div_iff₀ (by positivity) hN] at h2
    linarith
  · linarith [middle_le hs D₂, hh.2.1]
  · rw [game_eq] at h; linarith [hh.2.2 i]

theorem bits_claim : BitsClaim := by
  intro l b salts values J hl hJ hs hv h
  have h1 : ((values : ℝ) + 1) ≤ 2 ^ (b + 1) := by exact_mod_cast hv
  have h2 : (2 : ℝ) ^ (l - 26472) ≤ 2 * J * 2 ^ (b + 1) := by
    calc (2 : ℝ) ^ (l - 26472) = salts := by rw [hs]; push_cast; rfl
      _ ≤ _ := h.trans (by gcongr)
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) hJ.ne', Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), Nat.cast_sub hl] at h3
  push_cast at h3; linarith

end LowerBounds.Trapdoor.Middle
