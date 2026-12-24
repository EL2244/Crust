import Ml87.Nilas.Proof.Steps.Splits
-- A copy of `Nilas.Proof.Steps.Chance` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # An output that the verifier passes meets the stronger test of a win -/
noncomputable section
namespace Nilas.Split
open Common ShortLived Classical Function Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {out : Output I}

theorem tests_of (h : passes γ a out ≠ 0) : TestsOK γ a out := by
  by_contra c
  refine h ?_
  rw [passes, ← mean_ind_true, verifier]
  split_ifs
  · simp only [G, fixed_seq, fixed_call, PMF.pure_bind, fixed_mapM_pure γ (fixed_accepts γ _ _), fixed_pure, mean_bind, mean_pure]
    exact le_antisymm (mean_le _ fun vs _ => (ind_neg fun ⟨⟨h1, h2, h3, h4, h5, h6, _⟩, d, x, s⟩ =>
      c ⟨⟨h1, h2, h3, h4, h5, h6⟩, d, x, s⟩).le) zero_le
  · simp [fixed_pure, ind]
theorem wins_le (g : State P I) : fixed γ (Verified.wins P I a out g) True ≤ fixed γ (Nilas.wins P I a out g) True := by
  rw [fixed_wins, fixed_jwins]
  by_cases h0 : passes γ a out = 0
  · simp [h0]
  by_cases win : out.sigs.Nodup ∧ ∃ p, Winner out g (vouchOf γ a out) p
  swap
  · rw [ind_neg win, mul_zero]; exact zero_le
  have T := tests_of γ h0
  rw [ind_pos win, mul_one]
  obtain ⟨nd, p, j, hj, k, hk, hc, hL, ha⟩ := win
  obtain ⟨x, hx⟩ := first_place γ T hj hL
  refine (passes_le γ (j := x.1) (σ := x.2) (List.mem_of_find?_eq_some hx) (by simpa using List.find?_some hx)).trans ?_
  rw [← mean_passed γ T hk hx]
  exact mean_ind_mono _ fun vs _ h => ⟨T, nd, p, k, hk, hc, h, ha⟩
end Nilas.Split

namespace Nilas.Steps
open Common Plan Split
/-- The verifier's own win is at most as likely as the stronger one. -/
theorem chance_le (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Adversary P I) :
    Verified.chance P I n 𝒜 ≤ chance P I n 𝒜 := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := le_sum_of_fixed Point.law {()} (Verified.game P I n 𝒜) (fun _ => game P I n 𝒜) fun γ => by
    have e₁ : Verified.game P I n 𝒜 = run P I n 𝒜 >>= fun x => Verified.wins P I x.1 x.2.1 x.2.2 := by
      simp only [Verified.game, run, LawfulMonad.bind_assoc, pure_bind]
    have e₂ : game P I n 𝒜 = run P I n 𝒜 >>= fun x => wins P I x.1 x.2.1 x.2.2 := by
      simp only [game, run, LawfulMonad.bind_assoc, pure_bind]
    rw [Finset.sum_singleton, e₁, e₂, ← mean_ind_true, ← mean_ind_true, Split.fixed_seq, Split.fixed_seq, mean_bind, mean_bind]
    simp only [mean_ind_true]
    exact mean_mono _ fun x _ => wins_le γ _
  simpa using this
end Nilas.Steps
