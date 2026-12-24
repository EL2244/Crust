import Ml87.Nilas.Proof.LateSplits
-- A copy of `Nilas.Proof.LateTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The win at Answer with the whole verifier, and adversaries that leak nothing -/
noncomputable section
namespace Nilas.LateSteps
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Late

section Covers
open Nilas.Split
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {out : Output I}
theorem fixed_vwins (g : Leak.Seen P I) : fixed γ (verifiedWins P I a out g) True = passes γ a out *
    ind (out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
      out.L.key j = some k.1 ∧ Unanswered a g p (vouchOf γ a out) (muF γ a out)) := by
  have hd : fixed γ (digest (hashH (IK := I.PK) (b := P.b)) (out.c.pk a) (formatted out.ctx out.M)) = .pure (muF γ a out) :=
    Hop.fixed_eval γ (noDraw_digest _ _)
  rw [Split.passes, ← mean_ind_true, ← mean_ind_true]
  simp only [verifiedWins, G, Split.fixed_seq, Split.fixed_call, hd, PMF.pure_bind, Split.fixed_pure, mean_bind, mean_pure]
  by_cases c : out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
      out.L.key j = some k.1 ∧ Unanswered a g p (vouchOf γ a out) (muF γ a out)
  · rw [ind_pos c, mul_one]
    exact congrArg _ (funext fun ok => congrArg ind (propext ⟨fun h => h.1, fun h => ⟨h, c⟩⟩))
  · rw [ind_neg c, mul_zero]
    exact le_antisymm (mean_le _ fun ok _ => (ind_neg fun h => c h.2).le) zero_le
theorem vwins_le (g : Leak.Seen P I) : fixed γ (verifiedWins P I a out g) True ≤ fixed γ (Late.wins P I a out g) True := by
  rw [fixed_vwins, fixed_lwins]
  by_cases h0 : Split.passes γ a out = 0
  · simp [h0]
  by_cases win : out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
      out.L.key j = some k.1 ∧ Unanswered a g p (vouchOf γ a out) (muF γ a out)
  swap
  · rw [ind_neg win, mul_zero]; exact zero_le
  have T := tests_of γ h0
  rw [ind_pos win, mul_one]
  obtain ⟨nd, ne, j, hj, p, k, hk, hc, hL, ha⟩ := win
  obtain ⟨x, hx⟩ := first_place γ T hj hL
  refine (passes_le γ (j := x.1) (σ := x.2) (List.mem_of_find?_eq_some hx) (by simpa using List.find?_some hx)).trans ?_
  rw [← mean_passed γ T hk hx]
  exact mean_ind_mono _ fun vs _ h => ⟨T, nd, ne, p, k, hk, hc, h, ha⟩
end Covers
theorem coversL : Late.Covers := by
  refine fun P I n => ⟨fun 𝒜 => ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_, fun 𝒜 => congrArg ENNReal.toReal ?_⟩
  · simpa using Split.le_sum_of_fixed Point.law {()} (Late.gameOf P I (verifiedWins P I) n 𝒜)
      (fun _ => Late.gameOf P I (Late.wins P I) n 𝒜) fun γ => by
        rw [Finset.sum_singleton, Leak.fixed_gameOfL, Leak.fixed_gameOfL]
        exact mean_mono _ fun x _ => vwins_le γ _
  · refine congrArg (fun p => lazy Point.law p (fun _ => none) True) ?_
    simp only [quietGame, Late.gameOf, Leak.quiet, Leak.serve_quiet, Common.via_map, bind_map_left]
end Nilas.LateSteps
