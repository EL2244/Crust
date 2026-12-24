import RobustTables.Witness.RateRun
import RobustTables.Proof.Rate

/-! # The claims on the rate, on both rows -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables Finset Firm
open MoulinCores (bits)
open scoped ENNReal

/-- **On both rows the counts have content.** Take 4 holders beside 1 or 25 beside 8 at `ε = 2^-256`, any cheaters with at most `2^20` calls of each kind for each word, any sampler, a usable key that passes its
test, and `n ≤ 2^30` steps under a cap of `36 n` or more attempts. Under the rule with lists of three positions, cheaters take at most 140 passes from the mean, beside lists with no pick, and
`2^30` steps give at least `2^21` passes in the mean. Under the capped rule `s` passes spend at most `(s + 140)/0.56` listed attempts, and `1/0.56` more for each skipped attempt. The constants are
those of `f = 8`. Passes are verdicts and no signatures. -/
def RateOnRows : Prop := ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p),
  (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ ∀ (C C' : Finset p.Party) (Z : X.Cheats) (Q n : ℕ) (msg : Books p → Bytes) (ν : Shares → PMF Pair) (key : Key),
    X.Fine C C' (bits 256) → EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20) → n ≤ 2 ^ 30 → 36 * n ≤ Q → Usable key → KeyTest key.2 →
    (let μ := ran C Z C' Q ν key (rule X 1 msg) n; let passes := meanCount μ (·.count Ending.passed)
      ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.tested) ≤ passes + .ofReal 0.44 * meanCount μ (·.count Ending.skipped) + 140 ∧ (n = 2 ^ 30 → 2 ^ 21 ≤ passes) ∧
        (0.6 ≤ challengeShare → .ofReal (0.279 * n - 148) ≤ passes)) ∧
    ∀ s : ℕ, let μ := ran C Z C' Q ν key (cappedRule X 1 2 s msg) n
      ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤ .ofReal (s + 140) + meanCount μ (·.count Ending.skipped)
theorem rate_on_rows_of (hP : Progress) (hT : TestedPass) (hL : ListedAttempts) (hB : FewBlank) : RateOnRows := by
  intro x hx
  obtain ⟨p, d, X, e, h⟩ := premises_met x hx
  have hf : p.f ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega
  refine ⟨p, d, X, e, h, fun C C' Z Q n msg ν key fine hZ hn cap hk ht => ⟨⟨tested_numbers_of h hf fine hZ msg hn ν hT hk,
    passes_numbers_of h hf fine hZ msg hn cap ν ht hP hT hB hk⟩, fun s => ?_⟩⟩
  exact (listed_numbers_of h hf fine hZ msg hn ν hL hk (k := 1) (by norm_num) 2 s).trans (add_le_add_left (ENNReal.ofReal_le_ofReal (by push_cast; linarith)) _)
theorem rate_on_rows : RateOnRows := rate_on_rows_of progress testedPass listedAttempts fewBlank

end RobustTables.Witness
