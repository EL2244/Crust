import RobustTables.Witness.Rows
import RobustTables.Proof.Luck

/-! # How far the count of attempts that are not clean reaches -/
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables Classical Firm Rows
open MoulinCores (bits)

/-- **On both rows the count has content under the cap `2^65`.** Take 4 holders beside 1 or 25 beside 8 at `ε = 2^-256` and the rule with one audited of 36. The mean is at most `35 f + 1` for up to
`2^51` steps beside cheaters that make no call, and for up to `2^36` steps at `2^80` calls of the oracles beside `H` and `2^80` moves. -/
theorem foul_reach : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧
    ∀ (C C' : Finset p.Party) (Z : X.Cheats) (Q k n : ℕ) (msg : Books p → Bytes) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key), X.Fine C C' (bits 256) → Q ≤ 2 ^ 65 →
      EachWord Z 0 0 0 ∧ n ≤ 2 ^ 51 ∨ (∃ c, (together C Z Q (rule X k msg) n).Calls c (2 ^ 80) (2 ^ 80)) ∧ n ≤ 2 ^ 36 →
      mean (ends C Z C' Q H ν key (rule X k msg) n) (fun r => (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ)) ≤ .ofReal (35 * p.f + 1) := by
  intro x hx
  obtain ⟨p, d, X, e, h⟩ := premises_met x hx
  have hf : p.f ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega
  exact ⟨p, d, X, e, h, fun C C' Z _ k _ msg H ν key fine hQ few => foul_reach_of fewFoul h hf C C' fine Z hQ k msg few H ν key⟩

end RobustTables.Witness
