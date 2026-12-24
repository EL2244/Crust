import Freshet.Proof.Core.NoReuse
import Freshet.Proof.Core.BadD
import Freshet.Proof.Core.BadB
/-! # Consent at binding and at the answer, from the bounds on the bad states and the guessed slots

`BoundBind` follows from the chain and the two bounds on bad states. `BoundAnswer` follows from the split, the same, and a
bound for each guessed slot. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal

/-- The bound on the bad states of the game that draws at binding. -/
def BadDBound : Prop := ∀ (S : Signer) (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) →
  badD o₀ 𝒜 ≤ ENNReal.ofReal (3 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384)
/-- The bound on the bad states and clashes of the game that reads `H` at showing. -/
def BadBBound : Prop := ∀ (S : Signer) (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) →
  badB o₀ 𝒜 ≤ ENNReal.ofReal (overBudget S + 11 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384 +
    (q + 9 * S.cap + 16) ^ 2 / 2 ^ 512)
/-- The bound for a win that reuses slot `n`'s unanswered binding. -/
def GuessBound : Prop := ∀ (S : Signer) (W : Widths) (eS μ e δ : ℝ), S.Fit W eS μ → 0 ≤ e → ImageNear S e δ → 0 ≤ δ →
  ∀ (𝒜 : Adversary S) (q : ℕ) (o₀ : S.Off), (∀ a, (𝒜 a).Calls Move.isHash q) → ∀ n < S.cap,
  Pr (gameE S (reuseAt n) 𝒜) ≤ (1 + e) * shortBound S W eS μ q (embedAt o₀ n 𝒜) + δ + overBudget S + small S q

/-- **Consent at binding**, from the bounds on the bad states. -/
theorem boundBind_of (hD : BadDBound) (hB : BadBBound) : BoundBind := by
  intro S W eS μ fit 𝒜 q o₀ hq
  exact (chance_consentBind_le 𝒜).trans (noReuse_le W eS μ fit 𝒜 q o₀ hq (hD S o₀ 𝒜 q hq) (hB S o₀ 𝒜 q hq))

/-- **Consent at the answer**, from the bounds on the bad states and the bound for each guessed slot. -/
theorem boundAnswer_of (hD : BadDBound) (hB : BadBBound) (hG : GuessBound) : BoundAnswer := by
  intro S W eS μ e δ fit he hnear hδ 𝒜 q o₀ hq
  refine (chance_consentAnswer_le 𝒜).trans ?_
  have h0 := noReuse_le W eS μ fit 𝒜 q o₀ hq (hD S o₀ 𝒜 q hq) (hB S o₀ 𝒜 q hq)
  have h1 : ∑ n ∈ range S.cap, Pr (gameE S (reuseAt n) 𝒜) ≤
      ∑ n ∈ range S.cap, ((1 + e) * shortBound S W eS μ q (embedAt o₀ n 𝒜) + δ + (overBudget S + small S q)) :=
    Finset.sum_le_sum fun n hn => by
      have := hG S W eS μ e δ fit he hnear hδ 𝒜 q o₀ hq n (Finset.mem_range.1 hn); linarith
  calc Pr (gameE S noReuse 𝒜) + ∑ n ∈ range S.cap, Pr (gameE S (reuseAt n) 𝒜)
      ≤ (shortBound S W eS μ q (embed o₀ 𝒜) + overBudget S + small S q) +
          ∑ n ∈ range S.cap, ((1 + e) * shortBound S W eS μ q (embedAt o₀ n 𝒜) + δ + (overBudget S + small S q)) :=
        add_le_add h0 h1
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem badDBound : BadDBound := fun S o₀ 𝒜 q hq => badD_le_small3 o₀ 𝒜 q hq
theorem badBBound : BadBBound := fun S o₀ 𝒜 q hq => badB_le_small o₀ 𝒜 q hq

/-- **Consent at binding.** -/
theorem boundBind : BoundBind := boundBind_of badDBound badBBound

/-- **Consent at the answer**, from the bound for each guessed slot. -/
theorem boundAnswer_of_guess (hG : GuessBound) : BoundAnswer := boundAnswer_of badDBound badBBound hG
end Freshet.Core.Games
