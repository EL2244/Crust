import MoulinMajority.Counted.CombinedNumbers
import MoulinMajority.Counted.Witness.Proof.CombinedAll
/-! # Witness: the counts of the rows are met together with the hypotheses, in a setup of three parties -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Combined.Witness
open Shared.Games Shared.GamesMoulin MoulinMajority
open Cost.Data (code)
open MoulinMajority.Counted.Witness (Hyps)

theorem counts_met (m : ℕ) (hm : m ≤ 73) : ∃ (G : Setup) (k : Kit G) (D : Cost.Val → PMF ℤ),
    let x : Caps := ⟨2 ^ m, 2 ^ 33, 1 / 2 ^ 1000⟩
    Hyps k D x ∧ OnBytes.Caps k x.M ∧ Numbers.Within G x m ∧ G.n = 3 ∧ Nonempty (ℕ → Search G) := by
  obtain ⟨G, k, D, -, -, -, -, n, -, -, ⟨c1, c2, c3, c4, -, c6⟩, ⟨z⟩, -, H⟩ := claims.1.2.1
  have : 2 ^ m ≤ 2 ^ 73 := Nat.pow_le_pow_right (by decide) hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := H (2 ^ 33) (by norm_num)
  exact ⟨G, k, D, ⟨h1, h2, h3, by dsimp only at h4 ⊢; omega, h5⟩, ⟨c1, c2, c3, c4, this, c6⟩, ⟨by omega, le_rfl, le_rfl⟩, n, ⟨fun _ => z⟩⟩
end MoulinMajority.Counted.Combined.Witness
