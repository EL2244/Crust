import Rime.Estimates.Model.Rows
import Rime.Estimates.Witness.Live.KeyRest
import Rime.Estimates.Witness.Live.SignBase
import Rime.Estimates.Witness.Stock.NonceA
import Rime.Estimates.Witness.Stock.NonceB
import Rime.Estimates.Witness.Stock.NonceC
namespace Rime.Estimates.Live
set_option maxRecDepth 100000
theorem stock_nonces : ∀ ρ ∈ stockRows, Zeroes (32 * ρ.V, 1) (ρ.V, 1) := by
  simp only [stockRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨nonce_0, nonce_1, nonce_2, nonce_3, nonce_4, nonce_5⟩
theorem stock_coins : ∀ ρ ∈ stockRows, Sign.Coins ρ := by decide +kernel
theorem stock_sizes : ∀ ρ ∈ rows, ρ.dist = .uniform → ρ ∈ stockRows ∧
    (1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 99 ∧ ρ.off + ρ.tilt + 1176 ≤ 0) ∧ Bare ρ ∧ 0 < ρ.K ∧ ρ.t ≤ 9 ∧ ρ.t + 1 ≤ ρ.n := fun ρ h e => by
  obtain g | s := List.mem_append.1 h
  · exact absurd e ((by decide : ∀ ρ ∈ estimateRows, ρ.dist ≠ .uniform) ρ g)
  · exact ⟨s, (by decide : ∀ ρ ∈ stockRows, (1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 99 ∧ ρ.off + ρ.tilt + 1176 ≤ 0) ∧ Bare ρ ∧ 0 < ρ.K ∧
      ρ.t ≤ 9 ∧ ρ.t + 1 ≤ ρ.n) ρ s⟩
theorem stock_good {ρ : Row} (h : ρ ∈ rows) (e : ρ.dist = .uniform) : Good ρ :=
  have s := stock_sizes ρ h e
  ⟨e ▸ trivial, stock_nonces ρ s.1, s.2.1, .inr s.2.2.1⟩
end Rime.Estimates.Live
