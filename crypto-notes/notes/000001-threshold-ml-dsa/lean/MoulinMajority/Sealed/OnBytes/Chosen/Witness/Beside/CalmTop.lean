import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.KeyVal
/-! # The run beside a corrupt member: CalmTop -/
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}
theorem KeyEarly.of {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ} {κ : Party (trio 1) → PrepResult (trio 1)}
    (dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) (long : 1 < N)
    (done : ∀ j, after (.keygen 0) j (L (.keygen 0) T δ r N) = .done (κ j))
    (first : ∀ n < N, ∀ j κ', after (.keygen 0) j (L (.keygen 0) T δ r n) ≠ .done κ')
    (nonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) (zero : ∀ j c, c ∈ (trio 1).corrupt → T j c = 0 ∧ T c j = 0) : KeyEarly T δ r N κ :=
  ⟨dith, long, calm_of_done _ T δ r rfl κ (fun j _ => done j) (fun n hn j _ => first n hn j) fun _ _ _ _ _ _ hm => entry_earlyC _ T δ r zero hm, done, nonce, zero⟩
end MoulinMajority.Witness.Beside
