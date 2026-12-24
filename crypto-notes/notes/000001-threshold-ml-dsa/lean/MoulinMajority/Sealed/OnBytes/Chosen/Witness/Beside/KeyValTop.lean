import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.WalkFirst
/-! # The run beside a corrupt member: KeyValTop -/
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
theorem key_late_of {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo}
    (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support)
    (hfly : ∀ n < M, ∀ j, ∃ f k, lq g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n j = .send f k)
    (halign : ∀ n < M, ∀ i j fi ki fj kj, lq g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n i = .send fi ki →
      lq g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n j = .send fj kj → fi.echo = fj.echo ∧ fi.spread = fj.spread)
    (hstore : ∀ j, ∃ m ≤ M, ∃ sh, Ask.store key sh ∈
      (lateAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j).1)
    (hrep : ∀ j, ∃ m ≤ M, Ask.report key ∈ (lateAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j).1)
    (hhome : key.committee = 0) : KeyLate g T δ r N κ wd M key := by
  have hold : mk0.parties = univ := trio_on_zero
  have hc := lcalm_key mk0 g (keepK T δ r N κ wd) (D mk0 T δ r N) M (by rw [hold]; exact fun n hn j _ => hfly n hn j)
    (by rw [hold]; exact fun n hn i _ j _ => halign n hn i j)
  rw [hold] at hc
  exact ⟨hwd, hc, hstore, hrep, hhome⟩
end MoulinMajority.Witness.Beside
