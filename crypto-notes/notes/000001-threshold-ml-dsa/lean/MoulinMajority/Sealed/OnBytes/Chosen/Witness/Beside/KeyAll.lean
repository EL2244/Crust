import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.RunScriptLate
/-! # The run beside a corrupt member: KeyAll -/
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
structure KeyEarly (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
    (κ : Party (trio 1) → PrepResult (trio 1)) : Prop where
  dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support
  long : 1 < N
  calm : Calm (.keygen 0) T δ r N
  done : ∀ j, after (.keygen 0) j (L (.keygen 0) T δ r N) = .done (κ j)
  nonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3
  zero : ∀ j c, c ∈ (trio 1).corrupt → T j c = 0 ∧ T c j = 0
def keepK (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ) (κ : Party (trio 1) → PrepResult (trio 1))
    (wd : Party (trio 1) → Vals) (j : Party (trio 1)) : OutputShares :=
  (entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)
structure KeyLate (g : Oracles) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
    (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (M : ℕ) (key : KeyInfo) : Prop where
  wide : ∀ j, wd j ∈ (fixed g drawWideMask).support
  calm : LCalm g (.keygen 0) univ (keepK T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) M
  store : ∀ j, ∃ m ≤ M, ∃ sh, Ask.store key sh ∈ (lateAt g (.keygen 0) univ (keepK T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1
  report : ∀ j, ∃ m ≤ M, Ask.report key ∈ (lateAt g (.keygen 0) univ (keepK T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1
  home : key.committee = 0
variable (g : Oracles) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1))
end MoulinMajority.Witness.Beside
