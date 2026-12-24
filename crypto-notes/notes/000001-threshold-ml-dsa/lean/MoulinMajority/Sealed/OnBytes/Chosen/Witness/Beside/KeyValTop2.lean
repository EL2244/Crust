import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.KeyValTop
/-! # The run beside a corrupt member: KeyValTop2 -/
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
theorem key_late_of' {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {key : KeyInfo}
    (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support)
    (hnofail : ∀ n < 5, ∀ j, lq g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n j ≠ .fail)
    (hstore : ∀ j, ∃ m ≤ 5, ∃ sh, Ask.store key sh ∈
      (lateAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j).1)
    (hrep : ∀ j, ∃ m ≤ 5, Ask.report key ∈ (lateAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j).1)
    (hhome : key.committee = 0) : KeyLate g T δ r N κ wd 5 key :=
  key_late_of hwd (fun n hn j => fly_of_nofail mk0 g univ _ _ hn j (hnofail n hn j))
    (fun n _ i j _ _ _ _ hi hj => align_key mk0 g univ _ _ n i j hi hj) hstore hrep hhome
end MoulinMajority.Witness.Beside
