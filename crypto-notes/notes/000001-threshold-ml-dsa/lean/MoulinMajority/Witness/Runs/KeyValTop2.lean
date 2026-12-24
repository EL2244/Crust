import MoulinMajority.Witness.Runs.KeyValKinds
import MoulinMajority.Witness.Runs.KeyValTop
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem fly_of_nofail {G} (t : Task G) (g : Oracles) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)
    {n : ℕ} (hn : n < 5) (j : Party G) (hf : lq g t S own (keyQ t D₀) n j ≠ .fail) :
    ∃ f k, lq g t S own (keyQ t D₀) n j = .send f k := by
  have hk := kinds_lq t g S own D₀ n j
  have hna := (lateAt_every t g S own D₀ n j).2
  cases h : lq g t S own (keyQ t D₀) n j with
  | send f k => exact ⟨f, k, rfl⟩
  | done b =>
    rw [h] at hk
    have : ((keyKinds t).drop n).length = 0 := by rw [show (keyKinds t).drop n = [] from hk]; rfl
    simp [keyKinds] at this; omega
  | fail => exact absurd h hf
  | ask x k => exact absurd h (hna x k)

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
end MoulinMajority.Witness
