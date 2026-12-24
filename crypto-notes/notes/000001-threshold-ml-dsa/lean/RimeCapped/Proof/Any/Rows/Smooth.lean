import RimeCapped.Proof.Any.Rows.Plan
import RimeCapped.Proof.Rows.Offers
import RimeCapped.Proof.Rows.Smooth
import RimeCapped.Proof.Rows.Tails
/-! # Good matrices, narrowing and J p_ok at the nineteen rows -/
namespace RimeCapped.Any.Rows
open Finset RimeCapped.Rows

theorem slopes : ∀ r ∈ rows, (0 < r.b1 ∧ r.b1 ≤ 1216) ∧ (0 < r.bA ∧ r.bA ≤ 64677) ∧ 0 < r.bB ∧ r.bB ≤ 64677 := by decide
theorem smooth : Smooth := fun r hr t n f => by
  obtain ⟨h1, hA, hB⟩ := slopes r hr
  exact smooth_of _ _ (le_share h1 (by norm_num) (by norm_num)) (le_share hA (by norm_num) (by norm_num))
    (le_share hB (by norm_num) (by norm_num)) le_rfl
theorem narrow : Narrow := fun r => RimeCapped.Rows.narrow r.toInts

/-- The five kinds of score (L, d0, cap, S0), each with its tilt, normaliser and number of doublings. -/
def scores : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) :=
  [((16, 4, 37, 8735), 16629648, 65037246655, 14), ((22, 6, 78, 15942), 16703172, 89814800233, 14),
   ((24, 6, 140, 31336), 16737301, 97717120515, 15), ((16, 5, 13, 2410), 16326454, 65526359195, 12),
   ((16, 4, 38, 8808), 16631516, 65051840338, 14)]
theorem scores_ok : ∀ x ∈ scores, 0 < x.1.1 ∧
    Packed.check x.1.1 (fun b => min ((min b (x.1.1 - b) - x.1.2.1) ^ 3) x.1.2.2.1) x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2 = true := by decide +kernel
theorem rows_scores : ∀ r ∈ rows, ∃ x ∈ scores, x.1 = (r.L, r.d0, r.cap, r.S0) := by decide +kernel
theorem offers_le : Offers := fun r hr t => by
  obtain ⟨⟨_, x⟩, hx, rfl⟩ := rows_scores r hr
  have h : 0 < r.L ∧ Packed.check r.L (fun b => min ((r.edge b - r.d0) ^ 3) r.cap) r.S0 x.1 x.2.1 x.2.2 = true := scores_ok _ hx
  have e : (r.L.toPNat' : ℕ) = r.L := PNat.toPNat'_coe h.1
  exact share_le (L := r.L.toPNat') (fun b => ∑ p, min ((r.edge (b p).val - r.d0) ^ 3) r.cap ≤ r.S0)
    (Packed.check_sound (sc := fun b => min ((r.edge b - r.d0) ^ 3) r.cap) (e ▸ h.2))
end RimeCapped.Any.Rows
