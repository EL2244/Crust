import Nunatak.Band.Proof.SignerFlat
/-! # The view is fixed on the classes of the refined view

Points with the same refined view share the high bits, the offsets, the coarse cells of both sent values, and the fine cells
on the band; so they show the same view. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

section Seen
variable {H : Bytes → Out} {mu : Bytes} {A : Mat} {s : Pair} {n : Named}

theorem div_baseZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    vZ H mu A s n ω i / 2 ^ 18 = baseZ H mu A s n ω i / 2 ^ 18 ∧
      (i ∈ (sBand H mu A s n ω).1 → vZ H mu A s n ω i / 64 = baseZ H mu A s n ω i / 64) := by
  obtain ⟨h0, h1, h2⟩ := hidZ_of H mu A s n ω i
  have hb' : baseZ H mu A s n ω i = vZ H mu A s n ω i - 8 * hidZ H mu A s n ω i := rfl
  by_cases hb : i ∈ (sBand H mu A s n ω).1
  · by_cases hf : FitsZ H mu A s n ω i
    · rw [hb', (h1 hb hf).2]; exact ⟨by omega, fun _ => by omega⟩
    · rw [hb', (h2 hb hf).2]; exact ⟨by omega, fun _ => by omega⟩
  · rw [hb', (h0 hb).2]; exact ⟨by omega, fun h => absurd h hb⟩

theorem div_baseR (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    vR H mu A s n ω k / 2 ^ 17 = baseR H mu A s n ω k / 2 ^ 17 ∧
      (k ∈ (sBand H mu A s n ω).2 → vR H mu A s n ω k / 64 = baseR H mu A s n ω k / 64) := by
  obtain ⟨h0, h1, h2⟩ := hidR_of H mu A s n ω k
  have hb' : baseR H mu A s n ω k = vR H mu A s n ω k - 16 * hidR H mu A s n ω k := rfl
  by_cases hb : k ∈ (sBand H mu A s n ω).2
  · by_cases hf : FitsR H mu A s n ω k
    · rw [hb', (h1 hb hf).2]; exact ⟨by omega, fun _ => by omega⟩
    · rw [hb', (h2 hb hf).2]; exact ⟨by omega, fun _ => by omega⟩
  · rw [hb', (h0 hb).2]; exact ⟨by omega, fun h => absurd h hb⟩

variable (hJ : n.J ≠ 2)
include hJ

theorem tops_congr {ω ω' : Draw n × Offsets} (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    topsOf (sSent H mu A s n ω') = topsOf (sSent H mu A s n ω) := by
  obtain ⟨hw, hz, hZ, hR⟩ := sKey_eq H mu A s n h
  obtain ⟨-, hoth⟩ := shared_congr hJ hw hz
  funext j
  rcases signer_cases hJ j with hj | hj
  · subst hj
    simp only [topsOf, topOf]
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · have e1 : ((sSent H mu A s n ω' (jS n)).1 i).val = vZ H mu A s n ω' i := rfl
      have e2 : ((sSent H mu A s n ω (jS n)).1 i).val = vZ H mu A s n ω i := rfl
      dsimp only
      rw [e1, e2, (div_baseZ ω' i).1, (div_baseZ ω i).1, (hZ i).2]
    · have e1 : ((sSent H mu A s n ω' (jS n)).2 k).val = vR H mu A s n ω' k := rfl
      have e2 : ((sSent H mu A s n ω (jS n)).2 k).val = vR H mu A s n ω k := rfl
      dsimp only
      rw [e1, e2, (div_baseR ω' k).1, (div_baseR ω k).1, (hR k).2]
  · simp only [topsOf, hoth j hj]

theorem band_congr {ω ω' : Draw n × Offsets} (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    sBand H mu A s n ω' = sBand H mu A s n ω := by
  obtain ⟨hw, hz, -, -⟩ := sKey_eq H mu A s n h
  simp only [sBand, bandAt, (shared_congr hJ hw hz).1, tops_congr hJ h]

theorem fines_congr {ω ω' : Draw n × Offsets} (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    finesOf (sShared H mu A s n ω') (sSent H mu A s n ω') = finesOf (sShared H mu A s n ω) (sSent H mu A s n ω) := by
  obtain ⟨hw, hz, hZ, hR⟩ := sKey_eq H mu A s n h
  obtain ⟨hsh, hoth⟩ := shared_congr hJ hw hz
  have hb := band_congr hJ h
  funext j
  simp only [finesOf]
  rw [show bandAt (sShared H mu A s n ω') (sSent H mu A s n ω') = sBand H mu A s n ω' from rfl,
    show bandAt (sShared H mu A s n ω) (sSent H mu A s n ω) = sBand H mu A s n ω from rfl, hb]
  rcases signer_cases hJ j with hj | hj
  · subst hj
    simp only [fineOf]
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · dsimp only
      split_ifs with hi
      · have e1 : ((sSent H mu A s n ω' (jS n)).1 i).val = vZ H mu A s n ω' i := rfl
        have e2 : ((sSent H mu A s n ω (jS n)).1 i).val = vZ H mu A s n ω i := rfl
        have hi' : i ∈ (sBand H mu A s n ω').1 := by rw [hb]; exact hi
        rw [e1, e2, show (2 : ℕ) ^ 6 = 64 by norm_num, (div_baseZ ω' i).2 hi', (div_baseZ ω i).2 hi, (hZ i).2]
      · rfl
    · dsimp only
      split_ifs with hk
      · have e1 : ((sSent H mu A s n ω' (jS n)).2 k).val = vR H mu A s n ω' k := rfl
        have e2 : ((sSent H mu A s n ω (jS n)).2 k).val = vR H mu A s n ω k := rfl
        have hk' : k ∈ (sBand H mu A s n ω').2 := by rw [hb]; exact hk
        rw [e1, e2, show (2 : ℕ) ^ 6 = 64 by norm_num, (div_baseR ω' k).2 hk', (div_baseR ω k).2 hk, (hR k).2]
      · rfl
  · rw [hoth j hj]

/-- The view of the ideal run through the test's shared values and the sent values. -/
theorem flatSeen_eq (ω : Draw n × Offsets) :
    flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2 =
      ⟨(sView H mu A s n ω).1, ω.2, (sender n.J).map (topsOf (sSent H mu A s n ω)), sBand H mu A s n ω,
        if members (sBand H mu A s n ω) ≤ 190 then
          (sender n.J).map (finesOf (sShared H mu A s n ω) (sSent H mu A s n ω)) else none,
        decide (Accepts (sShared H mu A s n ω) (topsOf (sSent H mu A s n ω))
          (finesOf (sShared H mu A s n ω) (sSent H mu A s n ω)))⟩ := by
  simp only [flatSeen, if_neg hJ, shownOf_eq]
  rfl

/-- **The view is fixed on classes.** -/
theorem seen_congr {ω ω' : Draw n × Offsets} (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    flatSeen H mu A (image A s) n (sView H mu A s n ω') ω'.2 = flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2 := by
  obtain ⟨hw, hz, -, -⟩ := sKey_eq H mu A s n h
  rw [flatSeen_eq hJ, flatSeen_eq hJ, hw, hz, band_congr hJ h, tops_congr hJ h, fines_congr hJ h,
    (shared_congr hJ hw hz).1]

end Seen
end Nunatak.Band
