import Gyre.Band.Witness.Irregular
import Gyre.Band.Proof.Often
/-! # An accepted attempt whose band is not empty -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (View cOf viewOf offset scaled bounds)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- A wide nonce whose first coefficient lies at the lower bound, and whose others lie far from both bounds. -/
def edge : Vec 5 Fq := fun i => if i = 0 then 1568 else 4000000
/-- The view of that nonce at the zero matrix, the zero key and `D = 0`. -/
def edgeView : View := (0, edge, fun _ => 4190080)

theorem view_edge (c : Fin 256 → ℤ) : viewOf 0 0 0 0 edge 0 c = edgeView := by
  have z {n : ℕ} : scale c (modq (0 : Vec n ℤ)) = 0 := by
    funext k
    simp [scale, ringMul, modq]
  refine Prod.ext (rounded_zero _ _) (Prod.ext ?_ ?_)
  · simp [viewOf, edgeView, z]
  · funext k
    have : Mat.app 0 (fun i => (((edge i).val / 8 : ℕ) : Fq) - 523776) k = 0 := congrFun (zero_app _) k
    simp only [viewOf, edgeView, Prod.snd_zero, z, smul_zero, sub_zero, scaled, this, Pi.zero_apply, ZMod.val_zero]
    norm_num

theorem band_edge : bandZ edgeView = {0} := by
  have a : (1568 : Fq).val = 1568 := ZMod.val_cast_of_lt (a := 1568) (by norm_num [q])
  have b : (4000000 : Fq).val = 4000000 := ZMod.val_cast_of_lt (a := 4000000) (by norm_num [q])
  ext i
  rw [bandZ, mem_filter, mem_singleton]
  by_cases h : i = 0 <;> simp [edgeView, edge, h, a, b, Inside, q]

theorem low_edge {e : ℤ} (he : |e| ≤ 200704) {x : ℤ} (h1 : 4190080 - 16 * 8191 ≤ x) (h2 : x ≤ 4190080) :
    verdict 0 0 e x = some false := by
  have := Online.offset_range 0
  have := abs_le.1 he
  simp only [verdict_some, lowPart, Hints, ZMod.val_zero, abs_lt, q, Nat.cast_ofNat, if_true, Bool.false_eq_true, false_iff]
  omega

theorem shown_of {t d : Vec 6 Fq} {c : Fin 256 → ℤ} {v : View} {m : Masks}
    (h : ∃ o ∈ opened d (scale c (low t)) v m, Accepts d (scale c (low t)) v o) : (shown t c d v m).2.2 = some m.1 := by
  unfold shown
  dsimp only
  rw [if_pos h]
theorem shown_opened (t d : Vec 6 Fq) (c : Fin 256 → ℤ) (v : View) (m : Masks) :
    (shown t c d v m).2.1 = opened d (scale c (low t)) v m := by
  unfold shown
  dsimp only

/-- Under every hash and message, some accepted attempt opens a mask on its band. -/
theorem band_opens (H : Bytes → Out) (mu : Bytes) : ∃ x σ o, (x, some σ) ∈ (law (attempt (fixedHash H) 0 0 0 mu)).support ∧
    x.2.1 = some o ∧ o.1 0 ≠ none := by
  have hs : Online.Short 0 := by simp [Online.Short, size_zero]
  have hc : cover edgeView 0 = edgeView := by simp [cover]
  have hv : (4190080 : Fq).val = 4190080 := ZMod.val_cast_of_lt (a := 4190080) (by norm_num [q])
  have key (w) : ∃ o, opened 0 (scale (cOf H mu w) (low (image 0 0))) (cover edgeView 0) 0 = some o ∧ o.1 0 ≠ none ∧
      (shown (image 0 0) (cOf H mu w) 0 (cover edgeView 0) 0).2.2 = some (0 : Masks).1 := by
    have hb : Online.Bounds (cOf H mu w) 0 (image 0 0) := bounds _ hs _
    generalize cOf H mu w = c at *
    have l (k) {x : ℤ} (h1 : 4190080 - 16 * 8191 ≤ x) (h2 : x ≤ 4190080) := low_edge (hb.low k) h1 h2
    have r : bandR 0 (scale c (low (image 0 0))) edgeView = ∅ := filter_eq_empty_iff.2 fun k _ => not_not.2
      ⟨false, l k (by simp [edgeView, hv]) (by simp [edgeView, hv]), l k (by simp [edgeView, hv]) (by simp [edgeView, hv])⟩
    have cap : #(bandZ (cover edgeView 0)) + #(bandR 0 (scale c (low (image 0 0))) (cover edgeView 0)) ≤ 120 := by
      rw [hc, band_edge, r]; simp
    have t (k) : verdict ((0 : Vec 6 Fq) k) (edgeView.1 k) (scale c (low (image 0 0)) k) (edgeView.2.2 k).val = some false :=
      l k (by simp [edgeView, hv]) (by simp [edgeView, hv])
    have ok : Clear 0 (scale c (low (image 0 0))) edgeView := by
      refine ⟨fun i => ?_, fun k => t k ▸ Option.some_ne_none _, ?_⟩
      · have a : (1568 : Fq).val = 1568 := ZMod.val_cast_of_lt (a := 1568) (by norm_num [q])
        have b : (4000000 : Fq).val = 4000000 := ZMod.val_cast_of_lt (a := 4000000) (by norm_num [q])
        by_cases h : i = 0 <;> simp [edgeView, edge, h, a, b, Inside, q]
      · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ h => ?_)).trans_le (Nat.zero_le _)
        cases (t k).symm.trans h
    refine ⟨_, if_pos cap, ?_, shown_of (accepts_of_clear ok cap)⟩
    dsimp only
    rw [hc, band_edge, if_pos (mem_singleton_self _)]
    exact Option.some_ne_none _
  have mem : tryOut H 0 0 0 mu 0 edge 0 ∈ (law (attempt (fixedHash H) 0 0 0 mu)).support := by
    simp only [law_attempt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, _,
      PMF.mem_support_uniformOfFintype _, rfl⟩
  unfold tryOut at mem
  dsimp only at mem
  generalize Online.rounded 0 (scaled 0 edge 0 0) 0 = w at mem
  obtain ⟨o, h1, h2, h3⟩ := key w
  rw [view_edge, signature_eq 0 _ h3] at mem
  exact ⟨_, _, o, mem, (shown_opened ..).trans h1, h2⟩
end Gyre.Band
