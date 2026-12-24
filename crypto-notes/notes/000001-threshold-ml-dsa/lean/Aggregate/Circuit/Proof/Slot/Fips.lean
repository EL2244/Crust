import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Compact.Top
import Aggregate.Circuit.Proof.Slot.Helpers
import Aggregate.Circuit.Statement.SlotMeaning

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

theorem glue_nibs (z : ℕ → W) (hG : GlueT z) (g : ℕ) (hg : g < 96) (e : Fin 16) :
    nRow1 (nib (z (jw g)) e) (nib (z (mw g)) e) (nib (z (cw g)) e) ∧
    nRow2 (nib (z (jw g)) e) (nib (z (mw g)) e) (nib (z (cw g)) e) := by
  obtain ⟨h1, h2⟩ := hG
  refine ⟨(row1_iff _ _ _).1 (h1 g hg) e, ?_⟩
  obtain ⟨ha, hb⟩ := (row2_iff _ _ _ _ _ _).1 (h2 (g / 2) (by omega))
  rcases Nat.mod_two_eq_zero_or_one g with h | h
  · have : 2 * (g / 2) = g := by omega
    rw [this] at ha; exact ha e
  · have : 2 * (g / 2) + 1 = g := by omega
    rw [this] at hb; exact hb e

theorem glue_xk (z : ℕ → W) (hG : GlueT z) : ∀ k n, k < 6 → n < 256 → xB z k n = true → kP z k n = 0 := by
  intro k n hk hn hx
  obtain ⟨h1, h2⟩ := glue_nibs z hG (16 * k + n / 16) (by omega) ⟨n % 16, Nat.mod_lt _ (by norm_num)⟩
  exact (nib_sound _ _ _ h1 h2).1 hx

theorem laneT_nib (z : ℕ → W) (hG : GlueT z) (w : Fin 6 → Fin 256 → ℤ) (hw : Agrees z w) (g : Fin 96) (e : Fin 16) :
    ((nib (laneT z g) e).val : ℤ) =
      useHint (hB z ⟨g / 16, by omega⟩ ⟨16 * (g % 16) + e, by omega⟩) (w ⟨g / 16, by omega⟩ ⟨16 * (g % 16) + e, by omega⟩) := by
  have hg : 16 * ((g : ℕ) / 16) + (16 * ((g : ℕ) % 16) + e) / 16 = g := by omega
  have he : (16 * ((g : ℕ) % 16) + e) % 16 = e := by omega
  obtain ⟨h1, h2⟩ := glue_nibs z hG g g.isLt e
  obtain ⟨v, hv0, hv1, hr⟩ := hw ⟨g / 16, by omega⟩ ⟨16 * (g % 16) + e, by omega⟩
  obtain ⟨V, hV⟩ := (v_range v).2 ⟨hv0, hv1⟩
  have hj : jN z (g / 16) (16 * (g % 16) + e) = nib (z (jw g)) e := by
    unfold jN; rw [hg]; congr 1; exact Fin.ext he
  have hm : mN z (g / 16) (16 * (g % 16) + e) = nib (z (mw g)) e := by
    unfold mN; rw [hg]; congr 1; exact Fin.ext he
  unfold kP xB at hr
  simp only [hj, hm] at hr
  rw [← hV] at hr
  have := (coeff_sound _ _ _ V _ h1 h2 hr).2
  unfold laneT
  rw [nib_w1, this]
  unfold hB
  simp only [hm]

theorem w1B_eq (z : ℕ → W) (hG : GlueT z) (w : Fin 6 → Fin 256 → ℤ) (hw : Agrees z w) :
    w1B z = w1Encode fun k n => useHint (hB z k n) (w k n) := by
  apply ext_getD _ _ (by rw [w1B, lanesBytes_length, w1Encode_length])
  intro p hp
  rw [w1B, lanesBytes_length] at hp
  have hb := w1Encode_byte (fun k n => useHint (hB z k n) (w k n)) (fun _ _ => useHint_range _ _)
    ⟨p / 128, by omega⟩ ⟨p % 128, by omega⟩
  have e : 128 * (p / 128) + p % 128 = p := by omega
  simp only [e] at hb
  have n0 := laneT_nib z hG w hw ⟨p / 8, by omega⟩ ⟨2 * (p % 8), by omega⟩
  have n1 := laneT_nib z hG w hw ⟨p / 8, by omega⟩ ⟨2 * (p % 8) + 1, by omega⟩
  have e1 : p / 8 / 16 = p / 128 := by omega
  have e2 : 16 * (p / 8 % 16) + 2 * (p % 8) = 2 * (p % 128) := by omega
  have e3 : 16 * (p / 8 % 16) + (2 * (p % 8) + 1) = 2 * (p % 128) + 1 := by omega
  simp only [e1, e2, e3] at n0 n1
  rw [← n0, ← n1] at hb
  rw [w1B, lanesBytes_getD _ _ _ hp, wordBytes_getD _ _ (by omega)]
  have f0 : 4 * (2 * (p % 8)) = 8 * (p % 8) := by omega
  have f1 : 4 * (2 * (p % 8) + 1) = 8 * (p % 8) + 4 := by omega
  simp only [nib, Nib.val, f0, f1, Nat.add_assoc, Nat.reduceAdd] at hb ⊢
  omega

end Aggregate.Circuit.Rounds.Circ.Slot
