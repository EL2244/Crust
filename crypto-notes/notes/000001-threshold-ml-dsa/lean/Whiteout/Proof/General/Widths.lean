import Whiteout.Proof.Base.Widths
/-! # Margins of the widths -/

namespace Whiteout.General.Good
open Whiteout.Base.Good Whiteout.Smoothing

theorem class_he {σ1 σ2 kt kc : ℕ} {v1 v2 : ℝ} (h : ClassOK σ1 σ2 kt kc v1 v2) (h1 : 0 < v1)
    (h2 : 0 < v2) {he : ℕ} (hh : 1 ≤ he) (i : Ix) :
    s0Of σ1 σ2 i ^ 2 / (wt σ1 σ2 kt kc / he) + 3 ^ 2 ≤ he * sbOf σ1 σ2 kt kc i ^ 2 ∧
    widths v1 v2 i ^ 2 + (1 / 10) * (s0Of σ1 σ2 i ^ 2 / (wt σ1 σ2 kt kc / he))
      ≤ he * sbOf σ1 σ2 kt kc i ^ 2 ∧
    widths v1 v2 i ^ 2 ≤
      he * (sbOf σ1 σ2 kt kc i ^ 2 - (1 / 10) * (s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc)) := by
  have c := h.coord h1 h2 i
  have hr := c.room
  have hs := c.smooth
  have h1' : (1 : ℝ) ≤ he := by exact_mod_cast hh
  rw [div_div_eq_mul_div, mul_div_right_comm]
  change _ ∧ sOf v1 v2 i ^ 2 + _ ≤ _ ∧ sOf v1 v2 i ^ 2 ≤ _
  have hv := sq_nonneg (sOf v1 v2 i)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma hide1_anti {σ kt kt' kc : ℕ} (h : kt ≤ kt') : hide1 σ kt' kc ≤ hide1 σ kt kc :=
  Nat.div_le_div_right (Nat.sub_le_sub_left (by unfold key; gcongr) _)

lemma hide2_anti {σ kt kt' kc : ℕ} (h : kt ≤ kt') : hide2 σ kt' kc ≤ hide2 σ kt kc :=
  Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le_sub_left (by unfold key; gcongr) _)) _

lemma half_of {σ1 σ2 kt kc v1 v2 : ℕ} (a : 2 * v1 ≤ hide1 σ1 kt kc) (b : 2 * v2 ≤ hide2 σ2 kt kc)
    (i : Ix) : widths v1 v2 i ≤ sbOf σ1 σ2 kt kc i / √2 := by
  have key : ∀ v h : ℕ, 2 * v ≤ h → √(v : ℝ) ≤ √(h : ℝ) / √2 := fun v h e => by
    rw [← Real.sqrt_div (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have : (2 : ℝ) * v ≤ h := by exact_mod_cast e
    linarith
  rcases i with i | i
  · exact key _ _ a
  · exact key _ _ b

theorem rowsA_tab : ∀ kc ≤ 157, 0 < kc →
    2 * 48804521 ≤ hide1 124000 256 kc ∧ 2 * 1898144 ≤ hide2 24500 256 kc := by decide +kernel

theorem half_rowsA {kt kc : ℕ} (hkt : kt ≤ 256) (h0 : 0 < kc) (hkc : kc ≤ 157) (i : Ix) :
    widths 48804521 1898144 i ≤ sbOf 124000 24500 kt kc i / √2 := by
  have h := half_of (v1 := 48804521) (v2 := 1898144) ((rowsA_tab kc hkc h0).1.trans (hide1_anti hkt))
    ((rowsA_tab kc hkc h0).2.trans (hide2_anti hkt)) i
  simpa using h

theorem rowsB_tab : ∀ kc ≤ 132, 0 < kc →
    2 * 51657650 ≤ hide1 117000 256 kc ∧ 2 * 1819369 ≤ hide2 22000 256 kc := by decide +kernel

theorem half_rowsB {kt kc : ℕ} (hkt : kt ≤ 256) (h0 : 0 < kc) (hkc : kc ≤ 132) (i : Ix) :
    widths 51657650 1819369 i ≤ sbOf 117000 22000 kt kc i / √2 := by
  have h := half_of (v1 := 51657650) (v2 := 1819369) ((rowsB_tab kc hkc h0).1.trans (hide1_anti hkt))
    ((rowsB_tab kc hkc h0).2.trans (hide2_anti hkt)) i
  simpa using h
def Sel (SL kc he : ℕ) : Prop := kc ≤ (if kc ≤ SL then SL else 3 * SL / 4) * he
def margin (n SL : ℕ) : ℕ := (9 * 392 * min n SL + if SL < n then 19720 * n else 0) * 3 / 2
def bsig (n f SL B : ℕ) : ℕ := (49 * B - margin n SL) / (n - f)
noncomputable def wS (n SL : ℕ) : ℝ := (1536 * (min n SL : ℕ) - 1) / 1024
noncomputable def wF (n SL : ℕ) : ℝ := if SL < n then 3 * n / 2 else 1 / 19720

theorem wS_pos {n SL : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ SL) : 0 < wS n SL := by
  have : (1 : ℝ) ≤ (min n SL : ℕ) := by exact_mod_cast le_min hn hS
  unfold wS; linarith

theorem wS_ge {n SL kc he d : ℕ} (hS : 1 ≤ SL) (hd : d < 1536 * kc) (hn : kc ≤ n) (hh : 1 ≤ he)
    (hs : Sel SL kc he) : (d : ℝ) / 1024 / he ≤ wS n SL := by
  have hN : d + he ≤ 1536 * (min n SL * he) := by
    unfold Sel at hs
    split_ifs at hs with h
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hh
      have h1 : kc ≤ min n SL := le_min hn h
      have h2 : 1 * e ≤ min n SL * e := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_add]; omega
    · have hm : min n SL = SL := min_eq_right (by omega)
      have h1 : 4 * (3 * SL / 4 * he) ≤ 3 * (SL * he) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 1 * he ≤ SL * he := Nat.mul_le_mul_right _ hS
      rw [hm]; omega
  have hR : (d : ℝ) + he ≤ 1536 * ((min n SL : ℕ) * he) := by exact_mod_cast hN
  have h0 : (0 : ℝ) < he := by exact_mod_cast hh
  rw [div_le_iff₀ h0, wS]; linarith

theorem margin_ok {n f SL B : ℕ} (hf : f < n) (hB : margin n SL ≤ 49 * B) :
    ((n : ℝ) - f) * bsig n f SL B + 19720 * wF n SL + 9 * (wS n SL * 392) ≤ 49 * B := by
  have h1 : (n - f) * bsig n f SL B + margin n SL ≤ 49 * B := by
    have := Nat.mul_div_le (49 * B - margin n SL) (n - f)
    unfold bsig; omega
  have h2 : ((n : ℝ) - f) * bsig n f SL B + margin n SL ≤ 49 * B := by
    have : (((n - f) * bsig n f SL B + margin n SL : ℕ) : ℝ) ≤ ((49 * B : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub hf.le] at this
    exact this
  have h3 : 19720 * wF n SL + 9 * (wS n SL * 392) ≤ margin n SL := by
    unfold wF wS
    split_ifs with h
    · have : margin n SL = 5292 * min n SL + 29580 * n := by unfold margin; rw [if_pos h]; omega
      rw [this]; push_cast [-Nat.cast_min]; linarith
    · have : margin n SL = 5292 * min n SL := by unfold margin; rw [if_neg h]; omega
      rw [this]; push_cast [-Nat.cast_min]; linarith
  linarith

theorem Valid.dil_lt {σ1 σ2 kt kc : ℕ} (h : Valid σ1 σ2 kt kc) : dil σ1 σ2 kt kc < 1536 * kc := by
  obtain ⟨_, _, c⟩ := h; omega

end Whiteout.General.Good
