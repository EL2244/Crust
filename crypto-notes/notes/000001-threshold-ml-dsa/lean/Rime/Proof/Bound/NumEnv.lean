import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hybrids.TNSound2
import Rime.Proof.Lemmas.Hybrids.TNSound3
open Rime.Lemmas
noncomputable section
namespace Rime.Num
open Real
open Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.RenyiNumbers (ratF rup rdn le_rup rdn_le affine_le phi_le_exp)

def c0 : ℚ := 7978847 / 20000000
def cellOk (p : CP) (l τ lo hi : ℚ) : Bool :=
  let a0 := rup (p.g * p.L / 2 - p.L - p.g * p.L ^ 2 / (lo * hi)); let a1 := rup (p.g * p.L ^ 2 / (2 * (lo * hi) ^ 2) - p.g / 8 - l)
  decide (0 < lo ∧ 3 ≤ cKLo p hi ∧ 0 ≤ cUl p lo ∧ 0 ≤ cUh p hi ^ 2 - 3 * cUl p lo ^ 4 + 15 * cUh p hi ^ 6 ∧
    cC p lo hi * c0 ≤ expLowZ (rdn (τ - max (a0 + a1 * lo ^ 2) (a0 + a1 * hi ^ 2))))
def firstOk (p : CP) (τ hi : ℚ) : Bool :=
  decide (3 ≤ cKLo p hi ∧ cC0 p hi * c0 ≤ expLowZ (rdn (τ + cKLo p hi ^ 2 / 2 + p.L)))
def chainOk (p : CP) (l τ : ℚ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, j :: r => cellOk p l τ (i / 2 ^ 16) (j / 2 ^ 16) && chainOk p l τ j r
abbrev gAt (p : CP) (b : ℝ) : ℝ := Renyi.Resp.gPlus p.g p.a b (Renyi.Resp.kappa (exp p.L) b) (exp p.L)
variable {p : CP} (hp : p.Sound) (hL : 0 < p.L) {l τ lo hi : ℚ} {b : ℝ}
include hp hL

theorem ratF_cell (hlo0 : 0 < lo) (h3 : 3 ≤ cKLo p hi) (hul0 : 0 ≤ cUl p lo)
    (hB0 : 0 ≤ cUh p hi ^ 2 - 3 * cUl p lo ^ 4 + 15 * cUh p hi ^ 6) (hlo : (lo : ℝ) ≤ b) (hhi : b ≤ hi) :
    ratF (kgT p.g p.L b) (p.a * bgT p.g b) ≤ (cC p lo hi : ℝ) := by
  have hlo0' : (0 : ℝ) < lo := by exact_mod_cast hlo0
  have hb : 0 < b := hlo0'.trans_le hlo
  have hg0 : (0 : ℝ) < p.g := by exact_mod_cast hp.g0
  have hg1 : (p.g : ℝ) ≤ 1 := by exact_mod_cast hp.g1
  have hsg := Real.sqrt_pos.2 hg0
  have hsg1 : √(p.g : ℝ) ≤ 1 := by rw [Real.sqrt_le_one]; exact hg1
  have ha0 : (0 : ℝ) ≤ p.a := by exact_mod_cast hp.a0
  have hkLo := kLo_le p hp hb hhi h3 hL
  have hk3' : (3 : ℝ) ≤ cKLo p hi := by exact_mod_cast h3
  have hk0 : 0 < kgT p.g p.L b := by linarith
  have hkHi := kg_le_kHi p hp hlo0' hlo hk0 hL
  have huh : (kgT p.g p.L b)⁻¹ ≤ (cUh p hi : ℝ) := by
    have : (((1 / cKLo p hi : ℚ)) : ℝ) ≤ cUh p hi := by unfold cUh; exact_mod_cast le_rup _
    refine le_trans ?_ this
    push_cast; rw [one_div]; exact inv_anti₀ (by linarith) hkLo
  have hul : (cUl p lo : ℝ) ≤ (kgT p.g p.L b)⁻¹ := by
    have : (cUl p lo : ℝ) ≤ ((1 / cKHi p lo : ℚ) : ℝ) := by unfold cUl; exact_mod_cast rdn_le _
    refine this.trans ?_
    push_cast; rw [one_div]; exact inv_anti₀ hk0 hkHi
  have hbg1 : b ≤ bgT p.g b := by
    unfold bgT; rw [le_div_iff₀ hsg]; nlinarith
  have hbg2 : bgT p.g b ≤ (cBh p hi : ℝ) := by
    unfold bgT cBh; push_cast
    exact div_le_div₀ (hb.trans_le hhi).le hhi (by exact_mod_cast hp.sg0) hp.lo
  have hv : (kgT p.g p.L b + p.a * bgT p.g b)⁻¹ ≤ (rup (1 / (cKLo p hi + p.a * lo)) : ℝ) := by
    have : ((1 / (cKLo p hi + p.a * lo) : ℚ) : ℝ) ≤ rup (1 / (cKLo p hi + p.a * lo)) := by exact_mod_cast le_rup _
    refine le_trans ?_ this
    push_cast; rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have : (p.a : ℝ) * lo ≤ p.a * bgT p.g b := mul_le_mul_of_nonneg_left (hlo.trans hbg1) ha0
    linarith
  have hul0' : (0 : ℝ) ≤ cUl p lo := by exact_mod_cast hul0
  have hB0' : (0 : ℝ) ≤ (cUh p hi : ℝ) ^ 2 - 3 * (cUl p lo : ℝ) ^ 4 + 15 * (cUh p hi : ℝ) ^ 6 := by exact_mod_cast hB0
  unfold ratF cC
  push_cast at hv ⊢
  have hs0 : 0 ≤ (p.a : ℝ) * bgT p.g b := mul_nonneg ha0 (hb.le.trans hbg1)
  have hsb : (p.a : ℝ) * bgT p.g b ≤ p.a * cBh p hi := mul_le_mul_of_nonneg_left hbg2 ha0
  have hu0 : 0 < (kgT p.g p.L b)⁻¹ := inv_pos.mpr hk0
  generalize (kgT p.g p.L b)⁻¹ = u at hu0 huh hul ⊢
  generalize (p.a : ℝ) * bgT p.g b = s at hs0 hsb hv
  have p3 := pow_le_pow_left₀ hu0.le huh 3
  have p6 := pow_le_pow_left₀ hu0.le huh 6
  have p7 := pow_le_pow_left₀ hu0.le huh 7
  have p2 := pow_le_pow_left₀ hu0.le huh 2
  have p4 := pow_le_pow_left₀ hul0' hul 4
  have q5 : 0 ≤ u ^ 5 := by positivity
  have hB : u ^ 2 - 3 * u ^ 4 + 15 * u ^ 6 ≤ (cUh p hi : ℝ) ^ 2 - 3 * cUl p lo ^ 4 + 15 * cUh p hi ^ 6 := by linarith
  have m1 := mul_le_mul_of_nonneg_left hB hs0
  have m2 := mul_le_mul_of_nonneg_right hsb hB0'
  linarith

theorem ratF_first (h3 : 3 ≤ cKLo p hi) (hb : 0 < b) (hhi : b ≤ hi) : ratF (kgT p.g p.L b) (p.a * bgT p.g b) ≤ (cC0 p hi : ℝ) := by
  have hg0 : (0 : ℝ) < p.g := by exact_mod_cast hp.g0
  have hsg := Real.sqrt_pos.2 hg0
  have ha0 : (0 : ℝ) ≤ p.a := by exact_mod_cast hp.a0
  have hkLo := kLo_le p hp hb hhi h3 hL
  have hk3' : (3 : ℝ) ≤ cKLo p hi := by exact_mod_cast h3
  have hk0 : 0 < kgT p.g p.L b := by linarith
  have huh : (kgT p.g p.L b)⁻¹ ≤ (cUh p hi : ℝ) := by
    have : (((1 / cKLo p hi : ℚ)) : ℝ) ≤ cUh p hi := by unfold cUh; exact_mod_cast le_rup _
    refine le_trans ?_ this
    push_cast; rw [one_div]; exact inv_anti₀ (by linarith) hkLo
  have hbg2 : bgT p.g b ≤ (cBh p hi : ℝ) := by
    unfold bgT cBh; push_cast
    exact div_le_div₀ (hb.trans_le hhi).le hhi (by exact_mod_cast hp.sg0) hp.lo
  have hs0 : 0 ≤ (p.a : ℝ) * bgT p.g b := mul_nonneg ha0 (div_nonneg hb.le hsg.le)
  have hsb : (p.a : ℝ) * bgT p.g b ≤ p.a * cBh p hi := mul_le_mul_of_nonneg_left hbg2 ha0
  have hv : (kgT p.g p.L b + p.a * bgT p.g b)⁻¹ ≤ (kgT p.g p.L b)⁻¹ := inv_anti₀ hk0 (by linarith)
  unfold ratF cC0
  push_cast
  have hu0 : 0 < (kgT p.g p.L b)⁻¹ := inv_pos.mpr hk0
  generalize (kgT p.g p.L b)⁻¹ = u at hu0 huh hv ⊢
  generalize (p.a : ℝ) * bgT p.g b = s at hs0 hsb hv ⊢
  have p3 := pow_le_pow_left₀ hu0.le huh 3
  have p6 := pow_le_pow_left₀ hu0.le huh 6
  have p7 := pow_le_pow_left₀ hu0.le huh 7
  have p2 := pow_le_pow_left₀ hu0.le huh 2
  have q4 : 0 ≤ u ^ 4 := by positivity
  have q5 : 0 ≤ u ^ 5 := by positivity
  have hB : u ^ 2 - 3 * u ^ 4 + 15 * u ^ 6 ≤ (cUh p hi : ℝ) ^ 2 + 15 * cUh p hi ^ 6 := by linarith
  have hB0 : (0 : ℝ) ≤ (cUh p hi : ℝ) ^ 2 + 15 * cUh p hi ^ 6 := by positivity
  have m1 := mul_le_mul_of_nonneg_left hB hs0
  have m2 := mul_le_mul_of_nonneg_right hsb hB0
  linarith

theorem gAt_le {C y : ℚ} (h3 : 3 ≤ cKLo p hi) (hb : 0 < b) (hhi : b ≤ hi) (hC : ratF (kgT p.g p.L b) (p.a * bgT p.g b) ≤ C)
    (hy : C * c0 ≤ expLowZ (rdn y)) : gAt p b ≤ exp (y - kgT p.g p.L b ^ 2 / 2 - p.L) := by
  have hk3' : (3 : ℝ) ≤ cKLo p hi := by exact_mod_cast h3
  have hk0 : 0 < kgT p.g p.L b := by linarith [kLo_le p hp hb hhi h3 hL]
  have h1 : (C : ℝ) * (7978847 / 20000000) ≤ exp (y : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hy; unfold c0 at this; push_cast at this
    exact this.trans ((expLowZ_le _).trans (exp_le_exp.2 (by exact_mod_cast rdn_le y)))
  refine (gPlus_le (by exact_mod_cast hp.g0) (by exact_mod_cast hp.a0) hb hk0).trans (le_trans ?_ (FC_le h1))
  exact mul_le_mul_of_nonneg_left hC (div_nonneg (RenyiNumbers.phi_pos _).le (exp_pos _).le)

theorem cell_sound (h : cellOk p l τ lo hi = true) (hlo : (lo : ℝ) ≤ b) (hhi : b ≤ hi) : gAt p b ≤ exp (τ + l * b ^ 2) := by
  simp only [cellOk, decide_eq_true_eq] at h
  obtain ⟨h0, h3, hu, hB, hy⟩ := h
  have hlo0' : (0 : ℝ) < lo := by exact_mod_cast h0
  have hb : 0 < b := hlo0'.trans_le hlo
  have hg0 : (0 : ℝ) < p.g := by exact_mod_cast hp.g0
  refine (gAt_le hp hL h3 hb hhi (ratF_cell hp hL h0 h3 hu hB hlo hhi) hy).trans (exp_le_exp.2 ?_)
  set a0 := rup (p.g * p.L / 2 - p.L - p.g * p.L ^ 2 / (lo * hi)) with ha0
  set a1 := rup (p.g * p.L ^ 2 / (2 * (lo * hi) ^ 2) - p.g / 8 - l) with ha1
  set m := max (a0 + a1 * lo ^ 2) (a0 + a1 * hi ^ 2) with hm
  have E1 : (a0 : ℝ) + a1 * lo ^ 2 ≤ m + 0 * lo ^ 2 := by
    have : a0 + a1 * lo ^ 2 ≤ m := le_max_left ..
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; linarith
  have E2 : (a0 : ℝ) + a1 * hi ^ 2 ≤ m + 0 * hi ^ 2 := by
    have : a0 + a1 * hi ^ 2 ≤ m := le_max_right ..
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; linarith
  have E := affine_le E1 E2 (pow_le_pow_left₀ hlo0'.le hlo 2) (pow_le_pow_left₀ hb.le hhi 2)
  have A0 : (p.g : ℝ) * p.L / 2 - p.L - p.g * p.L ^ 2 / (lo * hi) ≤ a0 := by
    have := (Rat.cast_le (K := ℝ)).mpr ((le_rup _).trans ha0.ge); push_cast at this; exact this
  have A1 : (p.g : ℝ) * p.L ^ 2 / (2 * (lo * hi) ^ 2) - p.g / 8 - l ≤ a1 := by
    have := (Rat.cast_le (K := ℝ)).mpr ((le_rup _).trans ha1.ge); push_cast at this; exact this
  have A1' := mul_le_mul_of_nonneg_right A1 (sq_nonneg b)
  have hc : (0 : ℝ) < lo * hi := mul_pos hlo0' (hb.trans_le hhi)
  have T := T_ineq (L := (p.L : ℝ)) hb hc
  have hks := kgT_sq (g := (p.g : ℝ)) (L := p.L) hg0.le hb
  have r1 : (p.g : ℝ) * p.L ^ 2 / (lo * hi) = p.g * (p.L ^ 2 / (lo * hi)) := by ring
  have r2 : ((p.g : ℝ) * p.L ^ 2 / (2 * (lo * hi) ^ 2) - p.g / 8 - l) * b ^ 2
      = p.g / 2 * (p.L ^ 2 / (lo * hi) ^ 2 * b ^ 2) - p.g / 8 * b ^ 2 - l * b ^ 2 := by field_simp
  have gT := mul_le_mul_of_nonneg_left T hg0.le
  clear_value m a0 a1
  push_cast
  rw [hks]; nlinarith

theorem first_sound (hl : 0 ≤ l) (h : firstOk p τ hi = true) (hb : 0 < b) (hhi : b ≤ hi) : gAt p b ≤ exp (τ + l * b ^ 2) := by
  simp only [firstOk, decide_eq_true_eq] at h
  refine (gAt_le hp hL h.1 hb hhi (ratF_first hp hL h.1 hb hhi) h.2).trans (exp_le_exp.2 ?_)
  have h3 : (3 : ℝ) ≤ cKLo p hi := by exact_mod_cast h.1
  have := pow_le_pow_left₀ (by linarith) (kLo_le p hp hb hhi h.1 hL) 2
  have : (0 : ℝ) ≤ l * b ^ 2 := mul_nonneg (by exact_mod_cast hl) (sq_nonneg b)
  push_cast; linarith

theorem chain_sound : ∀ (r : List ℕ) (i : ℕ), chainOk p l τ i r = true → ∀ b : ℝ, (((i : ℚ) / 2 ^ 16 : ℚ) : ℝ) < b →
    b ≤ (((r.getLastD i : ℕ) / 2 ^ 16 : ℚ) : ℝ) → gAt p b ≤ exp (τ + l * b ^ 2)
  | [], i, _, b, ha, hb => absurd (ha.trans_le hb) (by simp)
  | j :: r, i, h, b, ha, hb => by
    simp only [chainOk, Bool.and_eq_true] at h
    rcases le_or_gt b (((j : ℚ) / 2 ^ 16 : ℚ) : ℝ) with hj | hj
    · exact cell_sound hp hL h.1 ha.le hj
    · exact chain_sound r j h.2 b hj (by rwa [List.getLastD_cons] at hb)
end Rime.Num
