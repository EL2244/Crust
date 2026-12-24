import Rime.Proof.Bound.NumEnv
open Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Num
open Real
open Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.LiftOpen (Qf)
open Rime.Lemmas.RenyiNumbers (rup rdn le_rup rdn_le affine_le phi phi_pos phi_shift millsLo millsHi millsLo_le le_millsHi)
open Rime.Num (c0 gAt firstOk first_sound)

def t1 {α : Type} [Field α] (u v : α) : α := u ^ 2 * v
def t3 {α : Type} [Field α] (u v : α) : α := 3 * u ^ 4 * v + 2 * u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3
def t5 {α : Type} [Field α] (u v : α) : α := 5 * u ^ 6 * v + 4 * u ^ 5 * v ^ 2 + 3 * u ^ 4 * v ^ 3 + 2 * u ^ 3 * v ^ 4 + u ^ 2 * v ^ 5
def bracket (u v s : ℝ) : ℝ := s ^ 2 * (t1 u v - t3 u v + 3 * t5 u v) + 15 * u ^ 7
theorem gPlus_le {g a L b : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (hb : 0 < b) (hk : 3 ≤ kgT g L b) :
    Renyi.Resp.gPlus g a b (Renyi.Resp.kappa (exp L) b) (exp L) ≤
      phi (kgT g L b) / exp L * bracket (kgT g L b)⁻¹ (kgT g L b + a * bgT g b)⁻¹ (a * bgT g b) := by
  have hsg : 0 < √g := sqrt_pos.2 hg
  have hs : 0 ≤ a * bgT g b := mul_nonneg ha (div_nonneg hb.le hsg.le)
  unfold Renyi.Resp.gPlus
  rw [kappa_exp hb]
  have hexp : a * b * (L / b - b / 2) + a ^ 2 * (b / √g) ^ 2 / 2 = (a * bgT g b) * kgT g L b + (a * bgT g b) ^ 2 / 2 := by
    unfold kgT bgT; field_simp
  have hk' : (L / b - b / 2) * √g = kgT g L b := rfl
  have hs' : a * (b / √g) = a * bgT g b := rfl
  rw [hexp, hk', hs', ps_eq]
  generalize kgT g L b = k at hk ⊢
  generalize a * bgT g b = s at hs ⊢
  have k0 : 0 < k := by linarith
  have v0 : 0 < (k + s)⁻¹ := inv_pos.2 (by linarith)
  have v3 : (k + s)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have m : millsHi (k + s)⁻¹ ≤ (k + s)⁻¹ - (k + s)⁻¹ ^ 3 + 3 * (k + s)⁻¹ ^ 5 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0.le v3 2) (pow_pos v0 7).le
    have p := pow_pos v0 7
    unfold millsHi; nlinarith
  have h1 : exp (s * k + s ^ 2 / 2) * Qf (k + s) ≤ phi k * ((k + s)⁻¹ - (k + s)⁻¹ ^ 3 + 3 * (k + s)⁻¹ ^ 5) := by
    have := mul_le_mul_of_nonneg_left (le_millsHi (k := k + s) (by linarith)) (exp_pos (s * k + s ^ 2 / 2)).le
    rw [← mul_assoc, phi_shift] at this
    exact this.trans (mul_le_mul_of_nonneg_left m (phi_pos _).le)
  have h2 := millsLo_le k0
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs k0.le)
  have e : bracket k⁻¹ (k + s)⁻¹ s = (k + s)⁻¹ - (k + s)⁻¹ ^ 3 + 3 * (k + s)⁻¹ ^ 5 - millsLo k⁻¹ + s * (1 - k * millsLo k⁻¹) := by
    have : k + s ≠ 0 := by linarith
    unfold bracket t1 t3 t5 millsLo; field_simp; ring
  rw [div_mul_eq_mul_div, e]
  refine div_le_div_of_nonneg_right ?_ (exp_pos L).le
  unfold RenyiNumbers.ps
  nlinarith

def sH (p : CP) (hi : ℚ) : ℚ := rup (p.a * cBh p hi)
def vH (p : CP) (lo hi : ℚ) : ℚ := rup (1 / (cKLo p hi + p.a * lo))
def vL (p : CP) (lo hi : ℚ) : ℚ := rdn (1 / (cKHi p lo + sH p hi))
def inner (p : CP) (lo hi : ℚ) : ℚ := rup (t1 (cUh p hi) (vH p lo hi) - t3 (cUl p lo) (vL p lo hi) + 3 * t5 (cUh p hi) (vH p lo hi))
def cellOk (p : CP) (l τ lo hi : ℚ) : Bool :=
  let a0 := rup (p.g * p.L / 2 - p.L - p.g * p.L ^ 2 / (lo * hi)); let a1 := rup (p.g * p.L ^ 2 / (2 * (lo * hi) ^ 2) - p.g / 8 - l)
  decide (0 < lo ∧ 3 ≤ cKLo p hi ∧ 0 ≤ cUl p lo ∧ 0 ≤ vL p lo hi ∧ 0 ≤ inner p lo hi ∧
    (sH p hi ^ 2 * inner p lo hi + 15 * cUh p hi ^ 7) * c0 ≤ expLowZ (rdn (τ - max (a0 + a1 * lo ^ 2) (a0 + a1 * hi ^ 2))))
def chainOk (p : CP) (l τ : ℚ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, j :: r => cellOk p l τ (i / 2 ^ 18) (j / 2 ^ 18) && chainOk p l τ j r
variable {p : CP} (hp : p.Sound) (hL : 0 < p.L) {l τ lo hi : ℚ} {b : ℝ}
include hp hL

theorem bracket_le (h0 : 0 < lo) (h3 : 3 ≤ cKLo p hi) (ul0 : 0 ≤ cUl p lo) (vl0 : 0 ≤ vL p lo hi) (i0 : 0 ≤ inner p lo hi)
    (hlo : (lo : ℝ) ≤ b) (hhi : b ≤ hi) : bracket (kgT p.g p.L b)⁻¹ (kgT p.g p.L b + p.a * bgT p.g b)⁻¹ (p.a * bgT p.g b) ≤
      (sH p hi ^ 2 * inner p lo hi + 15 * cUh p hi ^ 7 : ℚ) := by
  have h0' : (0 : ℝ) < lo := by exact_mod_cast h0
  have hb : 0 < b := h0'.trans_le hlo
  have hsg := Real.sqrt_pos.2 (show (0 : ℝ) < p.g by exact_mod_cast hp.g0)
  have hsg1 : √(p.g : ℝ) ≤ 1 := by rw [Real.sqrt_le_one]; exact_mod_cast hp.g1
  have ha0 : (0 : ℝ) ≤ p.a := by exact_mod_cast hp.a0
  have kLo := kLo_le p hp hb hhi h3 hL
  have k3 : (3 : ℝ) ≤ cKLo p hi := by exact_mod_cast h3
  have k0 : 0 < kgT p.g p.L b := by linarith
  have kHi := kg_le_kHi p hp h0' hlo k0 hL
  have up (x : ℚ) : (x : ℝ) ≤ rup x := by exact_mod_cast le_rup x
  have dn (x : ℚ) : (rdn x : ℝ) ≤ x := by exact_mod_cast rdn_le x
  have b1 : b ≤ bgT p.g b := by unfold bgT; rw [le_div_iff₀ hsg]; nlinarith
  have b2 : bgT p.g b ≤ (cBh p hi : ℝ) := by
    unfold bgT cBh; push_cast
    exact div_le_div₀ (hb.trans_le hhi).le hhi (by exact_mod_cast hp.sg0) hp.lo
  have s0 : (p.a : ℝ) * lo ≤ p.a * bgT p.g b := mul_le_mul_of_nonneg_left (hlo.trans b1) ha0
  have z : (0 : ℝ) ≤ p.a * lo := by positivity
  have s1 : (p.a : ℝ) * bgT p.g b ≤ sH p hi :=
    (mul_le_mul_of_nonneg_left b2 ha0).trans ((le_of_eq (by push_cast; rfl)).trans (up (p.a * cBh p hi)))
  have uh : (kgT p.g p.L b)⁻¹ ≤ (cUh p hi : ℝ) :=
    le_trans (by push_cast; rw [one_div]; exact inv_anti₀ (by linarith) kLo) (up (1 / cKLo p hi))
  have ul : (cUl p lo : ℝ) ≤ (kgT p.g p.L b)⁻¹ := (dn (1 / cKHi p lo)).trans (by push_cast; rw [one_div]; exact inv_anti₀ k0 kHi)
  have vh : (kgT p.g p.L b + p.a * bgT p.g b)⁻¹ ≤ (vH p lo hi : ℝ) :=
    le_trans (by push_cast; rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)) (up (1 / (cKLo p hi + p.a * lo)))
  have vl : (vL p lo hi : ℝ) ≤ (kgT p.g p.L b + p.a * bgT p.g b)⁻¹ :=
    (dn (1 / (cKHi p lo + sH p hi))).trans (by push_cast; rw [one_div]; exact inv_anti₀ (by linarith) (by linarith))
  have i := up (t1 (cUh p hi) (vH p lo hi) - t3 (cUl p lo) (vL p lo hi) + 3 * t5 (cUh p hi) (vH p lo hi))
  have ul0' : (0 : ℝ) ≤ cUl p lo := by exact_mod_cast ul0
  have vl0' : (0 : ℝ) ≤ vL p lo hi := by exact_mod_cast vl0
  have i0' : (0 : ℝ) ≤ inner p lo hi := by exact_mod_cast i0
  change _ ≤ (inner p lo hi : ℝ) at i
  have s2 := z.trans s0
  unfold bracket; simp only [t1, t3, t5] at i ⊢; push_cast at i ⊢
  generalize (kgT p.g p.L b + p.a * bgT p.g b)⁻¹ = v at *
  generalize (kgT p.g p.L b)⁻¹ = u at *
  generalize (p.a : ℝ) * bgT p.g b = s at *
  have u0 := ul0'.trans ul; have v0 := vl0'.trans vl
  have hiT (m n : ℕ) : u ^ m * v ^ n ≤ (cUh p hi : ℝ) ^ m * vH p lo hi ^ n := by gcongr; exact pow_nonneg (u0.trans uh) _
  have loT (m n : ℕ) : (cUl p lo : ℝ) ^ m * vL p lo hi ^ n ≤ u ^ m * v ^ n := by gcongr
  have j : u ^ 2 * v - (3 * u ^ 4 * v + 2 * u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3) +
      3 * (5 * u ^ 6 * v + 4 * u ^ 5 * v ^ 2 + 3 * u ^ 4 * v ^ 3 + 2 * u ^ 3 * v ^ 4 + u ^ 2 * v ^ 5) ≤ inner p lo hi := by
    have := hiT 2 1; have := hiT 6 1; have := hiT 5 2; have := hiT 4 3; have := hiT 3 4; have := hiT 2 5
    have := loT 4 1; have := loT 3 2; have := loT 2 3
    simp only [pow_one] at *; linarith
  exact add_le_add ((mul_le_mul_of_nonneg_left j (sq_nonneg s)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s2 s1 2) i0'))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 uh 7) (by norm_num))

theorem cell_sound (h : cellOk p l τ lo hi = true) (hlo : (lo : ℝ) ≤ b) (hhi : b ≤ hi) : gAt p b ≤ exp (τ + l * b ^ 2) := by
  simp only [cellOk, decide_eq_true_eq] at h
  obtain ⟨h0, h3, hu, hv, hi0, hy⟩ := h
  have hlo0' : (0 : ℝ) < lo := by exact_mod_cast h0
  have hb : 0 < b := hlo0'.trans_le hlo
  have hg0 : (0 : ℝ) < p.g := by exact_mod_cast hp.g0
  have k3 : (3 : ℝ) ≤ kgT p.g p.L b := le_trans (by exact_mod_cast h3) (kLo_le p hp hb hhi h3 hL)
  set a0 := rup (p.g * p.L / 2 - p.L - p.g * p.L ^ 2 / (lo * hi)) with ha0
  set a1 := rup (p.g * p.L ^ 2 / (2 * (lo * hi) ^ 2) - p.g / 8 - l) with ha1
  set m := max (a0 + a1 * lo ^ 2) (a0 + a1 * hi ^ 2) with hm
  set C := sH p hi ^ 2 * inner p lo hi + 15 * cUh p hi ^ 7 with hC
  have h1 : (C : ℝ) * (7978847 / 20000000) ≤ exp ((τ - m : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hy; unfold c0 at this; rw [Rat.cast_mul] at this
    exact (le_of_eq (by norm_num)).trans (this.trans ((expLowZ_le _).trans (exp_le_exp.2 (by exact_mod_cast rdn_le (τ - m)))))
  refine (gPlus_le hg0 (by exact_mod_cast hp.a0) hb k3).trans ((mul_le_mul_of_nonneg_left (bracket_le hp hL h0 h3 hu hv hi0 hlo hhi)
    (div_nonneg (phi_pos _).le (exp_pos _).le)).trans ((FC_le h1).trans (exp_le_exp.2 ?_)))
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

theorem chain_sound : ∀ (r : List ℕ) (i : ℕ), chainOk p l τ i r = true → ∀ b : ℝ, (((i : ℚ) / 2 ^ 18 : ℚ) : ℝ) < b →
    b ≤ (((r.getLastD i : ℕ) / 2 ^ 18 : ℚ) : ℝ) → gAt p b ≤ exp (τ + l * b ^ 2)
  | [], i, _, b, ha, hb => absurd (ha.trans_le hb) (by simp)
  | j :: r, i, h, b, ha, hb => by
    simp only [chainOk, Bool.and_eq_true] at h
    rcases le_or_gt b (((j : ℚ) / 2 ^ 18 : ℚ) : ℝ) with hj | hj
    · exact cell_sound hp hL h.1 ha.le hj
    · exact chain_sound r j h.2 b hj (by rwa [List.getLastD_cons] at hb)
end Rime.Mldsa87.MaskedForm.Num
