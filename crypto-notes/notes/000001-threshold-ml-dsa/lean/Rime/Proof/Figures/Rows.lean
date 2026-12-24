import Rime.Proof.Figures.Plan
import Rime.Proof.Lemmas.Renyi.NumDefs
open Rime.Lemmas Rime.Lemmas.RenyiNumbers
noncomputable section
namespace Rime.Constants
open Real
open Rime.Lemmas.GaussianHints (mP dBar)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus ps kappa)

def Shape.xe (s : Shape) : ℚ := let m : ℚ := -s.off / (s.lam * 2 ^ 30); m + 64 / 336 * (4 - m) + 1 / 2 ^ 20
theorem Shape.xe_cast (s : Shape) : s.XE = (s.xe : ℝ) := by simp only [Shape.XE, Shape.xe]; push_cast; ring
def Shape.Fine (s : Shape) (D : ℕ) : Prop := 0 < D ∧ s.Z = 64 * D ^ 2 * s.V ∧ 50 * 1183 ^ 2 ≤ s.V ∧ 0 < s.L ∧ s.L ≤ s.Z ∧
  0 < s.xe * s.nom ∧ 2 * (s.xe * s.nom) / s.Z ≤ 1 / 64 ∧ s.Z ≤ 128 * s.L
instance (s : Shape) (D : ℕ) : Decidable (s.Fine D) := by unfold Shape.Fine; infer_instance
theorem rows_fine : ∀ ρ ∈ rows, (ofRow ρ).Fine ρ.L := by decide +kernel
def Floored (P : Place) : Prop := 0 < P.Phi ∧ 0 < P.Qb ∧ 2 ^ 32 ≤ P.Z ∧ 2 * (P.Qb : ℚ) / P.Z ≤ 1 / 64 ∧
  (P.Phi : ℚ) / 2 ^ 64 + 1 / 2 ^ 80 ≤ (1 - P.lnMZ / (16 * P.Z)) ^ 16 ∧ 3 * P.Z ≤ 10 * P.lnMZ
instance (P : Place) : Decidable (Floored P) := by unfold Floored; infer_instance
theorem places_fine : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, (ofPlace ℓ P).Fine 1 ∧ Floored P := by decide +kernel

theorem eps_pos : 0 < eps := by unfold eps; positivity
theorem eps_le : eps ≤ 1 / 1000 := by
  unfold eps; rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
theorem ec_eq : ec = e1 eps := rfl
theorem one_le_ec : 1 ≤ ec := by
  have := eps_pos; have := eps_le; unfold ec; rw [le_div_iff₀ (by linarith)]; linarith
theorem ec_le : ec ≤ 1.01 := by
  have := eps_pos; have := eps_le; unfold ec; rw [div_le_iff₀ (by linarith)]; linarith
theorem ps_le {t : ℝ} (h : 0 ≤ t) : Renyi.Resp.ps t ≤ 0.4 := by
  have h1 : Renyi.Resp.phi t ≤ 0.4 := by
    have := phi_le_exp t
    rw [phi_eq] at this
    have e : exp (-t ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    unfold Renyi.Resp.phi; nlinarith
  have h2 : 0 ≤ LiftOpen.Qf t := by unfold LiftOpen.Qf; positivity
  unfold Renyi.Resp.ps; nlinarith [mul_nonneg h h2]
namespace Shape
variable {s : Shape} {D : ℕ} (h : s.Fine D)
include h
theorem Fine.Z_pos : (0 : ℝ) < s.Z := by
  have : 0 < s.Z := lt_of_lt_of_le h.2.2.2.1 h.2.2.2.2.1
  exact_mod_cast this
theorem Fine.one_lt_M : 1 < s.M := one_lt_exp_iff.2 (div_pos (by exact_mod_cast h.2.2.2.1) h.Z_pos)
theorem Fine.M_le : s.M ≤ 3 := by
  have : (s.L : ℝ) / s.Z ≤ 1 := (div_le_one h.Z_pos).2 (by exact_mod_cast h.2.2.2.2.1)
  exact (exp_le_exp.2 this).trans (by linarith [exp_one_lt_d9])
theorem Fine.XE_pos : 0 < s.XE * s.nom := by rw [xe_cast]; exact_mod_cast h.2.2.2.2.2.1
theorem Fine.bmax_le : s.bmax ≤ 1 / 8 := by
  have : 2 * (s.XE * s.nom) / s.Z ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 h.2.2.2.2.2.2.1; rw [xe_cast]; push_cast at this; exact this
  exact sqrt_le_iff.2 ⟨by norm_num, this.trans (by norm_num)⟩
theorem Fine.bmax_pos : 0 < s.bmax := sqrt_pos.2 (div_pos (by linarith [h.XE_pos]) h.Z_pos)
theorem Fine.ω_pos : 0 < s.ω := by
  have : (0 : ℝ) < s.V := by have := h.2.2.1; exact_mod_cast (by omega : 0 < s.V)
  unfold ω; positivity
theorem Fine.ω_sq : s.ω ^ 2 ≤ 1 / 50 := by
  have hV : (50 * 1183 ^ 2 : ℝ) ≤ s.V := by exact_mod_cast h.2.2.1
  unfold ω; rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by linarith)]; linarith
theorem Fine.ω_lt : s.ω < 1 := by nlinarith [h.ω_sq, h.ω_pos]
theorem Fine.mP_le {b : ℝ} (h0 : 0 < b) (hb : b ≤ s.bmax) : s.M * mP s.ω s.M b ≤ 0.06 := by
  have hM := h.one_lt_M; have hw := h.ω_sq; have hb8 := hb.trans h.bmax_le
  have hg : (0.9 : ℝ) ≤ √(1 - s.ω ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have hk : 0 ≤ kappa s.M b := by
    have hL : (1 / 128 : ℝ) ≤ s.L / s.Z := by
      rw [le_div_iff₀ h.Z_pos]; have : (s.Z : ℝ) ≤ 128 * s.L := by exact_mod_cast h.2.2.2.2.2.2.2
      linarith
    unfold kappa M; rw [log_exp]; exact div_nonneg (by nlinarith) h0.le
  have hp := ps_le (mul_nonneg hk (sqrt_nonneg (1 - s.ω ^ 2)))
  have hp0 := Renyi.Resp.ps_nonneg (kappa s.M b * √(1 - s.ω ^ 2))
  have hq : b / √(1 - s.ω ^ 2) ≤ 0.14 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have e : s.M * mP s.ω s.M b = b / √(1 - s.ω ^ 2) * Renyi.Resp.ps (kappa s.M b * √(1 - s.ω ^ 2)) := by
    unfold mP etaPlus; field_simp
  rw [e]; nlinarith [div_nonneg h0.le (sqrt_nonneg (1 - s.ω ^ 2))]
theorem Fine.ok {d0 : ℝ} (h0 : 0 ≤ d0) (hd : s.M * d0 ≤ 0.4) : s.Ok D d0 :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2.1, h0, h.XE_pos, fun b hb hb' => by
    have := h.mP_le hb hb'; have e := ec_le; have e' := one_le_ec; rw [ec_eq] at e e'
    have h1 : s.M * (mP s.ω s.M b + d0) ≤ 0.46 := by linarith
    unfold dBar; rw [mul_assoc]
    by_cases hn : 0 ≤ s.M * (mP s.ω s.M b + d0)
    · nlinarith
    · nlinarith⟩
end Shape
theorem dMasked_le : 0 ≤ dMasked ∧ dMasked ≤ 1 / 10 := by
  unfold dMasked; refine ⟨by positivity, ?_⟩
  rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
theorem two_le (n : ℕ) (h : 10 ≤ n) : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 / 1000 := by
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two h))
section place
variable {ℓ : Line} {P : Place} (h : (ofPlace ℓ P).Fine 1) (hf : Floored P)
include hf
theorem phi_pos : 0 < phi P := by have : (0 : ℝ) < P.Phi := by exact_mod_cast hf.1
                                  unfold phi; positivity
include h
theorem phi_M : (phi P + 2 ^ (-88 : ℤ)) * (ofPlace ℓ P).M ≤ 1 := by
  have hZ : (0 : ℝ) < P.Z := h.Z_pos
  have h1 : phi P + 1 / 2 ^ 80 ≤ (1 - P.lnMZ / (16 * P.Z)) ^ 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hf.2.2.2.2.1; push_cast at this; unfold phi; exact this
  have hL : (P.lnMZ : ℝ) / P.Z ≤ 1 := (div_le_one hZ).2 (by exact_mod_cast h.2.2.2.2.1)
  have e : (P.lnMZ : ℝ) / (16 * P.Z) = P.lnMZ / P.Z / 16 := by field_simp
  have h2 : (1 - P.lnMZ / (16 * P.Z) : ℝ) ^ 16 ≤ exp (-(P.lnMZ / P.Z)) := by
    rw [e, show -((P.lnMZ : ℝ) / P.Z) = (16 : ℕ) * -(P.lnMZ / P.Z / 16) by push_cast; ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-((P.lnMZ : ℝ) / P.Z / 16))]) _
  have h3 : (2 : ℝ) ^ (-88 : ℤ) ≤ 1 / 2 ^ 80 := by rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
  have h4 : exp (-((P.lnMZ : ℝ) / P.Z)) * (ofPlace ℓ P).M = 1 := by
    change _ * exp (P.lnMZ / P.Z) = 1; rw [← exp_add]; simp
  exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith [h.one_lt_M])).trans h4.le
theorem bf_le : 0 < bf P ∧ bf P ≤ 1 / 8 := by
  have hZ : (0 : ℝ) < P.Z := h.Z_pos
  have hQ : (0 : ℝ) < P.Qb := by exact_mod_cast hf.2.1
  have : 2 * (P.Qb : ℝ) / P.Z ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hf.2.2.2.1; push_cast at this; exact this
  exact ⟨sqrt_pos.2 (by positivity), sqrt_le_iff.2 ⟨by norm_num, this.trans (by norm_num)⟩⟩
theorem M_ge : 1.3 ≤ (ofPlace ℓ P).M := by
  have hZ : (0 : ℝ) < P.Z := h.Z_pos
  have : (0.3 : ℝ) ≤ P.lnMZ / P.Z := by
    rw [le_div_iff₀ hZ]; have : (3 * P.Z : ℝ) ≤ 10 * P.lnMZ := by exact_mod_cast hf.2.2.2.2.2
    linarith
  change _ ≤ exp (P.lnMZ / P.Z); linarith [add_one_le_exp ((P.lnMZ : ℝ) / P.Z)]
theorem dOpen_le (hP : Puts) : 0 ≤ dOpen P ∧ (ofPlace ℓ P).M * dOpen P ≤ 0.4 := by
  have hφ := phi_pos hf; have hM := phi_M h hf; have hB := bf_le h hf; have hM1 := M_ge h hf; have hM3 := h.M_le
  have hZ : (2 : ℝ) ^ 32 ≤ P.Z := by exact_mod_cast hf.2.2.1
  have t88 : (0 : ℝ) < 2 ^ (-88 : ℤ) := by positivity
  have t100 := two_le 100 (by norm_num); have t62 := two_le 62 (by norm_num); have t54 := two_le 54 (by norm_num)
  push_cast at t100 t62 t54
  have p100 : (0 : ℝ) < 2 ^ (-100 : ℤ) := by positivity
  have p62 : (0 : ℝ) < 2 ^ (-62 : ℤ) := by positivity
  have p54 : (0 : ℝ) < 2 ^ (-54 : ℤ) := by positivity
  set B := bf P * √(1 + 2 ^ (-54 : ℤ)) with hBd
  set z := (1 + bf P) / (2 ^ 32 * P.Z) with hz
  have hs : √(1 + (2 : ℝ) ^ (-54 : ℤ)) ≤ 1.01 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have hB0 : 0 ≤ B := mul_nonneg hB.1.le (sqrt_nonneg _)
  have hB1 : B ≤ 0.13 := by rw [hBd]; nlinarith [sqrt_nonneg (1 + (2 : ℝ) ^ (-54 : ℤ))]
  have hz0 : 0 ≤ z := by rw [hz]; have := hB.1; positivity
  have hz1 : z ≤ 1 / 1000 := by rw [hz, div_le_iff₀ (by positivity)]; nlinarith
  have e : dOpen P = (1 + 2 ^ (-100 : ℤ)) * max (put (phi P) (-z - B ^ 2 / 2) B) (call (phi P + 2 ^ (-88 : ℤ)) (-B ^ 2 / 2) B) +
      z + 2 ^ (-62 : ℤ) := rfl
  rw [e]; clear e hs hZ t54 p54
  clear_value B z
  generalize (2 : ℝ) ^ (-88 : ℤ) = u at *
  generalize (2 : ℝ) ^ (-100 : ℤ) = v at *
  generalize (2 : ℝ) ^ (-62 : ℤ) = w at *
  generalize (ofPlace ℓ P).M = M at *
  generalize phi P = φ at *
  have hφ1 : φ + u ≤ 0.8 := by nlinarith
  have hlog : log φ ≤ -z - B ^ 2 / 2 + B ^ 2 := by
    have := log_le_sub_one_of_pos hφ; nlinarith [sq_nonneg B]
  obtain ⟨-, -, a0, -, -, -, a1, -⟩ := hP φ (-z - B ^ 2 / 2) 0 B B hφ.le hB0 hB0
  obtain ⟨-, -, -, -, -, -, -, c1⟩ := hP (φ + u) (-B ^ 2 / 2) 0 B B (by linarith) hB0 hB0
  have a2 := a1 hlog
  have c2 := c1 (by linarith) (by nlinarith [sq_nonneg B]) (by linarith)
  have hb2 : B ^ 2 + B ≤ 0.26 := by nlinarith
  have m0 : 0 ≤ max (put φ (-z - B ^ 2 / 2) B) (call (φ + u) (-B ^ 2 / 2) B) := le_max_of_le_left a0
  have m1 : max (put φ (-z - B ^ 2 / 2) B) (call (φ + u) (-B ^ 2 / 2) B) ≤ (φ + u) * 0.26 :=
    max_le (a2.trans (mul_le_mul (by linarith) hb2 (by positivity) (by linarith)))
      (c2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
  generalize max (put φ (-z - B ^ 2 / 2) B) (call (φ + u) (-B ^ 2 / 2) B) = m at m0 m1 ⊢
  have m2 : M * m ≤ 0.26 := (mul_le_mul_of_nonneg_left m1 (by linarith)).trans (by linarith)
  refine ⟨by positivity, ?_⟩
  have h1 : v * (M * m) ≤ 1 / 1000 * 0.26 := mul_le_mul t100 m2 (by positivity) (by norm_num)
  have h2 : M * z ≤ 3 * (1 / 1000) := mul_le_mul hM3 hz1 hz0 (by norm_num)
  have h3 : M * w ≤ 3 * (1 / 1000) := mul_le_mul hM3 t62 p62.le (by norm_num)
  linarith
theorem delta0_le (hP : Puts) : 0 < delta0 P ∧ 0 < 1 - 1 / (ofPlace ℓ P).M - delta0 P := by
  have hφ := phi_pos hf; have hM := phi_M h hf; have hB := bf_le h hf; have hM1 := M_ge h hf
  have t88 : (0 : ℝ) < 2 ^ (-88 : ℤ) := by positivity
  obtain ⟨-, -, -, -, -, a0, a1, -⟩ := hP (phi P) (-bf P ^ 2 / 2 - P.lnMZ / P.Z) 0 (bf P) (bf P) hφ.le hB.1.le hB.1.le
  have hlog : log (phi P) ≤ -bf P ^ 2 / 2 - P.lnMZ / P.Z + bf P ^ 2 := by
    have h1 : phi P ≤ exp (-((P.lnMZ : ℝ) / P.Z)) := by
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]; change _ * (ofPlace ℓ P).M ≤ 1; nlinarith
    have := (log_le_iff_le_exp hφ).2 h1; nlinarith [sq_nonneg (bf P)]
  have a2 := a1 hlog
  refine ⟨a0 hφ hB.1, ?_⟩
  have h1 : 1 / (ofPlace ℓ P).M ≤ 0.78 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : phi P ≤ 0.8 := by nlinarith
  have : delta0 P ≤ 0.8 * (1 / 64 + 1 / 8) := a2.trans (by nlinarith [mul_pos hφ hB.1])
  linarith
end place
theorem rowsOk (hP : Puts) : Rows :=
  ⟨fun ρ hρ => (rows_fine ρ hρ).ok dMasked_le.1 (by nlinarith [(rows_fine ρ hρ).M_le, (rows_fine ρ hρ).one_lt_M, dMasked_le.1, dMasked_le.2]),
    fun ℓ hℓ P hp => let h := places_fine ℓ hℓ P hp
      ⟨h.1.ok (dOpen_le h.1 h.2 hP).1 (dOpen_le h.1 h.2 hP).2, delta0_le h.1 h.2 hP⟩⟩
end Rime.Constants
