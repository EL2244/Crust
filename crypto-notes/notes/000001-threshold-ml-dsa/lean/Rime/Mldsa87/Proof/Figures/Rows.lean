import Rime.Mldsa87.Proof.Figures.Accept
import Rime.Mldsa87.Proof.Stock
import Rime.Proof.Figures.Rows
import Rime.Proof.Figures.Three
open Rime.Constants Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87
open Real Finset Shared.Games Shared.GamesRime Rime.Mldsa87.Constants
open scoped ENNReal
open Rime.Lemmas.GaussianHints (mP gP dBar)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus ps kappa)
open Rime.Constants (coin_true coin_false)

instance (v₁ v₂) : Decidable (Constants.Fits v₁ v₂) := by unfold Constants.Fits; infer_instance
instance (ρ : Row) : Decidable ρ.Fine := by
  unfold Row.Fine Row.Sizes Row.Rejects Row.Checks Row.Draws Row.Narrows; infer_instance
namespace Constants
theorem ec_eq : ec = e1 eps := rfl
theorem one_le_ec : 1 ≤ ec := Rime.Constants.one_le_ec
theorem ec_le : ec ≤ 1.01 := Rime.Constants.ec_le
theorem eps_pos : 0 < eps := Rime.Constants.eps_pos
theorem d0_le : 0 ≤ d0 ∧ d0 ≤ 1 / 10 := dMasked_le
theorem Fits.high {v₁ v₂ : ℕ × ℕ} (h : Fits v₁ v₂) : 0 < v₂.2 ∧ v₂.2 ≤ 4 * v₂.1 ∧ v₂.1 ≤ 496 * 4 ^ 12 * v₂.2 :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (Nat.mul_le_mul_right _ (by norm_num))⟩
theorem dvd_foldl {k : ℕ} : ∀ (l : List ℕ) (a : ℕ), k ∣ a ∨ k ∈ l → k ∣ l.foldl Nat.lcm a
  | [], _, h => h.resolve_right (by simp)
  | b :: l, a, h => dvd_foldl l _ (by
    rcases h with h | h
    · exact .inl (h.trans (Nat.dvd_lcm_left a b))
    · rcases List.mem_cons.1 h with rfl | h
      exacts [.inl (Nat.dvd_lcm_right a k), .inr h])
end Constants
namespace Row
variable {ρ : Row} (h : ρ.Rejects)
include h
theorem Rejects.V_pos : (0 : ℝ) < ρ.V := by have := h.1; exact_mod_cast (by omega : 0 < ρ.V)
theorem Rejects.Z_pos : (0 : ℝ) < ρ.Z := by have := h.2.1; exact_mod_cast (by omega : 0 < ρ.Z)
theorem Rejects.L_pos : 0 < ρ.lnMZ := by have := h.2.1; have := h.2.2.2.2.1; omega
theorem Rejects.D_pos : 0 < ρ.L := Nat.pos_of_ne_zero fun z => by have := h.2.1; simp [Row.Z, z] at this
theorem Rejects.D_lt : ρ.L < 2 ^ 13 := by
  have a := h.1; have b := h.2.2.1
  by_contra n
  have : 64 * (2 ^ 13) ^ 2 * 46000000 ≤ ρ.Z := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) a
  omega
theorem Rejects.log_ge : (1 / 128 : ℝ) ≤ ρ.lnMZ / ρ.Z := by
  rw [le_div_iff₀ h.Z_pos]; have : (ρ.Z : ℝ) ≤ 128 * ρ.lnMZ := by exact_mod_cast h.2.2.2.2.1
  linarith
theorem Rejects.log_le : (ρ.lnMZ : ℝ) / ρ.Z ≤ 1 := (div_le_one h.Z_pos).2 (by exact_mod_cast h.2.2.2.1)
theorem Rejects.M_ge : 1 + 1 / 128 ≤ ρ.M := by unfold M; linarith [add_one_le_exp ((ρ.lnMZ : ℝ) / ρ.Z), h.log_ge]
theorem Rejects.one_lt_M : 1 < ρ.M := by linarith [h.M_ge]
theorem Rejects.M_le : ρ.M ≤ 3 := (exp_le_exp.2 h.log_le).trans (by linarith [exp_one_lt_d9])
theorem Rejects.bmax_sq : 2 * (((ρ.off : ℝ) + 1) / 2 ^ 20 * ρ.nom) / ρ.Z ≤ 1 / 64 := by
  have : (128 : ℝ) * ((ρ.off + 1) * ρ.nom) ≤ 2 ^ 20 * ρ.Z := by exact_mod_cast h.2.2.2.2.2
  rw [div_le_iff₀ h.Z_pos]; linarith
theorem Rejects.bmax_le : ρ.bmax ≤ 1 / 8 := sqrt_le_iff.2 ⟨by norm_num, h.bmax_sq.trans (by norm_num)⟩
theorem Rejects.bmax_pos (n0 : 0 < ρ.nom) : 0 < ρ.bmax := sqrt_pos.2 (div_pos (by positivity) h.Z_pos)
theorem Rejects.ω_sq : ρ.ω ^ 2 ≤ 1 / 50 := by
  have hV : (46000000 : ℝ) ≤ ρ.V := by exact_mod_cast h.1
  unfold ω; rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by linarith)]; linarith
theorem Rejects.g_pos : 0 < 1 - ρ.ω ^ 2 := by linarith [h.ω_sq]
omit h in
theorem mP_nonneg : 0 ≤ mP ρ.ω ρ.M ρ.bmax := Renyi.Resp.etaPlus_nonneg (sqrt_nonneg _) (exp_pos _).le _
theorem Rejects.gP_nonneg (a : ℝ) : 0 ≤ gP ρ.ω a ρ.M ρ.bmax := Renyi.Resp.gPlus_nonneg h.g_pos (exp_pos _).le _ _ _
theorem Rejects.mP_le (h0 : 0 < ρ.bmax) : ρ.M * mP ρ.ω ρ.M ρ.bmax ≤ 0.06 := by
  have hM := h.one_lt_M; have hw := h.ω_sq; have hb8 := h.bmax_le
  generalize ρ.bmax = b at h0 hb8
  have hg : (0.9 : ℝ) ≤ √(1 - ρ.ω ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have hk : 0 ≤ kappa ρ.M b := by
    have hL := h.log_ge
    unfold kappa M; rw [log_exp]; exact div_nonneg (by nlinarith) h0.le
  have hp := ps_le (mul_nonneg hk (sqrt_nonneg (1 - ρ.ω ^ 2)))
  have hp0 := Renyi.Resp.ps_nonneg (kappa ρ.M b * √(1 - ρ.ω ^ 2))
  have hq : b / √(1 - ρ.ω ^ 2) ≤ 0.14 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have e : ρ.M * mP ρ.ω ρ.M b = b / √(1 - ρ.ω ^ 2) * ps (kappa ρ.M b * √(1 - ρ.ω ^ 2)) := by
    unfold mP etaPlus; field_simp
  rw [e]; nlinarith [div_nonneg h0.le (sqrt_nonneg (1 - ρ.ω ^ 2))]
theorem Rejects.dbar_le (h0 : 0 < ρ.bmax) : 0 ≤ ρ.dbar ∧ ρ.dbar ≤ 1 / 2 := by
  have := h.mP_le h0; have e := Constants.ec_le; have e' := Constants.one_le_ec; have := h.M_le; have := h.one_lt_M; have := d0_le; have := mP_nonneg (ρ := ρ)
  have h1 : ρ.M * (mP ρ.ω ρ.M ρ.bmax + d0) ≤ 0.46 := by nlinarith
  have h2 : 0 ≤ ρ.M * (mP ρ.ω ρ.M ρ.bmax + d0) := by have := d0_le.1; positivity
  have b : ρ.dbar = Constants.ec * (ρ.M * (mP ρ.ω ρ.M ρ.bmax + d0)) := mul_assoc ..
  rw [b]; constructor <;> nlinarith
theorem Rejects.charges (a : ℝ) : 0 ≤ ρ.fF a ∧ 0 ≤ ρ.fR a := by
  have := h.one_lt_M; have := h.gP_nonneg a; have := Constants.one_le_ec
  refine ⟨div_nonneg (by positivity) (by linarith), ?_⟩
  unfold fR GaussianHints.fR; rw [← Constants.ec_eq]; positivity
theorem Rejects.rate_near : 1 / ρ.M - 1 / 2 ^ 128 ≤ ρ.rate ∧ ρ.rate ≤ 1 / ρ.M := by
  have p : (0 : ℝ) ≤ 2 ^ 128 / ρ.M := by have := h.one_lt_M; positivity
  have a := Nat.floor_le p; have b := Nat.lt_floor_add_one ((2 : ℝ) ^ 128 / ρ.M)
  rw [div_eq_mul_one_div] at a b
  unfold rate; rw [div_eq_mul_one_div (2 ^ 128) ρ.M, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith
theorem Rejects.grid : 0 < ρ.rate ∧ ρ.rate < 1 ∧ Within (.ofReal (1 + 2 ^ (-120 : ℤ))) (coin (1 / ρ.M)) (coin ρ.rate) := by
  obtain ⟨a, b⟩ := h.rate_near
  have lo : 1 / 3 ≤ 1 / ρ.M := one_div_le_one_div_of_le (by linarith [h.one_lt_M]) h.M_le
  have hi : 1 / ρ.M ≤ 128 / 129 := by rw [div_le_div_iff₀ (by linarith [h.one_lt_M]) (by norm_num)]; linarith [h.M_ge]
  generalize 1 / ρ.M = p at *
  generalize ρ.rate = r at *
  have e : (2 : ℝ) ^ (-120 : ℤ) = 256 * (1 / 2 ^ 128) := by norm_num
  have s : (1 : ℝ) / 2 ^ 128 ≤ 1 / 100 := by norm_num
  have s0 : (0 : ℝ) < 1 / 2 ^ 128 := by positivity
  rw [e]; generalize (1 : ℝ) / 2 ^ 128 = δ at *
  have key : ∀ {x y : ℝ}, 0 ≤ y → x ≤ (1 + 256 * δ) * y → ENNReal.ofReal x ≤ .ofReal (1 + 256 * δ) * .ofReal y := fun h0 h =>
    (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_mul (by positivity))
  refine ⟨by linarith, by linarith, fun x => ?_⟩
  cases x
  · rw [coin_false (by linarith) (by linarith), coin_false (by linarith) (by linarith)]
    exact ⟨key (by linarith) (by nlinarith), key (by linarith) (by nlinarith)⟩
  · rw [coin_true (by linarith), coin_true (by linarith)]
    exact ⟨key (by linarith) (by nlinarith), key (by linarith) (by nlinarith)⟩
end Row

theorem Constants.rows : Rows := by
  rintro ρ ⟨-, r, k, d, -⟩ a ha
  have b0 := r.bmax_pos k.1
  have one : ∀ {x : ℝ}, 0 ≤ x → (1 : ℝ≥0∞) + .ofReal x = .ofReal (1 + x) := fun h => by
    rw [ENNReal.ofReal_add zero_le_one h, ENNReal.ofReal_one]
  refine ⟨⟨r.one_lt_M, r.M_le, r.charges a⟩, ⟨fun j h1 h2 => dvd_foldl _ _ (.inr (List.mem_range'_1.2 ⟨h1, by omega⟩)), ?_⟩,
    fun j => ?_, piece_of d.1, fun N hN c hc x hx u => ?_, fun N hN c hc A hA w => ?_, r.grid⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt r.D_pos (r.D_lt.trans (by decide))
  · have f : Fits ((ρ.width j).1, 1) ((ρ.width j).2, 1) := by
      unfold Row.width; split_ifs; exacts [d.2.1, d.2.2.1, d.2.2.2.1]
    have e : ρ.draw j = gaussianSample ((ρ.width j).1, 1) ((ρ.width j).2, 1) := funext fun X => by rw [Row.draw]
    rw [e]
    refine ⟨samp_none f.1, ?_⟩
    simpa only [gaussAt_zero, Nat.cast_one, div_one, vector] using samp_moment f.1 f.2.1 f.high
  · obtain ⟨b1, b2⟩ := samp_bound d.2.1.1 d.2.1.2.1 d.2.1.high hx
    simp only [keyCheckOne, Bool.and_eq_true, decide_eq_true_iff] at hN
    exact cut_eq (size_sum hc) hN.1.1 b1 b2 k.2.2.2.2.2 u
  · have E := energy_le k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 hN hc
    have U := flag_under (D := ρ.L) (L := ρ.lnMZ) r.2.1 (r.2.2.1.trans (by norm_num)) c N
    obtain ⟨s1, s2, s3, s4⟩ := split (flagLaw ρ.Z ρ.L ρ.lnMZ c N) w hA r.D_pos (lt_of_lt_of_le (by norm_num) r.1) rfl r.L_pos d0_le.1 ha b0
      (sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) r.Z_pos.le)) (r.dbar_le b0).2 U.1 U.2
    exact ⟨s1.trans_eq (one (r.charges a).1), s2, s3, s4.trans_eq (one (r.charges a).2)⟩
end Rime.Mldsa87
