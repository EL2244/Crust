import Graupel.Proof.FloodSum
import Graupel.Proof.Games.Eng.All
import Graupel.Proof.RoundSpec
open Common.Hop.Moment Graupel.Proof.Flood
noncomputable section
namespace Graupel.Proof.Round
open Classical Finset Graupel.Proof.Games Common Real Graupel.Proof.Flood
open Graupel.Proof.Games.Engine (Near)
open Common.Gauss (rho theta rho_pos theta_pos gauss_apply)
open Common.Hop (moment)
open scoped ENNReal
variable {k : ℕ} {C d e y : ℤ} {a : ℝ}

abbrev Fits (k : ℕ) (e : ℤ) : Prop := -(2 ^ k / 2 : ℝ) < e ∧ (e : ℝ) ≤ 2 ^ k / 2
theorem fits_iff : Fits k e ↔ -2 ^ k < 2 * e ∧ 2 * e ≤ 2 ^ k := by
  rw [← Int.cast_lt (R := ℝ), ← Int.cast_le (R := ℝ)]; push_cast
  exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
theorem coin_apply (k : ℕ) (e : ℤ) : roundCoin k e = if Fits k e then (2 ^ k : ℝ≥0∞)⁻¹ else 0 := by
  have p : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  split_ifs with h
  · rw [fits_iff] at h
    obtain ⟨i, rfl⟩ : ∃ i : Fin (2 ^ k), e = 2 ^ k / 2 - i.val := ⟨⟨(2 ^ k / 2 - e).toNat, by omega⟩, by simp only; omega⟩
    rw [roundCoin, Flood.map_inj _ (f := fun i : Fin (2 ^ k) => (2 ^ k / 2 - i.val : ℤ)) fun i j h => Fin.ext (by simp only at h; omega)]
    simp
  · refine (PMF.apply_eq_zero_iff _ _).2 fun m => h ?_
    obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have := i.2
    rw [fits_iff]; omega
theorem out_eq (k : ℕ) (C d : ℤ) : roundGrid k C d = ⌊((C : ℝ) + d + 2 ^ k / 2) / 2 ^ k⌋ := by
  have a : ⌊(C : ℝ) / 2 ^ k⌋ = C / 2 ^ k := by simpa using Int.floor_div_natCast (C : ℝ) (2 ^ k)
  have b : (C : ℝ) = 2 ^ k * (C / 2 ^ k : ℤ) + (C % 2 ^ k : ℤ) := by exact_mod_cast (Int.mul_ediv_add_emod C (2 ^ k)).symm
  rw [roundGrid, a, ← Int.floor_intCast_add]; congr 1
  generalize ((C / 2 ^ k : ℤ) : ℝ) = u, ((C % 2 ^ k : ℤ) : ℝ) = v at b
  rw [b]; field_simp; ring
theorem shape : Shape := fun k => ⟨coin_apply k, out_eq k⟩
theorem out_iff : roundGrid k C d = y ↔ Fits k (2 ^ k * y - C - d) := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  rw [out_eq, Int.floor_eq_iff, le_div_iff₀ p, div_lt_iff₀ p, Fits]; push_cast
  exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
theorem real_apply (L : PMF ℤ) (k : ℕ) (C e y : ℤ) :
    roundedDraw L k C (e, y) = if Fits k e then L (2 ^ k * y - C - e) else 0 := by
  split_ifs with h
  · have o : roundGrid k C (2 ^ k * y - C - e) = y := out_iff.2 (by rwa [sub_sub_cancel])
    have p : roundPair k C (2 ^ k * y - C - e) = (e, y) := by rw [roundPair, o, sub_sub_cancel]
    rw [← p, roundedDraw, Flood.map_inj L fun d d' h => ?_]
    have h1 := (Prod.mk.inj h).1
    rw [(Prod.mk.inj h).2] at h1; omega
  · refine (PMF.apply_eq_zero_iff _ _).2 fun m => h ?_
    obtain ⟨d, -, q⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (Prod.mk.inj q).1 ▸ out_iff.1 rfl
theorem modulo : Modulo := fun m j => ⟨fun k C d => by
    have o : roundGrid k (C + j * 2 ^ k * m) d = roundGrid k C d + j * m := out_iff.2 (by
      convert out_iff.1 (rfl : roundGrid k C d = _) using 1; ring)
    simp only [roundPair, o]; congr 1; ring,
  fun s c hs => by
    have := gauss_add hs c (j * m)
    push_cast at this
    rw [← this, PMF.map_comp]; congr 1; funext y; simp⟩

theorem coined_moment {E β : Type} (ha : 1 < a) (U : PMF E) {G : E → ℝ≥0∞} (hG : ∀ e, G e ≠ ⊤) (K K' : E → PMF β) :
    ∑' v : E × β, (U v.1 * (G v.1 * K v.1 v.2)) ^ a * coined U K' v ^ (1 - a) * 1 =
      ∑' e, U e * (G e ^ a * moment a (K e) (K' e) 1) := by
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun e => ?_
  rw [moment, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  have u := U.apply_ne_top e
  rw [coined_apply, ENNReal.mul_rpow_of_ne_top u (ENNReal.mul_ne_top (hG e) (PMF.apply_ne_top _ _)),
    ENNReal.mul_rpow_of_ne_top (hG e) (PMF.apply_ne_top _ _), ENNReal.mul_rpow_of_ne_top u (PMF.apply_ne_top _ _),
    mul_mul_mul_comm, split_rpow u (by linarith), Pi.one_apply]
  ring
def lg (s u : ℝ) : ℝ := log (theta s u / (s * √(2 * π)))
theorem theta_lg {s : ℝ} (hs : 0 < s) (u : ℝ) : theta s u = s * √(2 * π) * exp (lg s u) := by
  have := theta_pos hs u; rw [lg, exp_log (by positivity)]; field_simp
theorem lg_le {s : ℝ} (hs : 0 < s) (u : ℝ) : lg s u ≤ Engine.delta s := by
  have := (Gauss.theta_mem hs le_rfl u).2
  rw [theta_lg hs, mul_le_mul_iff_right₀ (by positivity)] at this
  exact exp_le_exp.1 (this.trans ((add_comm _ _).trans_le (add_one_le_exp (Gauss.delta s))))
theorem lg_zero {s : ℝ} (hs : 0 < s) : 0 ≤ lg s 0 := by
  have := Engine.theta_ge hs
  rw [theta_lg hs, mul_le_mul_iff_right₀ (by positivity)] at this
  exact one_le_exp_iff.1 (le_trans (le_add_of_nonneg_right (by positivity)) this)
theorem exact_mass {sd : ℝ} (hs : 0 < sd) (k : ℕ) (C e y : ℤ) : gauss sd 0 (2 ^ k * y - C - e) = (2 ^ k : ℝ≥0∞)⁻¹ *
    (ex (lg (sd / 2 ^ k) ((C + e) / 2 ^ k) - lg sd 0) * gauss (sd / 2 ^ k) ((C + e) / 2 ^ k) y) := by
  have s0 : 0 < sd / 2 ^ k := by positivity
  have r := rho_pos (sd / 2 ^ k) (y - (C + e) / 2 ^ k)
  have q : rho sd ((2 ^ k * y - C - e : ℤ) - 0) = rho (sd / 2 ^ k) (y - (C + e) / 2 ^ k) := by
    unfold rho; congr 1; push_cast; field_simp; ring
  rw [gauss_apply hs.ne', gauss_apply s0.ne', q, theta_lg hs, theta_lg s0, show (2 ^ k : ℝ≥0∞) = .ofReal (2 ^ k) by simp [ENNReal.ofReal_pow],
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    exp_sub]
  congr 1; field_simp
theorem coin_moment {sd : ℝ} (hs : 0 < sd) (k : ℕ) (C e : ℤ) (c θ : ℝ) : ∃ u u', let s := sd / 2 ^ k
    ex (θ + lg s ((C + e) / 2 ^ k) - lg sd 0) ^ a * moment a (gauss s ((C + e) / 2 ^ k)) (gauss s (c + e / 2 ^ k)) 1 =
      ex (a * θ + a * (a - 1) * (C - 2 ^ k * c) ^ 2 / (2 * sd ^ 2) + lg s u + (a - 1) * lg s u' - a * lg sd 0) := by
  have s0 : 0 < sd / 2 ^ k := by positivity
  have x : ((C : ℝ) + e) / 2 ^ k = c + e / 2 ^ k + (C - 2 ^ k * c) / 2 ^ k := by field_simp; ring
  refine ⟨c + e / 2 ^ k + a * ((C - 2 ^ k * c) / 2 ^ k), c + e / 2 ^ k, ?_⟩
  intro s
  rw [x, moment_logs s0 (theta_lg s0 _) (theta_lg s0 _) (theta_lg s0 _), ex_rpow, ← ex_add]
  congr 1; simp only [s]; field_simp; ring
theorem round_one {L : PMF ℤ} {sd θ c r : ℝ} (ha : 1 < a) (hs : 0 < sd) (h : Engine.Near L sd (exp θ)) (hr : |C - 2 ^ k * c| ≤ r) :
    Flood.Div a (roundedDraw L k C) (ideal (sd / 2 ^ k) k c) (a / (a - 1) * (θ + Engine.delta (sd / 2 ^ k)) + a * r ^ 2 / (2 * sd ^ 2)) := by
  have s0 : 0 < sd / 2 ^ k := by positivity
  have a1 : 0 < a - 1 := by linarith
  have m := coined_moment ha (roundCoin k) (G := fun e => ex (θ + lg (sd / 2 ^ k) ((C + e) / 2 ^ k) - lg sd 0))
    (fun _ => ENNReal.ofReal_ne_top) (fun e => gauss (sd / 2 ^ k) ((C + e) / 2 ^ k)) fun e => gauss (sd / 2 ^ k) (c + e / 2 ^ k)
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (m.trans_le ((ENNReal.tsum_le_tsum fun e =>
    mul_le_mul_right ?_ _).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])))
  · refine mul_le_mul_left (mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by linarith)) _) _
    rw [real_apply, coin_apply]; split_ifs
    · exact (h _).trans_eq (by rw [exact_mass hs, add_sub_assoc, ex_add θ]; ring)
    · exact zero_le
  · obtain ⟨u, u', q⟩ := coin_moment (a := a) hs k C e c θ
    refine q.trans_le (ex_mono ?_)
    have x : a * (a - 1) * (C - 2 ^ k * c) ^ 2 / (2 * sd ^ 2) ≤ a * (a - 1) * r ^ 2 / (2 * sd ^ 2) := by
      have := sq_le_sq' (abs_le.1 hr).1 (abs_le.1 hr).2
      have : 0 < a := by linarith
      gcongr
    have z : (a - 1) * (a / (a - 1) * (θ + Engine.delta (sd / 2 ^ k)) + a * r ^ 2 / (2 * sd ^ 2)) =
        a * θ + a * Engine.delta (sd / 2 ^ k) + a * (a - 1) * r ^ 2 / (2 * sd ^ 2) := by field_simp
    nlinarith [lg_le s0 u, lg_le s0 u', lg_zero hs]
end Graupel.Proof.Round
