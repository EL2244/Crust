import Ogive.Statement.Rows
import Rime.Proof.Bound.NumPlain
/-! # The loss of ideal rejection for two pairs -/
noncomputable section
set_option exponentiation.threshold 2100
namespace Ogive.Ints
open Real Rime.Constants Rime.Num

def shapeOf (ρ : Row) : Shape := ⟨ρ.V, 64 * ρ.V, ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off⟩
/-- Certificates for the envelope of the charge of a release at the order 2^12. -/
def certs : List Cert := [
  ⟨1096052968847, -75740225, 2553, [3164, 3453, 3564, 3605, 3612, 3617, 3620, 3623, 3626, 3629, 3632, 3635, 3639, 3644, 3651, 3661, 3679, 3714, 3796, 4034, 4183]⟩,
  ⟨1095841802392, -83549720, 1773, [2196, 2397, 2474, 2502, 2508, 2511, 2513, 2515, 2517, 2519, 2521, 2523, 2525, 2528, 2532, 2538, 2548, 2567, 2609, 2724, 3024]⟩]
def Certified (s : Shape) (K Λ : ℕ) (c : Cert) : Prop := s.Fine 1 ∧ shapeOk s 4096 c 48 = true ∧ gOk s c ∧ s.Z ≤ 4 * s.L ∧
  (2 ^ 64 * K : ℕ) * ((1 + 1 / 2 ^ 20) * (gUp s c + 4096 ^ 2 / 2 ^ 115) + (4 * 4096 ^ 2 * (1 / 2 ^ 48) ^ 2 + 4096 / 2 ^ 108)) ≤ (Λ : ℚ)
instance (s K Λ c) : Decidable (Certified s K Λ c) := by unfold Certified Shape.Fine gOk; infer_instance
theorem certified : ∀ r ∈ Pairs.rows, ∃ c ∈ certs, Certified (shapeOf r.1) r.2 (if r.2 = 12 then 1290 else 1145) c := by decide +kernel
theorem log_ec {a : ℝ} (h : 0 ≤ a) : a * log ec ≤ a / 2 ^ 108 := by
  have := log_le_sub_one_of_pos (zero_lt_one.trans_le one_le_ec)
  rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by linarith [ec_near]) h
theorem loss_le {ρ : Row} {K Λ c} (h : Certified (shapeOf ρ) K Λ c) {m : ℕ} (hm : m ≤ 2 ^ 64 * K) : Pairs.loss ρ 4096 m ≤ Λ := by
  obtain ⟨f, s, g, hL, k⟩ := h
  have k' := (Rat.cast_le (K := ℝ)).2 k
  rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at k'
  change m * (ec ^ (4096 : ℝ) * exp (fR (shapeOf ρ) 4096 (shapeOf ρ).bmax) * gb (shapeOf ρ) 4096 + (fF (shapeOf ρ) 4096 + 4096 * log ec)) ≤ _
  generalize shapeOf ρ = σ at *
  have Z0 : (0 : ℝ) < σ.Z := f.Z_pos
  have L1 : (1 / 4 : ℝ) ≤ σ.L / σ.Z := by
    rw [le_div_iff₀ Z0]; have : (σ.Z : ℝ) ≤ 4 * σ.L := by exact_mod_cast hL
    linarith
  have M1 : 5 / 4 ≤ σ.M := by change _ ≤ exp (σ.L / σ.Z); linarith [add_one_le_exp ((σ.L : ℝ) / σ.Z)]
  have G := gUp_nonneg g
  have r := Rime.Num.rpow_small (y := ec - 1) (p := 4096) (z := 1 / 2 ^ 90) (by linarith [one_le_ec]) (by norm_num)
    (by linarith [ec_near]) (by norm_num) (by norm_num)
  rw [add_sub_cancel] at r
  have t := top_small f s le_rfl; have gb1 := gb_le f s le_rfl g; have f1 := fF_le f s le_rfl M1
  push_cast at t gb1 f1 k'
  have e : exp (fR σ 4096 σ.bmax) ≤ 1 + 2 * (1 / 2 ^ 26) := exp_small t (by norm_num) (by norm_num)
  have small := add_le_add f1 (log_ec (show (0 : ℝ) ≤ 4096 by norm_num))
  have x : ec ^ (4096 : ℝ) * exp (fR σ 4096 σ.bmax) * gb σ 4096 ≤ (1 + 1 / 2 ^ 20) * (gUp σ c + 4096 ^ 2 / 2 ^ 115) :=
    (mul_le_mul_of_nonneg_left gb1 (mul_nonneg (rpow_nonneg (by linarith [one_le_ec]) _) (exp_pos _).le)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul r e (exp_pos _).le (by norm_num)) (by positivity)).trans (by norm_num; nlinarith))
  have q : (m : ℝ) ≤ 18446744073709551616 * K := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_left (add_le_add x small) (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right q (by positivity)).trans k')
theorem loss_row {r} (h : r ∈ Pairs.rows) {m : ℕ} (hm : m ≤ 2 ^ 64 * r.2) : Pairs.loss r.1 4096 m ≤ if r.2 = 12 then 1290 else 1145 := by
  obtain ⟨c, -, k⟩ := certified r h
  exact (loss_le k hm).trans (by split_ifs <;> norm_num)
theorem losses : Pairs.Losses := fun _ h => loss_row h le_rfl
end Ogive.Ints
