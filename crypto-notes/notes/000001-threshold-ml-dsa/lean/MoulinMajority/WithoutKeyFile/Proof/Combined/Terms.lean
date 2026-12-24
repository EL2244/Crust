import MoulinMajority.Model.Coordinator
import MoulinMajority.Proof.ByteFigure
open MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile _root_.Real
open Common (Gains)
open Moulin.Proof.Box (X)
open Moulin.Proof.Chain (eTable_le moves_le)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {v : Gains} {x : ℝ}

theorem near_le {c y κ X' E Z B : ℝ} (h : Near c (y + κ) X' E) (c0 : 0 ≤ c) (hX : X' ≤ x) (hE : y + E ≤ B) (hk : κ ≤ Z) :
    c ≤ (x + √(Z + B)) ^ 2 := by
  simpa only [add_zero] using Byte.near_final (B₂ := 0) h c0 hX (hE.trans_eq (add_zero B).symm) hk

def lattice (G : Setup) (Y : ℝ) : ℝ :=
  1.001 * G.maxKeys * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
def Solved (k : Kit G) (A : ByteAdversary G Win) (Y : ℝ) : Prop :=
  ∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) A)))
    Chain.mlwe ((toMLWE G.caps).run D) + Shared.Gauss.selfTarget ((toSelfTarget G.caps).run D) ≤ Y

theorem bound_of_core (t : ∃ q d h : ℕ, q + h ≤ 2 ^ 190 ∧ ∀ C n0 n1 K D,
      coreBound C Chain.law21 ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D ≤
        coreBound C Chain.law21 (Gains.quantum q d h) (K + n1 + n0) D) {A : ByteAdversary G Win} {M : ℕ} {Y : ℝ} (hnb : G.maxRuns ≤ 2 ^ 64) (hR : G.maxKeys ≤ 2 ^ 23)
    (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 60) (hM : M ≤ 2 ^ 81) (hY : Solved k A Y) :
    checkError G + samplerFactor G * bound G.caps Chain.law21 4096
      ((((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (M + 2) + 2)))
      (32 * (2 ^ 30 * (M + 2) + 2)) ((simulator G).run (reduced (k := k) A)) ≤ 1 / 2 ^ 89 + lattice G Y := by
  obtain ⟨q, d, h, few, core⟩ := t
  unfold lattice
  set T : ℝ := 1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) with hT
  have sum : bound G.caps Chain.law21 4096
      ((((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (M + 2) + 2)))
      (32 * (2 ^ 30 * (M + 2) + 2)) ((simulator G).run (reduced (k := k) A)) ≤ G.maxKeys * T := by
    refine (sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul]; rfl)
    have c := core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) (show G.maxAttempts ≤ 2 ^ 64 by omega)
      (n := q) (d := d) (h := h)
      (k := 34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2)) (by
        have e : 34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) ≤ 2 ^ 130 := by omega
        calc _ = q + h + (34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2)) := by ring
          _ ≤ 2 ^ 190 + 2 ^ 130 := Nat.add_le_add few e
          _ ≤ 2 ^ 300 := by norm_num) _ (hY κ (mem_range.1 hκ))
    refine add_le_add eTable_le (mul_le_mul (moves_le (Nat.zero_le _)) ?_ (rpow_nonneg (core_nonneg ..) _) (by norm_num))
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow (core_nonneg ..) ((core ..).trans c) (by norm_num)
  have S0 : 0 ≤ (G.maxKeys : ℝ) * T := by
    rcases Nat.eq_zero_or_pos G.maxKeys with h0 | hp
    · rw [h0, Nat.cast_zero, zero_mul]
    · have Y0 : 0 ≤ Y := (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg).trans (hY 0 hp)
      exact mul_nonneg (Nat.cast_nonneg _) (by rw [hT]; positivity)
  refine add_le_add (floor_le hnb) ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left sum (exp_pos _).le).trans (mul_le_mul_of_nonneg_right (ratio_le hR (by omega)) S0)

theorem keys_le (hR : G.maxKeys ≤ 2 ^ 23) : (G.maxKeys : ℝ) / 2 ^ 146 ≤ 1 / 2 ^ 123 :=
  calc (G.maxKeys : ℝ) / 2 ^ 146 ≤ 2 ^ 23 / 2 ^ 146 := by gcongr; exact_mod_cast hR
    _ = _ := by norm_num
theorem rare_le (hnb : G.maxRuns ≤ 2 ^ 64) (hR : G.maxKeys ≤ 2 ^ 23) : blameError G ≤ 1 / 2 ^ 87 := by
  have := floor_le hnb
  unfold blameError
  linarith [keys_le hR, show (2 : ℝ) * (1 / 2 ^ 89) + 1 / 2 ^ 123 ≤ 1 / 2 ^ 87 by norm_num]

end MoulinMajority.WithoutKeyFile.OnBytes
