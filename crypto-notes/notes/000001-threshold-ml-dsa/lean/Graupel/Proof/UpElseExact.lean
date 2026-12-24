import Graupel.Proof.UpElseWitSpec
import Graupel.Proof.UpFitSum
noncomputable section
namespace Graupel.Proof.Up.Sums.Wit
open Classical Finset Function Common
open Graupel.Proof.Sign (Top)
open Graupel (Within)
variable {Z α β : Type} {V : Z → Type} {t n : ℕ}

theorem of_draw {g : (z : Z) → V z} {p : PMF α} {f : α → Prog Z V β} {b} (h : b ∈ (fixed g (sample p >>= f)).support) :
    ∃ a ∈ p.support, b ∈ (fixed g (f a)).support := (PMF.mem_support_bind_iff ..).1 h
theorem trit_small {x : ℤ} (h : x ∈ ternary.support) : |x| ≤ 1 := by
  obtain ⟨⟨a, b⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  cases a <;> cases b <;> simp
theorem of_each {n : ℕ} {P : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n P).support) (i) : v i ∈ (P i).support := by
  rw [PMF.mem_support_iff, each_apply] at h; exact prod_ne_zero_iff.1 h i (mem_univ i)

theorem q6_big : (2 : ℝ) ^ 166 ≤ realQ := by norm_num [realQ]
theorem aims_near (r : ℝ) : ∃ e, |e| ≤ 1 / 2 ^ 167 ∧ EqModOne (near r) (r + e) := by
  have Q : 0 < realQ := lt_of_lt_of_le (by positivity) q6_big
  refine ⟨round (realQ * r) / realQ - r, ?_, ?_⟩
  · rw [show round (realQ * r) / realQ - r = -(realQ * r - round (realQ * r)) / realQ by field_simp; ring,
      abs_div, abs_neg, abs_of_pos Q, div_le_iff₀ Q]
    linarith [abs_sub_round (realQ * r), q6_big]
  · rw [add_sub_cancel, EqModOne, near, ZMod.toAddCircle_intCast, q6]
theorem within_near {m : ℕ} {x : Fin m → ZQ} {r r' : Fin m → ℝ} {cap : ℝ} (e : ∀ i, x i = near (r' i))
    (s : ∀ i, ∃ z : ℤ, r i = r' i + z) (hm : m ≤ 2 ^ 12) (c : 1 / 2 ^ 161 ≤ cap) : Within x r cap := by
  choose y hy a using fun i => aims_near (r' i)
  refine ⟨y, (sum_le_card_nsmul _ _ ((1 / 2 ^ 167) ^ 2) fun i _ => sq_le_sq' (abs_le.1 (hy i)).1 (abs_le.1 (hy i)).2).trans ?_, fun i => ?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) c 2)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 2 ^ 12 by exact_mod_cast hm) (by positivity)).trans (by norm_num)
  · obtain ⟨z, hz⟩ := s i
    exact e i ▸ (a i).shift z (by rw [hz]; ring)
theorem within_zero {m : ℕ} {cap : ℝ} : Within (fun _ : Fin m => 0) 0 cap := ⟨0, by simp [sq_nonneg], fun _ => by simp [EqModOne]⟩
theorem small_le {x : ℝ} (k : ℕ) (h : -(k : ℝ) ≤ x) : 1 / 2 ^ k ≤ (2 : ℝ) ^ x := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]; exact Real.rpow_le_rpow_of_exponent_le one_le_two h
end Graupel.Proof.Up.Sums.Wit
