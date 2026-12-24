import Refine.Pingo.Statement.Shape
import Pingo.Scores.Proof.Fixed.Centre
/-! # The table of cosines -/
noncomputable section
namespace Refine.Pingo
open Real _root_.Pingo.Squares pingo Aeneas.Std Rust
namespace Sh

/-- 2^400 times the nested roots that give cos(pi/256), rounded down. -/
def halves : List ℕ := [0,
  3651852799026777386428683725405899710654181182091094582984979297199391770309136083180361191155159675887413924060869041897,
  4771375620388520653635085299452655700289768294854279050694454451119612297358967470827959176655919494606687663179900760466,
  5065265341501352567074198528547254940546205517388229567560500446841019022825398218155476238899807114584763151277201642927,
  5139631278246467713079804278238899209279589038559640084026208525492302171517119656450879682984363659601044049304680144365,
  5158278890039129317020437961948227703168919813166620261558428212470429012511265263750841759346263223366093363946273052415,
  5162944305403799761741193089129547728241849220205188688493543088508316604163557328803685306863487547122488917923449678895,
  5164110878840438824036486397930463846476066585637600692164203331620966182888424723436448287073414607627435350052061692219]
def half (k : ℕ) : ℕ := halves[k]!
theorem halves_step : ∀ k < 7, half (k + 1) ^ 2 ≤ (2 * 2 ^ 400 + half (k)) * 2 ^ 400 ∧
    (2 * 2 ^ 400 + half (k) + 2) * 2 ^ 400 ≤ (half (k + 1) + 2) ^ 2 := by decide +kernel
theorem root_step {S x y z : ℝ} (hS : 0 < S) (y0 : 0 ≤ y) (p : 0 ≤ z) (a : x ≤ S * z) (b : S * z ≤ x + 2) (c : y ^ 2 ≤ (2 * S + x) * S)
    (d : (2 * S + x + 2) * S ≤ (y + 2) ^ 2) : y ≤ S * √(2 + z) ∧ S * √(2 + z) ≤ y + 2 := by
  have e : (S * √(2 + z)) ^ 2 = (2 * S + S * z) * S := by rw [mul_pow, sq_sqrt (by linarith)]; ring
  have q : 0 ≤ S * √(2 + z) := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (c.trans (e ▸ mul_le_mul_of_nonneg_right (by linarith) hS.le)) q).2,
    (abs_le_of_sq_le_sq' (e ▸ (mul_le_mul_of_nonneg_right (by linarith) hS.le).trans d) (by linarith)).2⟩
theorem halves_near : ∀ k ≤ 7, (half (k) : ℝ) ≤ 2 ^ 400 * sqrtTwoAddSeries 0 k ∧ 2 ^ 400 * sqrtTwoAddSeries 0 k ≤ half (k) + 2
  | 0, _ => by simp [show half 0 = 0 from rfl]
  | k + 1, h => by
    obtain ⟨a, b⟩ := halves_near k (by omega)
    obtain ⟨c, d⟩ := halves_step k (by omega)
    exact root_step (by positivity) (Nat.cast_nonneg _) (sqrtTwoAddSeries_zero_nonneg k) a b (by exact_mod_cast c) (by exact_mod_cast d)
def first : ℤ := (half (7) / 2 : ℕ)
theorem first_near : |(first : ℝ) - 2 ^ 400 * cos (π / 256)| ≤ 2 := by
  obtain ⟨a, b⟩ := halves_near 7 le_rfl
  have e := cos_pi_over_two_pow 7
  have c : (2 * first : ℝ) ≤ half (7) ∧ (half (7) : ℝ) ≤ 2 * first + 1 := by
    have : 2 * first ≤ (half (7) : ℕ) ∧ ((half (7) : ℕ) : ℤ) ≤ 2 * first + 1 := by unfold first; omega
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  rw [show (256 : ℝ) = 2 ^ (7 + 1) by norm_num, e, abs_le]
  generalize (2 : ℝ) ^ 400 = S at *
  constructor <;> linarith
/-- Two values in a row of the recurrence for 2^400 cos(pi j/256). -/
def chain : ℕ → ℤ × ℤ
  | 0 => (2 ^ 400, first)
  | j + 1 => ((chain j).2, 2 * first * (chain j).2 / 2 ^ 400 - (chain j).1)
theorem chain_step {S c c' u u' v v' w E : ℝ} (hS : 0 < S) (h1 : |c - S * c'| ≤ 2) (h0 : |c| ≤ S) (hu : |u - S * u'| ≤ E) (hv : |v - S * v'| ≤ 3 * E)
    (v1 : |v'| ≤ 1) (hw : |w - 2 * c * v / S| ≤ 1) (hE : 3 ≤ E) : |w - u - S * (2 * c' * v' - u')| ≤ 3 * (3 * E) := by
  have e : w - u - S * (2 * c' * v' - u') = (w - 2 * c * v / S) + 2 * (c / S * (v - S * v')) + 2 * (v' * (c - S * c')) - (u - S * u') := by
    field_simp; ring
  have a : |c / S * (v - S * v')| ≤ 1 * (3 * E) := by
    rw [abs_mul]; exact mul_le_mul (by rw [abs_div, abs_of_pos hS, div_le_one hS]; exact h0) hv (abs_nonneg _) zero_le_one
  have b : |v' * (c - S * c')| ≤ 1 * 2 := by rw [abs_mul]; exact mul_le_mul v1 h1 (abs_nonneg _) zero_le_one
  rw [e, abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2, hu.1, hu.2, hw.1, hw.2]
theorem chain_near : ∀ j : ℕ, |((chain j).1 : ℝ) - 2 ^ 400 * cos (π * j / 256)| ≤ 3 ^ (j + 1) ∧
    |((chain j).2 : ℝ) - 2 ^ 400 * cos (π * (j + 1 : ℕ) / 256)| ≤ 3 * 3 ^ (j + 1)
  | 0 => ⟨by simp [chain], by simpa [chain] using first_near.trans (by norm_num)⟩
  | j + 1 => by
    obtain ⟨a, b⟩ := chain_near j
    refine ⟨b.trans_eq (by ring), ?_⟩
    have f : |first| ≤ 2 ^ 400 := by decide +kernel
    have e : cos (π * (j + 1 + 1 : ℕ) / 256) = 2 * cos (π / 256) * cos (π * (j + 1 : ℕ) / 256) - cos (π * j / 256) := by
      have := cos_add_cos (π * (j + 1 + 1 : ℕ) / 256) (π * j / 256)
      rw [show (π * (j + 1 + 1 : ℕ) / 256 + π * j / 256) / 2 = π * (j + 1 : ℕ) / 256 by push_cast; ring,
        show (π * (j + 1 + 1 : ℕ) / 256 - π * j / 256) / 2 = π / 256 by push_cast; ring] at this
      linarith
    have w := Pingo.Scores.Fixed.floor_pow (2 * first * (chain j).2) 400
    rw [e, chain, pow_succ (3 : ℝ) (j + 1), mul_comm _ (3 : ℝ)]
    push_cast at w ⊢
    exact chain_step (by positivity) first_near (by exact_mod_cast f) a (by exact_mod_cast b) (abs_cos_le_one _) w
      (le_self_pow₀ (by norm_num) (by omega))
theorem table_near : ∀ j < 129, 2 ^ 280 * (2 * (shape.COS.val[j]!).val - 1) + 2 * 3 ^ (j + 1) < 2 * (chain j).1 ∧
    2 * (chain j).1 + 2 * 3 ^ (j + 1) < 2 ^ 280 * (2 * (shape.COS.val[j]!).val + 1) ∧ |(shape.COS.val[j]!).val| ≤ 2 ^ 120 := by
  unfold shape.COS; decide +kernel
set_option exponentiation.threshold 400 in
theorem near (j : ℕ) (h : j < 129) : |2 ^ 120 * cos (π * j / 256) - (shape.COS.val[j]!).val| < 1 / 2 := by
  obtain ⟨a, b, -⟩ := table_near j h
  have a : (2 : ℝ) ^ 280 * (2 * (shape.COS.val[j]!).val - 1) + 2 * 3 ^ (j + 1) < 2 * (chain j).1 := by exact_mod_cast a
  have b : 2 * ((chain j).1 : ℝ) + 2 * 3 ^ (j + 1) < 2 ^ 280 * (2 * (shape.COS.val[j]!).val + 1) := by exact_mod_cast b
  have c := abs_le.1 (chain_near j).1
  rw [show (2 : ℝ) ^ 400 = 2 ^ 280 * 2 ^ 120 by rw [← pow_add], mul_assoc] at c
  have p : (0 : ℝ) < 2 ^ 280 := by positivity
  generalize (2 : ℝ) ^ 280 = P, (2 : ℝ) ^ 120 * cos (π * j / 256) = y, ((shape.COS.val[j]!).val : ℝ) = n, (3 : ℝ) ^ (j + 1) = E at *
  rw [abs_lt]
  constructor <;> refine lt_of_mul_lt_mul_left ?_ p.le <;> linarith [c.1, c.2]
theorem round_near {y : ℝ} {n : ℤ} (h : |y - n| < 1 / 2) : round y = n := by
  rw [abs_lt] at h
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith [h.1, h.2]
/-- The model's cosine, by the table. -/
theorem cosine_eq (m : ℕ) : let j := if m % 512 > 256 then 512 - m % 512 else m % 512
    cosine m = if j > 128 then -(shape.COS.val[256 - j]!).val else (shape.COS.val[j]!).val := by
  intro j
  have e : cos (π * m / 256) = cos (π * j / 256) := by
    have : (m : ℝ) = (m % 512 : ℕ) + 512 * (m / 512 : ℕ) := by exact_mod_cast (Nat.mod_add_div m 512).symm
    rw [show π * m / 256 = π * (m % 512 : ℕ) / 256 + (m / 512 : ℕ) * (2 * π) by rw [this]; ring, cos_add_nat_mul_two_pi]
    simp only [j]; split_ifs with c
    · rw [Nat.cast_sub (by omega), show π * ((512 : ℕ) - (m % 512 : ℕ) : ℝ) / 256 = 2 * π - π * (m % 512 : ℕ) / 256 by push_cast; ring, cos_two_pi_sub]
    · rfl
  have hj : j ≤ 256 := by simp only [j]; split_ifs <;> omega
  rw [cosine, e]
  split_ifs with c
  · have := near (256 - j) (by omega)
    rw [Nat.cast_sub hj, show π * ((256 : ℕ) - j : ℝ) / 256 = π - π * j / 256 by push_cast; ring, cos_pi_sub] at this
    exact round_near (by rw [← abs_neg]; convert this using 2; push_cast; ring)
  · exact round_near (near j (by omega))
theorem cosine_le (m : ℕ) : |cosine m| ≤ 2 ^ 120 := by
  have := cosine_eq m
  dsimp only at this
  rw [this]
  generalize hj : (if m % 512 > 256 then 512 - m % 512 else m % 512) = j
  split_ifs
  · rw [abs_neg]; exact (table_near _ (by omega)).2.2
  · exact (table_near _ (by omega)).2.2
end Sh

end Refine.Pingo
