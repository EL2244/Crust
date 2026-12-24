import RerandomisableKeys.SlotsClass
import RerandomisableKeys.SlotsFourier
/-! The last sum of X at N = 384, δ = 512, l = 10, k = 6: (a) for 2 and 3 slots, (b) up to 73, (c) above. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset Matrix
/-- (b): the short vector has kB coordinates of size at most mB, and every class a point of sup norm pB -/
def kB (s : ℕ) : ℕ := min 256 (23 * s)
def mB (s : ℕ) : ℕ := (List.range 200).countP fun m => (m + 1) ^ kB s ≤ q ^ s
def pB (s : ℕ) : ℕ := (List.range 3000).countP fun p => 25 * (p + 1) ^ 2 < 78 * (kB s * mB s ^ 2)
/-- (c): the largest difference that Lemma 2 excludes -/
def mC (s : ℕ) : ℕ := (List.range 400).countP fun m => (256 * (m + 1) ^ 2) ^ 128 < q ^ s
def bd (N s : ℕ) : ℚ :=
  if s ≤ 3 then (1 + q ^ s / 2 ^ (if s = 2 then 62 else if N = 384 then 54 else 70)) / q ^ s
  else if s ≤ 73 then ((N + 2 * pB s) ^ 256 : ℕ) / q ^ s / N ^ 256 else ((N / (mC s + 1) + 1) ^ 256 : ℕ) / N ^ 256
theorem okB : ∀ s ≤ 73, 3 < s → q ^ s < (mB s + 1) ^ kB s ∧ 0 < kB s * mB s ^ 2 ∧ 78 * (kB s * mB s ^ 2) ≤ 25 * (pB s + 1) ^ 2 := by decide +kernel
theorem okC : ∀ s ≤ 140, 73 < s → (256 * mC s ^ 2) ^ 128 < q ^ s := by decide +kernel
theorem sum_bd : ∑ s ∈ Icc 2 140, (Nat.descFactorial 256 s / s.factorial : ℕ) * (bd 384 s ^ 10 * (q ^ s * bd 512 s) ^ 6) ≤ 33000 / q ^ 20 := by decide +kernel
theorem col_bd {N : ℕ} (n : N = 384 ∨ N = 512) {S : Finset (Fin 256)} (l : 2 ≤ S.card) (u : S.card ≤ 140) : col N S ≤ bd N S.card := by
  have : NeZero N := ⟨by omega⟩
  unfold bd
  by_cases h : S.card ≤ 3
  · rw [if_pos h]; push_cast; rw [le_div_iff₀' (by positivity)]
    obtain e | e : S.card = 2 ∨ S.card = 3 := by omega
    all_goals obtain rfl | rfl := n
    · simpa [e] using col_a (S := S) (b := 7) (r := 3) (k := 62) (κ := 0.77) (by norm_num) (by norm_num [e]) (by norm_num)
    · simpa [e] using col_a (S := S) (b := 9) (r := 1) (k := 62) (κ := 0.77) (by norm_num) (by norm_num [e]) (by norm_num)
    · simpa [e] using col_a (S := S) (b := 7) (r := 3) (k := 54) (κ := 0.68) (by norm_num) (by norm_num [e]) (by norm_num)
    · simpa [e] using col_a (S := S) (b := 9) (r := 1) (k := 70) (κ := 0.68) (by norm_num) (by norm_num [e]) (by norm_num)
  · rw [if_neg h]; split_ifs with h'
    · obtain ⟨a, b, c⟩ := okB _ h' (by omega)
      exact (col_b (min_le_left _ _) a b c).trans_eq (by simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast])
    · exact (col_c (okC _ u (by omega))).trans_eq (by simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast])
theorem col_sum : ∑ S ∈ univ.filter (fun S : Finset (Fin 256) => 2 ≤ S.card ∧ S.card ≤ 140), col 384 S ^ 10 * ((q : ℝ) ^ S.card * col 512 S) ^ 6 ≤ 33000 / (q : ℝ) ^ 20 := by
  let g (s : ℕ) : ℝ := bd 384 s ^ 10 * (q ^ s * bd 512 s) ^ 6
  refine (sum_le_sum (g := fun S => g S.card) fun S h => ?_).trans ?_
  · obtain ⟨l, u⟩ := (mem_filter.1 h).2
    exact mul_le_mul (pow_le_pow_left₀ col_nonneg (col_bd (.inl rfl) l u) _) (pow_le_pow_left₀ (mul_nonneg (by positivity) col_nonneg)
      (mul_le_mul_of_nonneg_left (col_bd (.inr rfl) l u) (by positivity)) _) (Even.pow_nonneg (by decide) _) (Even.pow_nonneg (by decide) _)
  rw [← sum_fiberwise_of_maps_to (t := Icc 2 140) (g := card) fun S h => mem_Icc.2 (mem_filter.1 h).2]
  have b := (Rat.cast_le (K := ℝ)).2 sum_bd
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at b
  refine le_trans (sum_le_sum fun s h => le_of_eq ?_) b
  rw [sum_congr rfl fun S h => congrArg g (mem_filter.1 h).2, sum_const, nsmul_eq_mul, ← Nat.choose_eq_descFactorial_div_factorial,
    show filter _ _ = powersetCard s univ by ext S; have := mem_Icc.1 h; simp; omega, card_powersetCard, card_fin]
#print axioms col_sum
end EitherOrderSigning.ManyMessageSet.Slots
