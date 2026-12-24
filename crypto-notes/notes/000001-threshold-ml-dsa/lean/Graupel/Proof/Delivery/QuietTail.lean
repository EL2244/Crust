import Graupel.Proof.Delivery.QuietMoment
import Graupel.Statement.Liveness
open Graupel.Proof
/-! # Graupel: the signers' rounded noise stays inside the margins of decoding

What a signer adds to its scaled share is the noise and one rounding. Over the noise, the rounding is nearly uniform on
an interval of length 1 around 0, so the sum has exponential moments like a normal value with a quarter more variance.
The signers draw independently, and Chernoff's bound gives the tails of the three sums. -/
noncomputable section
namespace Graupel.Luck.Quiet
open Classical Finset Real Common Graupel.Live
open Common (mean mean_mono mean_mul mean_add mean_sum)
open Graupel.Proof.Round (most)
open scoped ENNReal
variable {Ω : Type} {m : ℕ}

/-- The noise and the rounding that a signer adds to the integer C, read on the grid of d. -/
def extra (d : Noise) (C : ℤ) (u : NoiseBytes) : ℝ := roundGrid d.bits C (d.value u) - C / 2 ^ d.bits
/-- Under P, the values X j of the signers of S are independent and uniform. -/
def Independent {β : Type} [Fintype β] [Nonempty β] (P : PMF Ω) (S : Finset Party) (X : Party → Ω → β) : Prop :=
  ∀ φ : Party → β → ℝ≥0∞, mean P (fun ω => ∏ j ∈ S, φ j (X j ω)) = ∏ j ∈ S, mean (unif β) (φ j)

section
variable {P : PMF Ω} {S : Finset Party} {X : Party → Ω → Fin m → NoiseBytes}
/-- The moment of the sum over the signers at one coordinate. -/
theorem sum_mgf (h : Independent P S X) (d : Noise) (C : Party → ℤ) (i : Fin m) {n : ℕ} (hn : #S ≤ n) {l : ℝ} (hl : l ≤ 1) :
    mean P (fun ω => .ofReal (exp (l * ∑ j ∈ S, extra d (C j) (X j ω i)))) ≤
      .ofReal (exp (n * (1 / 10 ^ 8 + l ^ 2 * (most (drawOf d) ^ 2 + 1 / 4) / 2))) := by
  simp only [mul_sum, Tail.ofReal_exp_sum]
  rw [h fun j x => .ofReal (exp (l * extra d (C j) (x i)))]
  have one (j : Party) := (Tail.mean_unif_at i fun u : NoiseBytes => ENNReal.ofReal (exp (l * extra d (C j) u))).trans_le
    (rounded_mgf d (C j) hl)
  refine (prod_le_prod' fun j _ => one j).trans ?_
  rw [prod_const, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)))
/-- Chernoff's bound at one coordinate, on both sides. -/
theorem sum_tail (h : Independent P S X) (d : Noise) (C : Party → ℤ) (i : Fin m) {n : ℕ} (hn : #S ≤ n) {l M c : ℝ}
    (h0 : 0 ≤ l) (hl : l ≤ 1) (hc : exp (n * (1 / 10 ^ 8 + l ^ 2 * (most (drawOf d) ^ 2 + 1 / 4) / 2) - l * M) ≤ c) :
    mean P (fun ω => if |∑ j ∈ S, extra d (C j) (X j ω i)| ≤ M then 0 else 1) ≤ .ofReal (2 * c) := by
  have up := sum_mgf h d C i hn hl
  have down := sum_mgf h d C i hn (l := -l) (by linarith)
  rw [neg_sq] at down
  have point (Y : ℝ) : (if |Y| ≤ M then 0 else 1 : ℝ≥0∞) ≤
      .ofReal (exp (-(l * M))) * .ofReal (exp (l * Y)) + .ofReal (exp (-(l * M))) * .ofReal (exp (-l * Y)) := by
    split_ifs with u
    · exact zero_le
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    rcases lt_abs.1 (not_le.1 u) with v | v
    · exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
    · exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  refine (mean_mono P fun ω _ => point _).trans ?_
  rw [mean_add, mean_mul, mean_mul]
  refine (add_le_add (mul_le_mul' le_rfl up) (mul_le_mul' le_rfl down)).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, neg_add_eq_sub]
  exact ENNReal.ofReal_le_ofReal (by linarith)
end
/-- The union bound over the first K coordinates. -/
theorem union_tail (P : PMF Ω) (K : ℕ) (ok : Fin m → Ω → Prop) {c : ℝ}
    (h : ∀ i, mean P (fun ω => if ok i ω then 0 else 1) ≤ .ofReal c) :
    mean P (fun ω => if ∀ i : Fin m, i.val < K → ok i ω then 0 else 1) ≤ .ofReal (K * c) := by
  have point (ω : Ω) : (if ∀ i : Fin m, i.val < K → ok i ω then 0 else 1 : ℝ≥0∞) ≤
      ∑ i ∈ univ.filter fun i : Fin m => i.val < K, if ok i ω then 0 else 1 := by
    split_ifs with u
    · exact zero_le
    obtain ⟨i, hi, no⟩ : ∃ i : Fin m, i.val < K ∧ ¬ ok i ω := by simpa using u
    exact (if_neg no).ge.trans (single_le_sum (f := fun i => if ok i ω then (0 : ℝ≥0∞) else 1) (fun _ _ => zero_le)
      (mem_filter.2 ⟨mem_univ i, hi⟩))
  have few : #(univ.filter fun i : Fin m => i.val < K) ≤ K :=
    (card_le_card_of_injOn Fin.val (fun i hi => by simpa using hi) Fin.val_injective.injOn).trans_eq (card_range K)
  refine (mean_mono P fun ω _ => point ω).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  exact mul_le_mul' (by exact_mod_cast few) le_rfl
theorem exp_small (n : ℕ) {x y c : ℝ} (hx : 0 ≤ x) (hy : y ≤ -(n + x)) (hc : 1 ≤ c * (2.718 ^ n * (1 + x / 10) ^ 10)) :
    exp y ≤ c := by
  have a : (2.718 : ℝ) ^ n ≤ exp n := by
    rw [← exp_one_pow]; exact pow_le_pow_left₀ (by norm_num) (exp_one_gt_d9.le.trans' (by norm_num)) n
  have b : (1 + x / 10) ^ 10 ≤ exp x := by
    rw [show exp x = exp (x / 10) ^ 10 by rw [← exp_nat_mul]; congr 1; push_cast; ring]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) 10
  have p : (0 : ℝ) < 2.718 ^ n * (1 + x / 10) ^ 10 := by positivity
  have c0 : 0 < c := (mul_pos_iff_of_pos_right p).1 (by linarith)
  refine (exp_le_exp.2 hy).trans ?_
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), exp_add]
  exact hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul a b (by positivity) (exp_pos _).le) c0.le)
theorem signers_le (S : Finset Party) : #S ≤ 128 := by simpa using card_le_univ S
theorem flood_tail {P : PMF Ω} {S : Finset Party} {X : Party → Ω → Fin m → NoiseBytes} (h : Independent P S X)
    (C : Party → ℤ) (i : Fin m) :
    mean P (fun ω => if |∑ j ∈ S, extra .flood (C j) (X j ω i)| ≤ 2 ^ 7 - 1 then 0 else 1) ≤ .ofReal (2 * (46 / 10 ^ 8)) :=
  sum_tail h .flood C i (signers_le S) (l := 0.233) (by norm_num) (by norm_num)
    (exp_small 14 (x := 0.7) (by norm_num) (by norm_num [most, drawOf]) (by norm_num))

theorem value_tail {P : PMF Ω} {S : Finset Party} {X : Party → Ω → Fin 1 → NoiseBytes} (h : Independent P S X)
    (C : Party → ℤ) :
    mean P (fun ω => if |∑ j ∈ S, extra .flood (C j) (X j ω 0)| ≤ 2 ^ 7 - 1 then 0 else 1) ≤ .ofReal (1 / 10 ^ 6) :=
  (flood_tail h C 0).trans (ENNReal.ofReal_le_ofReal (by norm_num))
theorem lock_tail {P : PMF Ω} {S : Finset Party} {X : Party → Ω → LockPlace → NoiseBytes} (h : Independent P S X)
    (C : Party → LockPlace → ℤ) :
    mean P (fun ω => if ∀ p : LockPlace, p.val < lockPlaces #S →
      |∑ j ∈ S, extra .lock (C j p) (X j ω p)| ≤ 2 ^ (10 - symbolBits #S) - 1 then 0 else 1) ≤ .ofReal 0.033 := by
  have go {n K : ℕ} {l M c : ℝ} (hn : #S ≤ n) (hK : lockPlaces #S ≤ K) (hM : (2 : ℝ) ^ (10 - symbolBits #S) - 1 = M)
      (h0 : 0 ≤ l) (hl : l ≤ 1) (hc : exp (n * (1 / 10 ^ 8 + l ^ 2 * (most (drawOf .lock) ^ 2 + 1 / 4) / 2) - l * M) ≤ c)
      (fin : K * (2 * c) ≤ 0.033) : mean P (fun ω => if ∀ p : LockPlace, p.val < lockPlaces #S →
        |∑ j ∈ S, extra .lock (C j p) (X j ω p)| ≤ 2 ^ (10 - symbolBits #S) - 1 then 0 else 1) ≤ .ofReal 0.033 := by
    rw [hM]
    have all := union_tail P (lockPlaces #S) (fun p ω => |∑ j ∈ S, extra .lock (C j p) (X j ω p)| ≤ M) (c := 2 * c)
      fun p => by convert sum_tail h .lock (fun j => C j p) p hn h0 hl hc
    have c0 : 0 ≤ c := (exp_pos _).le.trans hc
    refine le_trans (by convert all) (ENNReal.ofReal_le_ofReal (le_trans ?_ fin))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
  have most := signers_le S
  by_cases a : #S ≤ 8
  · exact go (n := 8) (K := 512) (l := 0.43) (M := 63) (c := 23 / 10 ^ 7) a
      (by simp only [lockPlaces, lockPlaces, if_pos a]; omega) (by norm_num [symbolBits, a]) (by norm_num)
      (by norm_num) (exp_small 13 (x := 0) le_rfl (by norm_num [Round.most, drawOf]) (by norm_num)) (by norm_num)
  by_cases b : #S ≤ 32
  · exact go (n := 32) (K := 2752) (l := 0.217) (M := 127) (c := 23 / 10 ^ 7) b
      (by simp only [lockPlaces, lockPlaces, if_neg a, if_pos b]; omega) (by norm_num [symbolBits, a, b])
      (by norm_num) (by norm_num) (exp_small 13 (x := 0) le_rfl (by norm_num [Round.most, drawOf]) (by norm_num))
      (by norm_num)
  · exact go (n := 128) (K := 16384) (l := 0.109) (M := 255) (c := 1 / 10 ^ 6) most
      (by simp only [lockPlaces, lockPlaces, if_neg a, if_neg b]; omega) (by norm_num [symbolBits, a, b])
      (by norm_num) (by norm_num) (exp_small 13 (x := 0.86) (by norm_num) (by norm_num [Round.most, drawOf])
        (by norm_num)) (by norm_num)
theorem response_tail {P : PMF Ω} {S : Finset Party} {X : Party → Ω → Fin (5 * 256) → NoiseBytes} (h : Independent P S X)
    (C : Party → Fin (5 * 256) → ℤ) :
    mean P (fun ω => if ∀ i, |∑ j ∈ S, extra .flood (C j i) (X j ω i)| ≤ 2 ^ 7 - 1 then 0 else 1) ≤ .ofReal 0.0012 := by
  have all := union_tail P (5 * 256) (fun i ω => |∑ j ∈ S, extra .flood (C j i) (X j ω i)| ≤ 2 ^ 7 - 1)
    fun i => by convert flood_tail h (fun j => C j i) i
  refine le_trans (mean_mono P fun ω _ => ?_) (all.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  split_ifs with u v v
  exacts [le_rfl, zero_le, (u fun i => v i i.2).elim, le_rfl]
end Graupel.Luck.Quiet
