import Common.Tools.Challenge
import Graupel.Proof.SignCoreFlag
import Graupel.Proof.SignWitLaw
import Graupel.Proof.UpElseRowSpec
import Graupel.Proof.UpFitSum
open Common
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Graupel.Proof.Games
open Common.Negacyclic (divNat_pair modNat_pair)
open Graupel.Proof.Sign (Engine)
variable {E : Engine} {S : Setup E} {κ : Keys E} {c : Challenge} {n : ℕ}

theorem cok_trit (h : GoodChallenge c) (k) : c k = -1 ∨ c k = 0 ∨ c k = 1 := by obtain ⟨⟨o, rfl⟩, -⟩ := h; exact sampleInBall_trit o k
theorem cok_sq (h : GoodChallenge c) : ∑ k, (c k : ℝ) ^ 2 = 49 := by
  have : ∑ k, c k ^ 2 = #{k | c k ≠ 0} := by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun k _ => by rcases cok_trit h k with e | e | e <;> simp [e]
  rw [h.2.2.2.2] at this; exact_mod_cast this
theorem sum_rows {M : Type} [AddCommMonoid M] (f : Fin (n * 256) → M) : ∑ i, f i = ∑ j, ∑ k, f (finProdFinEquiv (j, k)) :=
  (finProdFinEquiv.sum_comp f).symm.trans (Fintype.sum_prod_type _)
theorem scale_sq (h : GoodChallenge c) (w : Vec n ℝ) : ∑ i, scale c w i ^ 2 ≤ 49 ^ 2 * ∑ i, w i ^ 2 := by
  have cube (k) : (c k : ℝ) * (c k : ℝ) ^ 2 = c k ∧ ((c k : ℝ) ^ 2) ^ 2 = c k ^ 2 := by
    rcases cok_trit h k with e | e | e <;> norm_num [e]
  rw [sum_rows, sum_rows, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have one (k : Fin 256) : scale c w (finProdFinEquiv (j, k)) ^ 2 ≤ 49 * ∑ e, (c (k - e) : ℝ) ^ 2 * w (finProdFinEquiv (j, e)) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun e => if e ≤ k then (c (k - e) : ℝ) else -c (k - e))
      fun e => (c (k - e) : ℝ) ^ 2 * w (finProdFinEquiv (j, e))
    simp only [mul_pow, (cube _).2, ite_pow, neg_sq, ite_self] at this
    rw [show ∑ e, (c (k - e) : ℝ) ^ 2 = 49 from ((Equiv.subLeft k).sum_comp fun e => (c e : ℝ) ^ 2).trans (cok_sq h)] at this
    refine le_of_eq_of_le (congrArg (· ^ 2) ?_) this
    simp only [scale, ringMul, divNat_pair, modNat_pair, ← mul_assoc, ite_mul, neg_mul, (cube _).1]
  refine (sum_le_sum fun k _ => one k).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  refine congrArg _ (.trans (sum_congr rfl fun e _ => ?_) (mul_sum ..).symm)
  rw [← sum_mul, show ∑ k, (c (k - e) : ℝ) ^ 2 = 49 from ((Equiv.subRight e).sum_comp fun k => (c k : ℝ) ^ 2).trans (cok_sq h)]
theorem add_sq_le {ι : Type} [Fintype ι] {a b : ι → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ i, a i ^ 2 ≤ A ^ 2)
    (hb : ∑ i, b i ^ 2 ≤ B ^ 2) : ∑ i, (a i + b i) ^ 2 ≤ (A + B) ^ 2 := by
  have := abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ a b).trans ((mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)).trans_eq (mul_pow ..).symm)) (mul_nonneg hA hB)
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith [le_abs_self (∑ i, a i * b i)]
theorem Setup.KeyRow.aims {turn row e b} (h : S.KeyRow κ turn row e b) (c) (i : Fin (5 * 256)) :
    EqModOne (S.coef (S.phase κ (S.ctZ κ.table c)) (i.castLE (by decide))) ((scale c κ.k.s.1 i : ℤ) / q +
      scale c (fun i => (round (realQ / q) - realQ / q) * κ.k.s.1 i + e i : Vec 5 ℝ) i / realQ) := by
  have Q : realQ ≠ 0 := by norm_num [realQ]
  have v : S.coef (S.phase κ (S.ctZ κ.table c)) (i.castLE (by decide)) =
      (scale c (fun i => round (realQ / q) * κ.k.s.1 i + e i) i : ℤ) := by
    rw [h.times, show S.phase κ (turn c * row.1, turn c * row.2) = turn c * S.phase κ row by simp only [Setup.phase]; ring, h.turns]
    simp only [scale, ringMul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id, ← h.phase]
    rfl
  rw [v, EqModOne, ZMod.toAddCircle_intCast, ← q6]
  congr 1
  simp only [scale, ringMul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id, Int.cast_add, sum_div,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by field_simp; ring
theorem rowMet : RowMet := by
  refine ⟨fun _ _ _ _ x => ⟨fun h => h.row, fun h => ⟨x.cert, x.const, h, x.lanes⟩⟩, fun E S κ turn row e h c hc =>
    ⟨_, ?_, h.aims c⟩, fun s m i => ?_⟩
  · have r : (√1280 : ℝ) ^ 2 = 1280 := Real.sq_sqrt (by norm_num)
    have a : ∑ i, ((round (realQ / q) - realQ / q) * κ.k.s.1 i : ℝ) ^ 2 ≤ (15 * √1280 / 2) ^ 2 := by
      refine (sum_le_card_nsmul _ _ ((1 / 2 * 15) ^ 2) fun i _ => ?_).trans (by simp [div_pow, mul_pow, r]; norm_num)
      rw [← sq_abs, abs_mul, abs_sub_comm]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (abs_sub_round _) (by exact_mod_cast h.small i) (abs_nonneg _) (by norm_num)) 2
    have b : ∑ i, (e i : ℝ) ^ 2 ≤ 42200 ^ 2 := by exact_mod_cast h.norm
    simp only [div_pow, ← sum_div]
    refine div_le_div_of_nonneg_right ((scale_sq hc _).trans ((mul_le_mul_of_nonneg_left
      (add_sq_le (by positivity) (by norm_num) a b) (by norm_num)).trans_eq (by ring))) (sq_nonneg _)
  · exact ((Sign.mem_stockKey.1 ((Sign.Wit.given_mem Sign.some_pass s).1 m).2).1 i).trans (by norm_num)
end Graupel.Proof.Up
