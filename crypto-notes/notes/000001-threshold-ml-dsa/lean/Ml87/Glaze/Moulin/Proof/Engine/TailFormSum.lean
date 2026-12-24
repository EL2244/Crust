import Ml87.Glaze.Moulin.Proof.Engine.TailQuad
-- A copy of `Moulin.Proof.Engine.TailFormSum`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Real
open scoped ENNReal
open Common (gauss)
open Common.Subgaussian (pi)
variable {N e : ℕ} {h : ℕ → ℤ} {A : Type} [Fintype A] {R : A → A → Prop}

structure Wave (N : ℕ) (h : ℕ → ℤ) : Prop where
  flip : ∀ m, h (m + N) = -h m
  one : ∀ i < N, |h i| ≤ 1
  sum : ∑ i : Fin N, |h i| ≤ 32

theorem Wave.turn (w : Wave N h) (m : ℕ) : ∀ k, h (m + N * k) = (-1) ^ k * h m
  | 0 => by simp
  | k + 1 => by rw [mul_add, mul_one, ← add_assoc, w.flip, w.turn m k]; ring
theorem Wave.abs_mod (w : Wave N h) (m : ℕ) : |h m| = |h (m % N)| := by
  conv_lhs => rw [← Nat.mod_add_div m N, w.turn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
theorem Wave.abs_le (w : Wave N h) (hN : 0 < N) (m : ℕ) : |h m| ≤ 1 := by
  rw [w.abs_mod]; exact w.one _ (Nat.mod_lt _ hN)
theorem Wave.sum_step (w : Wave N h) (he : Nat.Coprime N e) (c : ℕ) : ∑ j : Fin N, |(h (c + j * e) : ℝ)| ≤ 32 := by
  let σ : Fin N → Fin N := fun j => ⟨(c + j * e) % N, Nat.mod_lt _ j.pos⟩
  have hσ : Function.Injective σ := fun j j' hj => by
    have h1 : c + j * e ≡ c + j' * e [MOD N] := congrArg Fin.val hj
    have h2 := Nat.ModEq.cancel_right_of_coprime he (Nat.ModEq.add_left_cancel' c h1)
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 j.2 j'.2)
  have h3 : ∑ j : Fin N, |h (c + j * e)| = ∑ i : Fin N, |h i| :=
    Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 hσ) _ _ fun j => w.abs_mod _
  have h4 := w.sum
  rw [← h3] at h4
  exact_mod_cast h4
theorem Wave.trace {n k : ℕ} (w : Wave N h) (hN : N = n + n) (hk : n * (1 + e) = N * (2 * k + 1)) :
    ∑ i : Fin N, h (i + i * e) = 0 := by
  rw [← sum_range fun i => h (i + i * e), hN, sum_range_add, ← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  have : n + i + (n + i) * e = i + i * e + N * (2 * k + 1) := by rw [← hk]; ring
  rw [this, w.turn, pow_succ, pow_mul]; simp

theorem sum_ite_le {p : A → Prop} (hp : ∀ b b', p b → p b' → b = b') {f : A → ℝ} {L : ℝ} (hf : ∀ b, f b ≤ L) :
    ∑ b, (if p b then f b else 0) ≤ if ∃ b, p b then L else 0 := by
  split_ifs with hb
  · obtain ⟨b, hb⟩ := hb
    rw [sum_eq_single b (fun b' _ hn => if_neg fun h' => hn (hp _ _ h' hb)) (by simp), if_pos hb]
    exact hf b
  · exact (sum_eq_zero fun b _ => if_neg fun h' => hb ⟨b, h'⟩).le

def blocks (R : A → A → Prop) (N e : ℕ) (h : ℕ → ℤ) (p q : A × Fin N) : ℝ := if R p.1 q.1 then h (p.2 + q.2 * e) else 0

theorem blocks_row (w : Wave N h) (he : Nat.Coprime N e) (hr : ∀ a b b', R a b → R a b' → b = b') (p : A × Fin N) :
    ∑ q, |blocks R N e h p q| ≤ if ∃ b, R p.1 b then 32 else 0 := by
  refine le_trans (le_of_eq ?_) (sum_ite_le (hr p.1) fun _ => w.sum_step he p.2)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  unfold blocks; split_ifs <;> simp
theorem blocks_col (w : Wave N h) (hc : ∀ b a a', R a b → R a' b → a = a') (q : A × Fin N) :
    ∑ p, |blocks R N e h p q| ≤ 32 := by
  have h1 := sum_ite_le (hc q.1) fun _ => w.sum_step (Nat.coprime_one_right N) (q.2 * e)
  refine le_trans (le_of_eq ?_) (h1.trans (by split_ifs <;> norm_num))
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  unfold blocks; split_ifs <;> simp [add_comm]
theorem blocks_frob (w : Wave N h) (he : Nat.Coprime N e) (hr : ∀ a b b', R a b → R a b' → b = b')
    (h2 : #{a | ∃ b, R a b} ≤ 2) : ∑ p, ∑ q, blocks R N e h p q ^ 2 ≤ 64 * N := by
  have h1 : ∀ p q, blocks R N e h p q ^ 2 ≤ |blocks R N e h p q| := fun p q => by
    have : |blocks R N e h p q| ≤ 1 := by
      unfold blocks; split_ifs
      · exact_mod_cast w.abs_le p.2.pos _
      · simp
    rw [← sq_abs]; nlinarith [abs_nonneg (blocks R N e h p q)]
  refine (sum_le_sum fun p _ => (sum_le_sum fun q _ => h1 p q).trans (blocks_row w he hr p)).trans ?_
  rw [Fintype.sum_prod_type_right]
  refine (sum_le_card_nsmul _ _ 64 fun j _ => ?_).trans (by simp [mul_comm])
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have : (#{a | ∃ b, R a b} : ℝ) ≤ 2 := by exact_mod_cast h2
  exact (mul_le_mul_of_nonneg_right (by convert this) (by norm_num)).trans (by norm_num : (2 : ℝ) * 32 ≤ 64)
theorem blocks_trace (ht : ∀ a, R a a → ∑ i : Fin N, h (i + i * e) = 0) : ∑ p, blocks R N e h p p = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : R a a
  · simp only [blocks, ha, if_true]; exact_mod_cast ht a ha
  · simp [blocks, ha]
theorem blocks_form (x : A × Fin N → ℤ) : ∑ p, ∑ q, blocks R N e h p q * x p * x q =
    ((∑ a, ∑ b, if R a b then ∑ i : Fin N, ∑ j : Fin N, x (a, i) * x (b, j) * h (i + j * e) else 0 : ℤ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun b _ => ?_)
  unfold blocks; split_ifs
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · simp

theorem factor_le {n : ℕ} (hn : n ≤ 2 ^ 20) : (1 + Gauss.delta 2) ^ n ≤ 2 := by
  have d0 := Gauss.delta_nonneg 2
  have d1 : Gauss.delta 2 ≤ 1 / 2 ^ 21 := Gauss.delta_two_le.trans <| by
    calc (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ 2 ^ (-(21 : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [rpow_neg (by norm_num), one_div]; norm_num
  have hn' : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  calc _ ≤ exp (Gauss.delta 2) ^ n := by gcongr; linarith [add_one_le_exp (Gauss.delta 2)]
    _ = exp (n * Gauss.delta 2) := (exp_nat_mul _ _).symm
    _ ≤ exp (log 2) := exp_le_exp.2 (by nlinarith [log_two_gt_d9, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    _ = 2 := exp_log (by norm_num)

theorem blocks_tail (w : Wave N h) (hN : N ≤ 16384) (hA : Fintype.card A ≤ 8) (he : Nat.Coprime N e)
    (hr : ∀ a b b', R a b → R a b' → b = b') (hc : ∀ b a a', R a b → R a' b → a = a') (h2 : #{a | ∃ b, R a b} ≤ 2)
    (ht : ∀ a, R a a → ∑ i : Fin N, h (i + i * e) = 0) :
    mean (Subgaussian.pi fun _ : A × Fin N => gauss 4.2 0) (fun x =>
      if |∑ a, ∑ b, if R a b then ∑ i : Fin N, ∑ j : Fin N, x (a, i) * x (b, j) * h (i + j * e) else 0| ≤ 17 * 2 ^ 15
      then 0 else 1) ≤ .ofReal (1 / 2 ^ 158) := by
  have hN' : (N : ℝ) ≤ 16384 := by exact_mod_cast hN
  have q := quad_tail (blocks R N e h) (s := 4.2) (L := 32) (F := 2 ^ 20) (l := 1 / 2800) (17 * 2 ^ 15) (by norm_num)
    (by norm_num) (fun p => (blocks_row w he hr p).trans (by split_ifs <;> norm_num)) (blocks_col w hc)
    ((blocks_frob w he hr h2).trans (by linarith)) (blocks_trace ht) (by norm_num)
  refine le_trans (le_of_eq ?_) (q.trans (ENNReal.ofReal_le_ofReal ?_))
  · congr 1; funext x
    rw [blocks_form]
    congr 1
    exact propext ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  · have f := factor_le (n := Fintype.card (A × Fin N)) (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith)
    have g : exp (-(1 / 2800 * (17 * 2 ^ 15)) + (1 / 2800) ^ 2 * 4.2 ^ 4 * 2 ^ 20 / (1 - 2 * (1 / 2800) * 4.2 ^ 2 * 32)) ≤
        1 / 2 ^ 160 := by
      have e2 : exp (-((160 : ℕ) * log 2)) = 1 / 2 ^ 160 := by rw [exp_neg, exp_nat_mul, exp_log (by norm_num), one_div]
      rw [← e2]
      exact exp_le_exp.2 (by have := log_two_lt_d9; norm_num at this ⊢; linarith)
    calc _ ≤ 2 * 2 * (1 / 2 ^ 160 : ℝ) := by gcongr
      _ = _ := by norm_num
theorem pairs_tail (w : Wave N h) (hN : N ≤ 16384) (he : Nat.Coprime N e) (S : Finset (Fin 4 × Fin 4))
    (hr : ∀ a b b', (a, b) ∈ S → (a, b') ∈ S → b = b') (hc : ∀ b a a', (a, b) ∈ S → (a', b) ∈ S → a = a') (h2 : #S ≤ 2)
    (ht : ∀ a, (a, a) ∈ S → ∑ i : Fin N, h (i + i * e) = 0) (f : (Fin 4 × Fin N → ℤ) → ℤ)
    (hf : ∀ x, f x = ∑ p ∈ S, ∑ i : Fin N, ∑ j : Fin N, x (p.1, i) * x (p.2, j) * h (i + j * e)) :
    mean (Subgaussian.pi fun _ : Fin 4 × Fin N => gauss 4.2 0) (fun x => if |f x| ≤ 17 * 2 ^ 15 then 0 else 1) ≤
      .ofReal (1 / 2 ^ 158) := by
  have t := blocks_tail (R := fun a b => (a, b) ∈ S) w hN ((Fintype.card_fin 4).le.trans (by norm_num)) he hr hc
    ((card_le_card (t := S.image Prod.fst) fun a ha => by
      obtain ⟨b, hb⟩ : ∃ b, (a, b) ∈ S := by simpa using ha
      exact mem_image.2 ⟨_, hb, rfl⟩).trans (card_image_le.trans h2)) ht
  refine le_trans (le_of_eq ?_) t
  congr 1; funext x
  rw [hf, ← Fintype.sum_prod_type']
  congr 3
  simp only [Prod.mk.eta, sum_ite_mem, univ_inter]
end Moulin.Engine.Tail
