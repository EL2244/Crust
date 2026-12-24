import Common.LowBits.Proof.Divisor
import Common.Tools.Ring
import LowerBounds.Bytes.Spectral.Proof.KeyFree
/-! # The chance of a return for keys uniform on a box, and the rows for ML-DSA-65

The number of pairs of `ν`-tuples in `[0, 8]` with equal sums is one digit of `(1 + B + … + B^8)^(2ν)` in a large base `B`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace LowerBounds.Bytes.Spectral
open Common Classical Finset
open scoped ENNReal

theorem digit {ι : Type} [Fintype ι] (s : ι → ℕ) (t B : ℕ) (hB : Fintype.card ι < B) :
    (∑ a, B ^ s a) / B ^ t % B = #{a | s a = t} := by
  have B0 : 0 < B := by omega
  have low : ∑ a with s a < t, B ^ s a < B ^ t := by
    rcases t with _ | t
    · simp
    refine (sum_le_card_nsmul _ _ (B ^ t) fun a ha => Nat.pow_le_pow_right B0 (by have := (mem_filter.1 ha).2; omega)).trans_lt ?_
    rw [smul_eq_mul, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right ((card_le_univ _).trans_lt hB) (pow_pos B0 _)
  have split : ∑ a, B ^ s a = ∑ a with s a < t, B ^ s a + B ^ t * (#{a | s a = t} + B * ∑ a with t < s a, B ^ (s a - t - 1)) := by
    simp only [sum_filter, card_filter, mul_sum, mul_add, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy (s a) t with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp only [h, h.ne', h.not_gt, if_true, if_false, mul_zero, zero_add, ← pow_succ', ← pow_add]
      congr 1; omega
  rw [split, Nat.add_mul_div_left _ _ (pow_pos B0 _), Nat.div_eq_of_lt low, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((card_le_univ _).trans_lt hB)]

/-- The number of pairs of tuples with equal sums. -/
def pairs (ν : ℕ) : ℕ := #{x : (Fin ν → Fin 9) × (Fin ν → Fin 9) | ∑ j, (x.1 j).val = ∑ j, (x.2 j).val}
/-- The same number, as a digit in the base `2^k`. -/
def count (ν k : ℕ) : ℕ :=
  (1 + 2 ^ k * (1 + 2 ^ k * (1 + 2 ^ k * (1 + 2 ^ k * (1 + 2 ^ k * (1 + 2 ^ k * (1 + 2 ^ k * (1 + 2 ^ k)))))))) ^ (2 * ν) /
    (2 ^ k) ^ (8 * ν) % 2 ^ k

theorem pairs_eq (ν k : ℕ) (h : 9 ^ ν * 9 ^ ν < 2 ^ k) : pairs ν = count ν k := by
  have d := digit (fun x : (Fin ν → Fin 9) × (Fin ν → Fin 9) => ∑ j, (x.1 j).val + ∑ j, (8 - (x.2 j).val)) (8 * ν) (2 ^ k)
    (by simpa using h)
  have e : ∀ b : Fin ν → Fin 9, ∑ j, (8 - (b j).val) + ∑ j, (b j).val = 8 * ν := fun b => by
    rw [← sum_add_distrib, sum_congr rfl fun j _ => Nat.sub_add_cancel (Nat.le_of_lt_succ (b j).2)]; simp [mul_comm]
  have c : pairs ν = #{x : (Fin ν → Fin 9) × (Fin ν → Fin 9) | ∑ j, (x.1 j).val + ∑ j, (8 - (x.2 j).val) = 8 * ν} :=
    congrArg card (filter_congr fun x _ => by have := e x.2; omega)
  rw [c, ← d, count]
  generalize 2 ^ k = B
  simp only [pow_add, Fintype.sum_prod_type, ← prod_pow_eq_pow_sum, ← mul_sum, ← sum_mul]
  rw [← Fintype.sum_pow fun a : Fin 9 => B ^ a.val, ← Fintype.sum_pow fun a : Fin 9 => B ^ (8 - a.val), two_mul, pow_add]
  congr 4 <;> simp [Fin.sum_univ_succ] <;> ring

theorem returns_box (n ν : ℕ) :
    returns (boxInt n (-4) 8) ν = (pairs ν ^ (n * 256) : ℕ) / ((9 ^ ν * 9 ^ ν) ^ (n * 256) : ℕ) := by
  let T := Fin ν → Vec n (Fin 9)
  have d : draws (boxInt n (-4) 8) ν = (unif T).map fun a => ∑ j, fun i => -4 + ((a j i).val : ℤ) := by
    have : ∀ ν, (each ν fun _ => boxInt n (-4) 8) = (each ν fun _ => unif (Vec n (Fin 9))).map
        fun a j i => -4 + ((a j i).val : ℤ) := fun ν => by
      induction ν with
      | zero => exact ext_mean fun g => by simp only [each_zero, mean_map, mean_pure']; congr; exact Subsingleton.elim _ _
      | succ ν ih =>
        refine ext_mean fun g => ?_
        simp only [each_succ, ih, mean_map, mean_bind', mean_pure']
        rw [boxInt, mean_map']
        refine mean_congr _ fun a _ => mean_congr _ fun v _ => congrArg g (funext fun j => ?_)
        induction j using Fin.cases <;> rfl
    rw [draws, this, ← unif_pi, PMF.map_comp]; rfl
  rw [returns, ← mean_ind, d]
  simp only [mean_bind, mean_map]
  rw [← mean_unif_prod fun x : T × T => ind ((∑ j, fun i => -4 + ((x.1 j i).val : ℤ)) = ∑ j, fun i => -4 + ((x.2 j i).val : ℤ)),
    mean_unif]
  congr 1
  · simp only [ind]
    rw [pairs, ← Fintype.card_piFinset_const, @sum_boole _ _ _ _ (fun _ => propDecidable _)]
    refine congrArg Nat.cast (card_nbij' (fun (x : T × T) (i : Fin (n * 256)) => ((fun j => x.1 j i, fun j => x.2 j i) : (Fin ν → Fin 9) × (Fin ν → Fin 9)))
      (fun y => ((fun j i => (y i).1 j, fun j i => (y i).2 j) : T × T)) (fun x hx => ?_) (fun y hy => ?_) (fun _ _ => rfl) fun _ _ => rfl)
    · have := (@mem_filter _ _ (fun _ => propDecidable _) _ _).1 hx |>.2
      refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, ?_⟩)
      have := congrFun this i
      simp only [Finset.sum_apply, sum_add_distrib, add_right_inj] at this
      exact_mod_cast this
    · refine mem_coe.2 ((@mem_filter _ _ (fun _ => propDecidable _) _ _).2 ⟨mem_univ _, funext fun i => ?_⟩)
      have := (mem_filter.1 (Fintype.mem_piFinset.1 (mem_coe.1 hy) i)).2
      simp only [Finset.sum_apply, sum_add_distrib, add_right_inj]
      exact_mod_cast this
  · simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm (n * 256) ν]

theorem scale_injective {n : ℕ} {c : Fin 256 → ℤ} (hc : c ≠ 0) {u : Vec n ℤ} (h : scale c u = 0) : u = 0 := by
  funext i
  by_contra hi
  obtain ⟨j, hj⟩ := LowBits.noZeroDivisor c hc (fun e => (u (finProdFinEquiv (i.divNat, e)) : ℝ)) fun e => hi (by
    have := congrFun e i.modNat
    rw [Negacyclic.pair_div_mod, Pi.zero_apply] at this
    rw [Pi.zero_apply]; exact_mod_cast this)
  have := congrFun h (finProdFinEquiv (i.divNat, j))
  simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, Pi.zero_apply, Int.cast_id] at this
  exact hj (by unfold LowBits.times; beta_reduce; exact_mod_cast this)

theorem row {V : Type} (X : Attempt V (Vec 5 ℤ) (Vec 5 ℤ)) (sim : V → Vec 5 ℤ → ℝ≥0∞) (Ω : ℕ) {ϱ : ℝ≥0∞} (hX : Stock ϱ X)
    (hΩ : ∀ v, #(X.outs v) ≤ Ω) (he : 100 * X.error sim ≤ X.rate) (j r ν k b : ℕ) (hj : 100 * ϱ = j) (hr : 0 < r)
    (hν : 1 ≤ ν) (hp : 1 / r ≤ X.rate) (hk : 9 ^ ν * 9 ^ ν < 2 ^ k)
    (num : 2 ^ b * (count ν k ^ (5 * 256) * (10000 ^ (2 * ν) * r ^ ν)) ≤ (j * 99) ^ (2 * ν) * (9 ^ ν * 9 ^ ν) ^ (5 * 256))
    (pos : 0 < count ν k) : 2 ^ b ≤ Ω := by
  have p1 : X.rate ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le_one X)
  have p0 : X.rate ≠ 0 := fun e => by rw [e] at hp; simp at hp
  have h := keyFree V _ _ X (boxInt 5 (-4) 8) sim ϱ (X.error sim) Ω ν
    (fun v => (injective_iff_map_eq_zero _).2 fun u e => by
      obtain ⟨-, c, hc, h⟩ := hX v; exact scale_injective hc ((h u).symm.trans e))
    (fun v => (hX v).1) hΩ le_rfl (le_trans (le_mul_of_one_le_left' (by norm_num)) he) hν
  rw [returns_box, pairs_eq ν k hk] at h
  have a : 99 * X.rate ≤ 100 * (X.rate - X.error sim) := by
    rw [ENNReal.mul_sub fun _ _ => by simp]
    refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top p1 he) ((add_le_add_right he _).trans_eq ?_)
    rw [← add_one_mul]; norm_num
  have a' : j * (99 * X.rate) ≤ 10000 * (ϱ * (X.rate - X.error sim)) :=
    (mul_le_mul_right a _).trans_eq (by rw [← hj]; ring)
  have b1 : 1 ≤ r * X.rate := by
    rwa [ENNReal.div_le_iff (by simpa using hr.ne') (by simp), mul_comm] at hp
  have D0 : (((9 ^ ν * 9 ^ ν) ^ (5 * 256) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have cp : 0 < count ν k ^ (5 * 256) * (10000 ^ (2 * ν) * r ^ ν) := by positivity
  refine Nat.le_of_mul_le_mul_right (num.trans ?_) cp
  generalize (9 ^ ν * 9 ^ ν) ^ (5 * 256) = D at *
  generalize count ν k ^ (5 * 256) = c at *
  refine (Nat.cast_le (α := ℝ≥0∞)).1 ((ENNReal.mul_le_mul_iff_right (pow_ne_zero ν p0) (ENNReal.pow_ne_top p1)).1 ?_)
  push_cast
  calc _ = 1 ^ ν * X.rate ^ ν * (j * 99) ^ (2 * ν) * D := by ring
    _ ≤ (r * X.rate) ^ ν * X.rate ^ ν * (j * 99) ^ (2 * ν) * D := by gcongr
    _ = r ^ ν * (j * (99 * X.rate)) ^ (2 * ν) * D := by ring
    _ ≤ r ^ ν * (10000 * (ϱ * (X.rate - X.error sim))) ^ (2 * ν) * D := by gcongr
    _ ≤ r ^ ν * (10000 ^ (2 * ν) * (Ω * (c / D) * X.rate ^ ν)) * D := by rw [mul_pow 10000]; gcongr
    _ = X.rate ^ ν * (Ω * (c / D * D * (10000 ^ (2 * ν) * r ^ ν))) := by ring
    _ = _ := by rw [ENNReal.div_mul_cancel D0 (by simp)]

theorem mldsa65 : Mldsa65 := fun V X sim Ω hΩ he =>
  ⟨fun hX => ⟨fun hp => row X sim Ω hX hΩ he 100 5 396 2520 8680 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hp) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  fun hp => row X sim Ω hX hΩ he 100 6 357 2270 8582 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hp) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  fun hp => row X sim Ω hX hΩ he 100 (2 ^ 10) 92 590 7342 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hp) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
  fun hX hp => row X sim Ω hX hΩ he 99 6 357 2270 8570
    (by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hp) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end LowerBounds.Bytes.Spectral
