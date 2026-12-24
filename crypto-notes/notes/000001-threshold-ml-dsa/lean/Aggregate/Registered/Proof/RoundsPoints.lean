import Aggregate.Flat.Proof.Digest.Field
import Aggregate.Inner.Proof.Verifier.Reg
import Aggregate.Registered.Statement.Rounds
open Compressed

/-! # The points of the list's tree, and the chance that all queries miss -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Polynomial Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.OpFrame Aggregate.Flat

theorem position_lt (w : ℕ) : position w < 8192 * 1023 := by unfold position; omega

theorem pointQ_inj : Set.InjOn pointQ (Set.Iio (8192 * 1023)) := fun x hx y hy h => by
  have o : orderOf (10 : ZMod 8380417) = 8380416 := gen_order 0
  have b₁ : turned (x % 8192) < 8192 := brv13_lt _
  have b₂ : turned (y % 8192) < 8192 := brv13_lt _
  have hx : x < 8192 * 1023 := hx
  have hy : y < 8192 * 1023 := hy
  have e := pow_injOn_Iio_orderOf (by rw [o, Set.mem_Iio]; omega) (by rw [o, Set.mem_Iio]; omega) h
  have := brv13_inj (y := x % 8192) (y' := y % 8192) (by omega) (by omega) (show turned _ = turned _ by omega)
  omega

theorem pointP_inj : Set.InjOn pointP (Set.Iio (8192 * 1023)) := fun x hx y hy h => by
  have o : orderOf (3 : ZMod p) = 2199021936640 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
      (by show (3 : ZMod 2199021936641) ^ 2199021936640 = 1; reduce_mod_char) fun r hr hd => ?_
    have h : r ∣ 2 ^ 13 * 5 * 53687059 := by norm_num at hd ⊢; exact hd
    have h' : r = 2 ∨ r = 5 ∨ r = 53687059 := by
      rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
        · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h))
      · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h))
    show (3 : ZMod 2199021936641) ^ _ ≠ 1
    rcases h' with rfl | rfl | rfl <;> reduce_mod_char <;> decide
  have b₁ : turned (x % 8192) < 8192 := brv13_lt _
  have b₂ : turned (y % 8192) < 8192 := brv13_lt _
  have hx : x < 8192 * 1023 := hx
  have hy : y < 8192 * 1023 := hy
  have c : (p - 1) / 8192 = 268435295 := by norm_num
  rw [pointP, pointP, c] at h
  have e := pow_injOn_Iio_orderOf (by rw [o, Set.mem_Iio]; omega) (by rw [o, Set.mem_Iio]; omega) h
  have := brv13_inj (y := x % 8192) (y' := y % 8192) (by omega) (by omega) (show turned _ = turned _ by omega)
  omega

theorem one_position (x : ℕ) : chance {w : Word | position w = x} ≤ ((2 ^ 51 / 1023 + 1 : ℕ) : ℚ) / 2 ^ 64 := by
  have h : {w : Word | position w = x}.ncard ≤ 2 ^ 51 / 1023 + 1 := by
    refine (Set.ncard_le_ncard_of_injOn (fun w : Word => w.val / 8192 / 1023) (t := ↑(range (2 ^ 51 / 1023 + 1)))
      (fun w _ => ?_) (fun w hw w' hw' e => Fin.ext ?_) (finite_toSet _)).trans (by rw [Set.ncard_coe_finset, card_range])
    · simp only [coe_range, Set.mem_Iio]
      have := w.2
      omega
    · have h : position w = position w' := (show position w = x from hw).trans (show position w' = x from hw').symm
      unfold position at h
      beta_reduce at e
      omega
  rw [chance_eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

/-- Two tables that differ take one value at all queried points with a small chance. -/
theorem all_miss {R : Type} [Field R] {pt : ℕ → R} (hp : Set.InjOn pt (Set.Iio (8192 * 1023))) (n t : ℕ) (δ : ℕ → R)
    (h : ∃ z < 2 ^ (n + 6), δ z ≠ 0) :
    chance {w : Fin t → Word | ∀ i, ∑ z ∈ range (2 ^ (n + 6)), δ z * pt (position (w i)) ^ z = 0} ≤ miss n ^ t := by
  obtain ⟨z₀, hz, h0⟩ := h
  let Φ : R[X] := ∑ z ∈ range (2 ^ (n + 6)), monomial z (δ z)
  have ne : Φ ≠ 0 := fun e => h0 (by simpa [Φ, finsetSum_coeff, coeff_monomial, hz] using congrArg (coeff · z₀) e)
  have deg : Φ.natDegree ≤ 2 ^ (n + 6) - 1 := natDegree_sum_le_of_forall_le _ _ fun v hv =>
    (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (mem_range.1 hv))
  let S := (range (8192 * 1023)).filter fun x => Φ.eval (pt x) = 0
  have card : #S ≤ 2 ^ (n + 6) - 1 := (card_le_card_of_injOn pt (t := Φ.roots.toFinset)
    (fun x hx => by simpa [ne] using (mem_filter.1 hx).2) fun x hx y hy =>
      hp (mem_range.1 (mem_filter.1 hx).1) (mem_range.1 (mem_filter.1 hy).1)).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' Φ).trans deg))
  have one : chance {w : Word | ∑ z ∈ range (2 ^ (n + 6)), δ z * pt (position w) ^ z = 0} ≤ miss n := by
    refine (chance_le_card_mul S (fun x => {w : Word | position w = x}) (fun w hw =>
      ⟨_, mem_filter.2 ⟨mem_range.2 (position_lt w), ?_⟩, rfl⟩) fun x _ => one_position x).trans ?_
    · simpa [Φ, eval_finsetSum, eval_monomial] using hw
    · rw [miss, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((2 ^ (n + 6) - 1 : ℕ) : ℚ) = 2 ^ (n + 6) - 1 := by rw [Nat.cast_sub Nat.one_le_two_pow]; simp
      rw [← this]; exact_mod_cast card
  refine (chance_pi fun _ : Fin t => {w : Word | ∑ z ∈ range (2 ^ (n + 6)), δ z * pt (position w) ^ z = 0}).trans_le ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (chance_nonneg _) one t

/-- A sum of powers with a nonzero coefficient vanishes at few draws. -/
theorem powers_miss {R Ω : Type} [Field R] [Fintype Ω] {d : Ω → R} {ε : ℚ} (hd : ∀ v, chance {ω | d ω = v} ≤ ε) {t : ℕ}
    (a b : R) (e : Fin t → R) (h : a ≠ 0 ∨ b ≠ 0 ∨ ∃ i, e i ≠ 0) :
    chance {ω | a + ∑ i, d ω ^ (i.val + 1) * e i + d ω ^ (t + 1) * b = 0} ≤ (t + 1) * ε := by
  let Φ : R[X] := C a + ∑ i : Fin t, monomial (i.val + 1) (e i) + monomial (t + 1) b
  have ne : Φ ≠ 0 := fun z => by
    rcases h with h | h | ⟨i, h⟩
    · exact h (by simpa [Φ, finsetSum_coeff, coeff_monomial] using congrArg (coeff · 0) z)
    · refine h ?_
      have := congrArg (coeff · (t + 1)) z
      simp only [Φ, coeff_add, coeff_C_succ, finsetSum_coeff, coeff_monomial, if_true, coeff_zero, zero_add] at this
      rwa [sum_eq_zero fun i _ => if_neg (by have := i.2; omega), zero_add] at this
    · refine h ?_
      have := congrArg (coeff · (i.val + 1)) z
      simp only [Φ, coeff_add, coeff_C_succ, finsetSum_coeff, coeff_monomial, coeff_zero, zero_add] at this
      rwa [if_neg (by have := i.2; omega), add_zero, sum_eq_single i (fun j _ ne => if_neg fun e => ne (Fin.ext (by omega)))
        (by simp), if_pos rfl] at this
  have deg : Φ.natDegree ≤ t + 1 := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by simp)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by have := i.2; omega)))
    (natDegree_monomial_le _)
  refine le_trans (chance_mono fun ω hω => ?_) ((chance_roots_mass d hd Φ ne).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast deg) ((chance_nonneg _).trans (hd 0))))
  simpa [Φ, eval_finsetSum, eval_monomial, mul_comm] using hω

theorem miss_nonneg (n : ℕ) : 0 ≤ miss n :=
  div_nonneg (mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (by positivity)) (by positivity)

/-- The claim after the queries is false, but for a small chance, whatever fold `f` the second table holds. -/
theorem gap_chance {R Ω : Type} [Field R] [Fintype Ω] [Nonempty Ω] {d : Ω → R} {ε : ℚ} (hd : ∀ v, chance {ω | d ω = v} ≤ ε)
    {pt : ℕ → R} (hp : Set.InjOn pt (Set.Iio (8192 * 1023))) (n t : ℕ) (f f' wt : ℕ → R) (a b : R)
    (h : a ≠ ∑ z ∈ range (2 ^ (n + 6)), wt z * f' z ∨ b ≠ 0) :
    chance {q : (Fin t → Word) × Ω | (a - ∑ z ∈ range (2 ^ (n + 6)), wt z * f z) + ∑ i, d q.2 ^ (i.val + 1) *
      (∑ z ∈ range (2 ^ (n + 6)), (f' z - f z) * pt (position (q.1 i)) ^ z) + d q.2 ^ (t + 1) * b = 0} ≤
      miss n ^ t + (t + 1) * ε := by
  have e0 : 0 ≤ (t + 1) * ε := mul_nonneg (by positivity) ((chance_nonneg _).trans (hd 0))
  by_cases hf : ∃ z < 2 ^ (n + 6), f' z - f z ≠ 0
  · refine le_trans (chance_mono fun q hq => ?_) (chance_fst_or_snd_le _ (fun w : Fin t → Word => {ω | (a - ∑ z ∈ range (2 ^ (n + 6)), wt z * f z) + ∑ i,
      d ω ^ (i.val + 1) * (∑ z ∈ range (2 ^ (n + 6)), (f' z - f z) * pt (position (w i)) ^ z) + d ω ^ (t + 1) * b = 0})
      (all_miss hp n t _ hf) e0 fun w hw => powers_miss hd _ _ _ (.inr (.inr (not_forall.1 hw))))
    exact .inr hq
  · have m0 : 0 ≤ miss n ^ t := pow_nonneg (miss_nonneg n) t
    refine (chance_snd_le (fun w : Fin t → Word => {ω | (a - ∑ z ∈ range (2 ^ (n + 6)), wt z * f z) + ∑ i, d ω ^ (i.val + 1) *
      (∑ z ∈ range (2 ^ (n + 6)), (f' z - f z) * pt (position (w i)) ^ z) + d ω ^ (t + 1) * b = 0}) e0 fun w =>
      powers_miss hd _ _ _ (h.imp (fun ha e => ha ?_) .inl)).trans (le_add_of_nonneg_left m0)
    rw [sub_eq_zero.1 e]
    exact sum_congr rfl fun z hz => by rw [sub_eq_zero.1 (not_not.1 fun ne => hf ⟨z, mem_range.1 hz, ne⟩)]

end Aggregate.Registered
