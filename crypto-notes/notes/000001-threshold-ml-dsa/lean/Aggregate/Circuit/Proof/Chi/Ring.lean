import Mathlib

open Finset Polynomial

set_option linter.unusedSectionVars false

namespace Aggregate.Circuit.RingSwitch

variable {E : Type*} [Field E] [CharP E 2]

theorem frob_add (a b : E) (i : ℕ) : (a + b) ^ 2 ^ i = a ^ 2 ^ i + b ^ 2 ^ i :=
  add_pow_char_pow a b 2 i

theorem frob_sum {ι : Type*} (s : Finset ι) (f : ι → E) (i : ℕ) :
    (∑ j ∈ s, f j) ^ 2 ^ i = ∑ j ∈ s, f j ^ 2 ^ i :=
  sum_pow_char_pow 2 i s f

theorem frob_injective (i : ℕ) : Function.Injective (fun a : E => a ^ 2 ^ i) :=
  (iterateFrobenius E 2 i).injective

section Moore
variable [Algebra (ZMod 2) E]

theorem frob_algebraMap (c : ZMod 2) (i : ℕ) :
    (algebraMap (ZMod 2) E c) ^ 2 ^ i = algebraMap (ZMod 2) E c := by
  rw [← map_pow, ZMod.pow_card_pow]

def moore {n : ℕ} (β : Fin n → E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i s => β s ^ 2 ^ (i : ℕ)

theorem moore_det_ne_zero {n : ℕ} (β : Fin n → E) (hβ : LinearIndependent (ZMod 2) β) :
    (moore β).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hrow : ∀ s, ∑ i, v i * β s ^ 2 ^ (i : ℕ) = 0 := by
    intro s
    have := congrFun hvM s
    simpa [Matrix.vecMul, dotProduct, moore] using this
  set L : E[X] := ∑ i : Fin n, monomial (2 ^ (i : ℕ)) (v i) with hL
  have hcoeff : ∀ i : Fin n, L.coeff (2 ^ (i : ℕ)) = v i := by
    intro i
    rw [hL, finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [coeff_monomial, if_neg]
      intro h
      exact hji (Fin.ext (Nat.pow_right_injective (le_refl 2) h))
    · simp
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (_root_.funext fun i => Fin.elim0 i) hv
    · exact h
  have hdeg : L.natDegree < 2 ^ n := by
    have : L.natDegree ≤ 2 ^ (n - 1) := by
      rw [hL]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
      exact Nat.pow_le_pow_right (by norm_num) (by have := i.2; omega)
    exact this.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  let f : (Fin n → ZMod 2) → E := fun c => ∑ s, c s • β s
  have hf : Function.Injective f := by
    intro a b hab
    have h := Fintype.linearIndependent_iff.1 hβ (a - b) (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hab)
    exact _root_.funext fun s => sub_eq_zero.1 (h s)
  have hev : ∀ c, L.eval (f c) = 0 := by
    intro c
    have h1 : ∀ i : Fin n, (f c) ^ 2 ^ (i : ℕ)
        = ∑ s, algebraMap (ZMod 2) E (c s) * β s ^ 2 ^ (i : ℕ) := by
      intro i
      simp only [f, frob_sum, Algebra.smul_def, mul_pow, frob_algebraMap]
    rw [hL, eval_finsetSum]
    simp only [eval_monomial, h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have : ∑ i, v i * (algebraMap (ZMod 2) E (c s) * β s ^ 2 ^ (i : ℕ))
        = algebraMap (ZMod 2) E (c s) * ∑ i, v i * β s ^ 2 ^ (i : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrow, mul_zero]
  have hL0 : L = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero L hf hev (by simpa using hdeg)
  exact hv (_root_.funext fun i => by rw [← hcoeff i, hL0]; simp)

theorem exists_twisted_sum_ne_zero {n : ℕ} (β : Fin n → E) (hβ : LinearIndependent (ZMod 2) β)
    (D : Fin n → E) (hD : D ≠ 0) : ∃ i : Fin n, ∑ s, β s * D s ^ 2 ^ (i : ℕ) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hmul : (moore β).mulVec (fun s => D s ^ 2 ^ (n - 1)) = 0 := by
    funext j
    have hj := j.2
    have h := hall ⟨n - 1 - j, by omega⟩
    have h2 := congrArg (fun a : E => a ^ 2 ^ (j : ℕ)) h
    simp only [frob_sum, mul_pow, ← pow_mul, ← pow_add] at h2
    rw [show n - 1 - j + j = n - 1 by omega, zero_pow (by positivity)] at h2
    simpa [Matrix.mulVec, dotProduct, moore] using h2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero (moore_det_ne_zero β hβ) hmul
  exact hD (_root_.funext fun s => by
    have := congrFun h0 s
    exact pow_eq_zero_iff (by positivity) |>.1 this)

end Moore

theorem card_pairs_le [Fintype E] [DecidableEq E] (B n : ℕ) (hn : n ≤ 2 * B) (y : Fin n → E)
    (i0 : Fin n) (hy : y i0 ≠ 0) :
    #{c : E × E | ∑ i : Fin n,
        c.1 ^ (2 ^ min (i : ℕ) B - 1) * (c.2 ^ 2 ^ B) ^ (2 ^ ((i : ℕ) - B) - 1) * y i = 0}
      ≤ (2 ^ B + 2 ^ (B - 1) - 2) * Fintype.card E := by
  classical
  let ex : Fin n → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 (2 ^ min (i : ℕ) B - 1) + Finsupp.single 1 (2 ^ ((i : ℕ) - B) - 1)
  have hpow : ∀ a b : ℕ, 2 ^ a - 1 = 2 ^ b - 1 → a = b := by
    intro a b h
    have ha : 0 < 2 ^ a := by positivity
    have hb : 0 < 2 ^ b := by positivity
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ a = 2 ^ b by omega)
  have hex : Function.Injective ex := by
    intro i j hij
    have h0 := DFunLike.congr_fun hij 0
    have h1 := DFunLike.congr_fun hij 1
    simp only [ex, Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, zero_add] at h0 h1
    have h0 := hpow _ _ h0
    have h1 := hpow _ _ h1
    apply Fin.ext
    omega
  set P : MvPolynomial (Fin 2) E := ∑ i, MvPolynomial.monomial (ex i) (y i) with hP
  have hP0 : P ≠ 0 := by
    intro h
    have : P.coeff (ex i0) = y i0 := by
      rw [hP, MvPolynomial.coeff_sum, Finset.sum_eq_single i0]
      · simp
      · intro j _ hj
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hj (hex h))]
      · simp
    rw [h] at this
    exact hy (by simpa using this.symm)
  have hdeg : P.totalDegree ≤ 2 ^ B + 2 ^ (B - 1) - 2 := by
    rw [hP]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hi := i.2
    have ha : 2 ^ min (i : ℕ) B ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
    have hb : 2 ^ ((i : ℕ) - B) ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ha0 : 0 < 2 ^ min (i : ℕ) B := by positivity
    have hb0 : 0 < 2 ^ ((i : ℕ) - B) := by positivity
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [ex, Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, zero_add, id]
    omega
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hP0 (univ : Finset E)
  have hcardpos : (0 : ℚ≥0) < #(univ : Finset E) := by
    exact_mod_cast Finset.card_pos.2 Finset.univ_nonempty
  rw [div_le_div_iff₀ (by positivity) hcardpos, pow_two, ← mul_assoc,
    mul_le_mul_iff_left₀ hcardpos] at hSZ
  have hSZ' : #{f ∈ Fintype.piFinset fun _ : Fin 2 => (univ : Finset E) | MvPolynomial.eval f P = 0}
      ≤ P.totalDegree * Fintype.card E := by
    exact_mod_cast hSZ
  refine le_trans ?_ (hSZ'.trans (Nat.mul_le_mul_right _ hdeg))
  refine Finset.card_le_card_of_injOn (fun c => ![c.1, c.2 ^ 2 ^ B]) (fun c hc => ?_) ?_
  · have hc := (Finset.mem_filter.1 hc).2
    simp only [Finset.coe_filter, Fintype.piFinset_univ, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hP, map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [ex, Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro a _ b _ hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact Prod.ext h0 (frob_injective B h1)

end Aggregate.Circuit.RingSwitch
