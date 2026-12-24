import LowerBounds.Generic.Proof.Assemble
/-! # Proof that the scheme signs: any `T` answers decode -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped BigOperators

theorem prod_dist (i k : ℕ) :
    ∏ j ∈ (range (i + k + 1)).erase i, ((i : ℤ) - j) = (-1) ^ k * (i.factorial * k.factorial : ℕ) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, range_add_one, erase_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.factorial_zero, mul_one]
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun j hj => by rw [Nat.cast_sub (mem_range.1 hj).le]
  | succ k ih =>
    rw [show i + (k + 1) + 1 = (i + k + 1) + 1 by ring, range_add_one, erase_insert_of_ne (by omega),
      prod_insert (by simp), ih]
    push_cast [Nat.factorial_succ]; ring

theorem coeff_at_zero {N P : ℕ} [Fact P.Prime] (hN : N < P) (A : Finset (Fin N)) (i : Fin N) :
    ∃ z : ℤ, |z| ≤ (2 * N : ℤ) ^ N ∧
      ((N.factorial : ℕ) : ZMod P) * lagZ (A.image (ptZ N P)) (ptZ N P i) 0 = (z : ZMod P) := by
  obtain ⟨x, hx⟩ : ∃ x, x = i.val + 1 := ⟨_, rfl⟩
  have hxN : x ≤ N := hx ▸ i.isLt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hxN
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (A.erase i).image fun j => j.val + 1 := ⟨_, rfl⟩
  have hsub : S ⊆ (range (x + k + 1)).erase x := by
    intro s hs
    rw [hS] at hs
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
    have := j.isLt
    have hne : j ≠ i := (mem_erase.1 hj).1
    exact mem_erase.2 ⟨fun h => hne (Fin.ext (by omega)), mem_range.2 (by omega)⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (range (x + k + 1)).erase x \ S := ⟨_, rfl⟩
  have hsplit : (∏ j ∈ R, ((x : ℤ) - j)) * ∏ j ∈ S, ((x : ℤ) - j) = (-1) ^ k * (x.factorial * k.factorial : ℕ) := by
    rw [hR, prod_sdiff hsub, prod_dist]
  refine ⟨(-1) ^ k * (N.choose x : ℕ) * (∏ j ∈ R, ((x : ℤ) - j)) * ∏ j ∈ S, (-(j : ℤ)), ?_, ?_⟩
  · have hcard : R.card + S.card = N := by
      rw [hR, card_sdiff_add_card_eq_card hsub, card_erase_of_mem (mem_range.2 (by omega)), card_range]; omega
    have h1 : |∏ j ∈ R, ((x : ℤ) - j)| ≤ (N : ℤ) ^ R.card := by
      rw [abs_prod, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
      rw [hR] at hj
      have := mem_range.1 (mem_erase.1 (mem_sdiff.1 hj).1).2
      rw [abs_le]; constructor <;> omega
    have h2 : |∏ j ∈ S, (-(j : ℤ))| ≤ (N : ℤ) ^ S.card := by
      rw [abs_prod, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
      have := mem_range.1 (mem_erase.1 (hsub hj)).2
      rw [abs_le]; constructor <;> omega
    have h3 : ((N.choose x : ℕ) : ℤ) ≤ 2 ^ N := by exact_mod_cast Nat.choose_le_two_pow N x
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, mul_pow, mul_assoc]
    calc _ ≤ (2 : ℤ) ^ N * ((N : ℤ) ^ R.card * (N : ℤ) ^ S.card) := by gcongr
      _ = _ := by rw [← pow_add, hcard]
  · have hlag : lagZ (A.image (ptZ N P)) (ptZ N P i) 0 = ∏ j ∈ S, (-(j : ZMod P)) * ((x : ZMod P) - j)⁻¹ := by
      rw [lagZ, ← image_erase (ptZ_injective hN), prod_image (fun a _ b _ h => ptZ_injective hN h), hS,
        prod_image (fun a _ b _ h => Fin.ext (by simpa using h))]
      exact prod_congr rfl fun j _ => by simp [ptZ, hx]
    have hne : ∀ j ∈ S, ((x : ZMod P) - j) ≠ 0 := by
      intro j hj h
      have h1 := mem_erase.1 (hsub hj)
      have h2 := mem_range.1 h1.2
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact h1.1 h.symm
    have hf : ((N.factorial : ℕ) : ZMod P) = (-1) ^ k * (N.choose x : ℕ) *
        ((∏ j ∈ R, ((x : ZMod P) - j)) * ∏ j ∈ S, ((x : ZMod P) - j)) := by
      have := congrArg (Int.cast : ℤ → ZMod P) hsplit
      push_cast at this
      rw [this, ← Nat.choose_mul_factorial_mul_factorial hxN, show N - x = k by omega]
      push_cast
      have : ((-1 : ZMod P) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      linear_combination (-(N.choose x : ZMod P) * x.factorial * k.factorial) * this
    rw [hlag, hf, prod_mul_distrib, prod_inv_distrib]
    push_cast
    have hD := prod_ne_zero_iff.2 hne
    field_simp

variable {S : Signer} {K : Type} (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

/-- Any `T` partial signatures interpolate to the output bit times `⌈P/2⌉`, plus an integer within the margin. -/
theorem decodes (B' : ℕ) (hP : E.P.Prime) (hN : ρ.N < E.P) (hT : 1 ≤ ρ.T) {pk : S.Γ.PK} {pub : E.Pub}
    {dk : Fin E.n → ZMod E.P} {x : S.Γ.SK × K} {ct : E.Ct} (hg : Good ρ E B' pk pub dk x ct) {sh : Fin ρ.N → Fin E.n → ZMod E.P}
    (hsh : sh ∈ (deal ρ E.n E.P dk).support) (A : Finset (Fin ρ.N)) (hA : A.card = ρ.T) (msg : Bytes)
    (p : Fin ρ.N → Fin ρ.m → ZMod E.P) (hp : ∀ i ∈ A, p i ∈ (law (partialSig ρ E pk pub ct (sh i) (S.rep pk msg))).support) (ν : Fin ρ.m) :
    ∃ z : ℤ, |z| ≤ ρ.N.factorial ^ 2 * B' + ρ.N * (2 * ρ.N) ^ ρ.N * ρ.Bsm ∧
      ∑ i ∈ A, lag (A.image (pt ρ E)) (pt ρ E i) 0 * p i ν =
        (if circuit ρ (S.rep pk msg) x ν then (((E.P + 1) / 2 : ℕ) : ZMod E.P) else 0) + z := by
  have := Fact.mk hP
  obtain ⟨c, rfl⟩ := mem_deal ρ E hsh
  obtain ⟨e', he', heq⟩ := hg msg ν
  have hpe : ∀ i ∈ A, ∃ e : ℤ, |e| ≤ ρ.Bsm ∧ p i ν = E.dot (E.eval pk (S.rep pk msg) pub ct ν) (dealt ρ E dk c i) +
      (((ρ.N.factorial : ℤ) * e : ℤ) : ZMod E.P) := by
    intro i hi
    have h := hp i hi
    unfold partialSig at h
    rw [law_draw, PMF.mem_support_map_iff] at h
    obtain ⟨e, -, he⟩ := h
    exact ⟨(e ν).val - ρ.Bsm, by have := (e ν).isLt; rw [abs_le]; constructor <;> omega, by rw [← he]⟩
  choose! e he hpe using hpe
  choose z hz hze using fun i => coeff_at_zero (P := E.P) hN A i
  have hint : ∀ l, dk l = ∑ i ∈ A, lagZ (A.image (ptZ ρ.N E.P)) (ptZ ρ.N E.P i) 0 * dealt ρ E dk c i l := by
    intro l
    have h := interp (A.image (ptZ ρ.N E.P)) (sharePoly (dk l) fun d => c d l)
      (by rw [card_image_of_injective _ (ptZ_injective hN), hA]; exact sharePoly_degree _ _ hT) 0
    rw [sum_image fun a _ b _ h => ptZ_injective hN h] at h
    simp only [sharePoly_eval, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, add_zero] at h
    exact h.trans (sum_congr rfl fun i _ => mul_comm _ _)
  refine ⟨(ρ.N.factorial ^ 2 : ℕ) * e' + ∑ i ∈ A, z i * e i, ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
    · rw [abs_mul, Nat.abs_cast]; push_cast; gcongr
    · have hc : (A.card : ℤ) ≤ ρ.N := by exact_mod_cast (by simpa using card_le_univ A : A.card ≤ ρ.N)
      calc _ ≤ ∑ _i ∈ A, (2 * ρ.N : ℤ) ^ ρ.N * ρ.Bsm := sum_le_sum fun i hi => by
            rw [abs_mul]; exact mul_le_mul (hz i) (he i hi) (abs_nonneg _) (by positivity)
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]; gcongr
  · show ∑ i ∈ A, lagZ (A.image (ptZ ρ.N E.P)) (ptZ ρ.N E.P i) 0 * p i ν = _
    have hd : E.dot (E.eval pk (S.rep pk msg) pub ct ν) dk = ∑ i ∈ A, lagZ (A.image (ptZ ρ.N E.P)) (ptZ ρ.N E.P i) 0 *
        E.dot (E.eval pk (S.rep pk msg) pub ct ν) (dealt ρ E dk c i) := by
      simp only [FHE.dot, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      conv_lhs => rw [hint l, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [Int.cast_add, ← add_assoc, ← heq, hd, Int.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hpe i hi, Int.cast_mul, Int.cast_mul, ← hze i, Int.cast_natCast]
    ring

/-- Combine, step 2: under `4 D + 2 < P` the sum lies between `P/4` and `3P/4` exactly when the bit is 1. -/
theorem read_bit (P D : ℕ) [NeZero P] (h : 4 * D + 2 < P) (b : Bool) (z : ℤ) (hz : |z| ≤ D) :
    (P < 4 * ((if b then (((P + 1) / 2 : ℕ) : ZMod P) else 0) + z).val ∧
      4 * ((if b then (((P + 1) / 2 : ℕ) : ZMod P) else 0) + z).val < 3 * P) ↔ b = true := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  cases b with
  | true =>
    have e : (((((P + 1) / 2 : ℕ) : ZMod P) + z).val : ℤ) = ((P + 1) / 2 : ℕ) + z := by
      rw [show (((P + 1) / 2 : ℕ) : ZMod P) + z = (((((P + 1) / 2 : ℕ) : ℤ) + z : ℤ) : ZMod P) by rw [Int.cast_add, Int.cast_natCast],
        ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [if_true, iff_true]
    omega
  | false =>
    have e : (((z : ZMod P)).val : ℤ) = z ∨ (((z : ZMod P)).val : ℤ) = z + P := by
      rw [ZMod.val_intCast]
      rcases le_or_gt 0 z with h0 | h0
      · exact .inl (Int.emod_eq_of_lt h0 (by omega))
      · exact .inr (by rw [← Int.add_emod_right z P]; exact Int.emod_eq_of_lt (by omega) (by omega))
    simp only [Bool.false_eq_true, if_false, zero_add, iff_false]
    omega
theorem signs_holds : Signs := by
  intro S K ρ E B' hP hN hT hD pk pub dk x ct hg sh hsh A hA msg p hp
  funext ν
  have := Fact.mk hP
  obtain ⟨z, hz, he⟩ := decodes ρ E B' hP hN hT hg hsh A hA msg p hp ν
  have hz' : |z| ≤ ((ρ.N.factorial ^ 2 * B' + ρ.N * (2 * ρ.N) ^ ρ.N * ρ.Bsm : ℕ) : ℤ) := by push_cast; exact hz
  have := read_bit E.P _ hD (circuit ρ (S.rep pk msg) x ν) z hz'
  unfold readBits
  rw [he]
  by_cases hb : circuit ρ (S.rep pk msg) x ν <;> simp_all
end LowerBounds.Generic
