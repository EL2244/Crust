import SeedEngine.Proof.Link

/-! # The link in the exponent: the slack as a form in bits, and both coins together -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common
open scoped ENNReal

/-! ## The slack is a form in bits -/

theorem cast_number {R B : Type} [Semiring R] [Fintype B] (w : B → ℕ) (β : B → Bool) :
    (number w β : R) = ∑ i, (w i : R) * (β i).toNat := by
  simp [number]

/-- The integer weight of bit `i` in a slack whose numbers have the weights `w l`, `wN` and `wk`. -/
def slackWeight {L B : Type} [Fintype L] (q : ℕ) (a : L → ℕ) (w : L → B → ℕ) (wN wk : B → ℕ) (i : B) : ℤ :=
  ∑ l, (a l : ℤ) * w l i - wN i - q * wk i

/-- The slack is an integer form in the bits that it reads. -/
theorem slack_bits {L B : Type} [Fintype L] [Fintype B] (q e : ℕ) (a : L → ℕ) (w : L → B → ℕ) (wN wk : B → ℕ) (β : B → Bool) :
    slack q (∑ l, a l * number (w l) β) e (number wN β) (number wk β) =
      ∑ i, slackWeight q a w wN wk i * (β i).toNat - (e - q) := by
  have h : ∑ l, (a l : ℤ) * ∑ i, (w l i : ℤ) * (β i).toNat = ∑ i, (∑ l, (a l : ℤ) * w l i) * (β i).toNat := by
    simp only [mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  simp only [slack, slackWeight, Nat.cast_sum, Nat.cast_mul, cast_number, h, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  ring

/-- The exponent `η_i` of a leaf, for integer forms with the weights `c t`. -/
def leafExponent {n : ℕ} {R B : Type} [Fintype R] (χ : R → ZMod n) (c : R → B → ℤ) (i : B) : ZMod n := ∑ t, χ t * c t i

/-- `Σ_t χ_t ε_t = Σ_i η_i β_i - y` for forms `ε_t = Σ_i c_{t,i} β_i - y_t`. -/
theorem sum_forms {n : ℕ} {R B : Type} [Fintype R] [Fintype B] (χ : R → ZMod n) (c : R → B → ℤ) (y ε : R → ℤ) (β : B → Bool)
    (h : ∀ t, ε t = ∑ i, c t i * (β i).toNat - y t) :
    ∑ t, χ t * (ε t : ZMod n) = ∑ i, leafExponent χ c i * (β i).toNat - ∑ t, χ t * y t := by
  simp only [h, leafExponent, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sub, sum_sub_distrib, mul_sum,
    sum_mul, mul_assoc]
  rw [sum_comm]

/-- The leaves multiply to `w^y` exactly if the exponents cancel the forms. -/
theorem leaves_forms {K R B : Type} [Field K] [CharP K 2] [Fintype R] [Fintype B] {n : ℕ} [NeZero n] {w : K}
    (hw : orderOf w = n) (χ : R → ZMod n) (c : R → B → ℤ) (y ε : R → ℤ) (β : B → Bool)
    (h : ∀ t, ε t = ∑ i, c t i * (β i).toNat - y t) :
    ∏ i, leaf w (leafExponent χ c i) (β i).toNat = w ^ (∑ t, χ t * (y t : ZMod n)).val ↔ ∑ t, χ t * (ε t : ZMod n) = 0 := by
  rw [leaves K B n w hw, sum_forms χ c y ε β h, sub_eq_zero]

/-- The same for the slacks of a dealer. -/
theorem leaves_slack {K R L B : Type} [Field K] [CharP K 2] [Fintype R] [Fintype L] [Fintype B] {n : ℕ} [NeZero n] {w : K}
    (hw : orderOf w = n) (q : ℕ) (χ : R → ZMod n) (a : R → L → ℕ) (wV : L → B → ℕ) (wN wk : R → B → ℕ) (e : R → ℕ)
    (β : B → Bool) :
    ∏ i, leaf w (leafExponent χ (fun t => slackWeight q (a t) wV (wN t) (wk t)) i) (β i).toNat =
        w ^ (∑ t, χ t * ((e t - q : ℤ) : ZMod n)).val ↔
      ∑ t, χ t * (slack q (∑ l, a t l * number (wV l) β) (e t) (number (wN t) β) (number (wk t) β) : ZMod n) = 0 :=
  leaves_forms hw χ _ _ _ β fun t => slack_bits q (e t) (a t) wV (wN t) (wk t) β

/-! ## Both coins -/

/-- The claim on the second coin, for any way to decide equality of indices. -/
theorem second_coin {n b : ℕ} [NeZero n] {T : Type} [Fintype T] [i : DecidableEq T] (ε : T → ℤ) (h : ε ≠ 0)
    (hb : ∀ t, |ε t| < b) : mean (unif (T → ZMod n)) (fun χ => ind (∑ t, χ t * (ε t : ZMod n) = 0)) ≤ b / n := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  exact secondCoin n b T ε h hb

/-- The claim on the first coin, for any way to decide equality of indices. -/
theorem first_coin {q n : ℕ} [Fact q.Prime] {T : Type} [Fintype T] [i : DecidableEq T] (gap : T → ZMod q) (c : Fin n → ZMod q)
    (h : gap ≠ 0) :
    mean (unif (Fin n → T → ZMod q)) (fun lam => ind (∀ t, ∑ ι, lam t ι * gap ι + c t = 0)) = 1 / (q : ℝ≥0∞) ^ n := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  exact firstCoin q n T gap c h

/-- Let a tie be false. Numbers, residues `ν` and numbers `N` are fixed before the weights `λ`, and notes and quotients
may read `λ`. Then all tested residues are zero and the exponents `χ` cancel the slacks of each dealer with chance at most
`q⁻ʳ + b / n`, if all slacks lie below `b` in size. -/
theorem link_coins {q r n b : ℕ} [Fact q.Prime] [NeZero n] {D L T : Type} [Fintype D] [Fintype L] [Fintype T] (V : D → L → ℕ)
    (a : D → L → T → ZMod q) (B : T → ZMod q) (ν : Fin r → D → ZMod q) (N : Fin r → D → ℕ)
    (e : (Fin r → T → ZMod q) → Fin r → D → ZMod q) (k : (Fin r → T → ZMod q) → Fin r → D → ℕ)
    (hg : ∃ ι, ∑ p, ∑ l, a p l ι * V p l ≠ B ι)
    (hb : ∀ lam t p, |slack q (∑ l, hat (lam t) (a p l) * V p l) (e lam t p).val (N t p) (k lam t p)| < b) :
    mean (unif (Fin r → T → ZMod q)) (fun lam => mean (unif (Fin r → ZMod n)) fun χ =>
      ind ((∀ t, ∑ p, (ν t p + e lam t p) - ∑ ι, lam t ι * B ι = 0) ∧ ∀ p, ∑ t, χ t *
        (slack q (∑ l, hat (lam t) (a p l) * V p l) (e lam t p).val (N t p) (k lam t p) : ZMod n) = 0)) ≤
      1 / (q : ℝ≥0∞) ^ r + b / n := by
  have hg' : (fun ι => ∑ p, ∑ l, a p l ι * V p l - B ι) ≠ 0 := by
    obtain ⟨ι, h⟩ := hg
    exact fun h0 => h (sub_eq_zero.1 (congrFun h0 ι))
  rw [← firstCoin q r T _ (fun t => ∑ p, (ν t p - N t p)) hg', add_comm, ← mean_const (unif (Fin r → T → ZMod q)) (b / n)]
  refine mean_le_add_bad _ (fun _ => mean_ind_le_one _ _) fun lam _ h => ?_
  obtain ⟨t, ht⟩ := not_forall.1 h
  by_cases h0 : ∑ p, (ν t p + e lam t p) - ∑ ι, lam t ι * B ι = 0
  · obtain ⟨p, hp⟩ := exists_slack_ne_zero V a B (lam t) (ν t) (e lam t) (N t) (k lam t) h0 ht
    exact le_trans (mean_ind_mono _ fun χ _ h => h.2 p) (second_coin _ (fun h => hp (congrFun h t)) fun t => hb lam t p)
  · exact mean_le _ fun χ _ => (ind_neg fun h => h0 (h.1 t)).le.trans zero_le

/-- The same at `q = 8380417`, within the sizes of the link. -/
theorem link_coins_sized {r n : ℕ} [Fact (Nat.Prime 8380417)] [NeZero n] {D L T : Type} [Fintype D] [Fintype L] [Fintype T]
    (V : D → L → ℕ) (a : D → L → T → ZMod 8380417) (B : T → ZMod 8380417) (ν : Fin r → D → ZMod 8380417) (N : Fin r → D → ℕ)
    (e : (Fin r → T → ZMod 8380417) → Fin r → D → ZMod 8380417) (k : (Fin r → T → ZMod 8380417) → Fin r → D → ℕ)
    (hg : ∃ ι, ∑ p, ∑ l, a p l ι * V p l ≠ B ι) (hL : Fintype.card L ≤ 2 ^ 20) (hV : ∀ p l, V p l < 2 ^ 23)
    (hN : ∀ t p, N t p < 8380417) (hk : ∀ lam t p, k lam t p < 2 ^ 43) :
    mean (unif (Fin r → T → ZMod 8380417)) (fun lam => mean (unif (Fin r → ZMod n)) fun χ =>
      ind ((∀ t, ∑ p, (ν t p + e lam t p) - ∑ ι, lam t ι * B ι = 0) ∧ ∀ p, ∑ t, χ t *
        (slack 8380417 (∑ l, hat (lam t) (a p l) * V p l) (e lam t p).val (N t p) (k lam t p) : ZMod n) = 0)) ≤
      1 / ((8380417 : ℕ) : ℝ≥0∞) ^ r + ((8380417 + 1) * 2 ^ 43 : ℕ) / n :=
  link_coins V a B ν N e k hg fun lam t p => by
    have := (sizes L _ (V p) _ _ hL (fun l => hat_lt (lam t) (a p l)) (hV p) (ZMod.val_lt (e lam t p)) (hN t p)).1 _ (hk lam t p)
    exact_mod_cast this

/-- An honest dealer has a quotient of 43 bits with no slack, for its note `e = Z - ν` and a number `N ≡ ν` below `q`. -/
theorem exists_quotient {L : Type} [Fintype L] (a V : L → ℕ) (ν : ZMod 8380417) {N : ℕ} (hL : Fintype.card L ≤ 2 ^ 20)
    (ha : ∀ l, a l < 8380417) (hV : ∀ l, V l < 2 ^ 23) (hN : N < 8380417) (h : (N : ZMod 8380417) = ν) :
    ∃ k < 2 ^ 43, slack 8380417 (∑ l, a l * V l) (((∑ l, a l * V l : ℕ) : ZMod 8380417) - ν).val N k = 0 :=
  ⟨_, (sizes L a V _ N hL ha hV (ZMod.val_lt _) hN).2 (note_modEq _ N ν h)⟩

/-- **Honest dealers pass on values.** With true ties and numbers `N ≡ ν` below `q`, the notes `e = Z - ν` have quotients of 43
bits with no slack, and the tested residue is zero. -/
theorem link_complete {D L T : Type} [Fintype D] [Fintype L] [Fintype T] (V : D → L → ℕ) (a : D → L → T → ZMod 8380417)
    (B lam : T → ZMod 8380417) (ν : D → ZMod 8380417) (N : D → ℕ) (hg : ∀ ι, ∑ p, ∑ l, a p l ι * V p l = B ι)
    (hL : Fintype.card L ≤ 2 ^ 20) (hV : ∀ p l, V p l < 2 ^ 23) (hN : ∀ p, N p < 8380417)
    (hν : ∀ p, (N p : ZMod 8380417) = ν p) :
    ∃ k : D → ℕ, (∀ p, k p < 2 ^ 43 ∧ slack 8380417 (∑ l, hat lam (a p l) * V p l)
        (((∑ l, hat lam (a p l) * V p l : ℕ) : ZMod 8380417) - ν p).val (N p) (k p) = 0) ∧
      ∑ p, (ν p + (((∑ l, hat lam (a p l) * V p l : ℕ) : ZMod 8380417) - ν p)) - ∑ ι, lam ι * B ι = 0 := by
  choose k hk using fun p => exists_quotient (fun l => hat lam (a p l)) (V p) (ν p) hL (fun l => hat_lt _ _) (hV p) (hN p) (hν p)
  exact ⟨k, hk, tie_zero V a B lam ν _ N k hg hν fun p => (hk p).2⟩

/-- Each number below `2ⁿ` has `n` bits. -/
theorem exists_number_bits {n k : ℕ} (h : k < 2 ^ n) : ∃ β : Fin n → Bool, number (fun i : Fin n => 2 ^ i.val) β = k := by
  refine ⟨fun i => finFunctionFinEquiv.symm ⟨k, h⟩ i = 1, ?_⟩
  have := finFunctionFinEquiv_apply_val (finFunctionFinEquiv.symm (⟨k, h⟩ : Fin (2 ^ n)))
  rw [Equiv.apply_symm_apply] at this
  refine Eq.trans (sum_congr rfl fun i _ => ?_) this.symm
  beta_reduce
  generalize finFunctionFinEquiv.symm (⟨k, h⟩ : Fin (2 ^ n)) i = x
  fin_cases x <;> simp

/-- Any `n` bits give a number below `2ⁿ`. -/
theorem number_bits_lt {n : ℕ} (β : Fin n → Bool) : number (fun i : Fin n => 2 ^ i.val) β < 2 ^ n :=
  number_lt _ β (by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]
    exact Nat.geomSum_lt le_rfl fun _ h => mem_range.1 h)

/-- Nine sums and a field of `2²⁵⁶` elements give an error of at most `2⁻¹⁹⁰`. -/
theorem link_figure : 1 / ((8380417 : ℕ) : ℝ≥0∞) ^ 9 + ((8380417 + 1) * 2 ^ 43 : ℕ) / ((2 ^ 256 - 1 : ℕ) : ℝ≥0∞) ≤
    1 / 2 ^ 190 := by
  have h : ((2 ^ 256 - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

end SeedEngine.Proof
