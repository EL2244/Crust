import NistP.Field.Bounds

/-!
# Products on 52-bit multiply-add instructions

`vpmadd52luq` and `vpmadd52huq` add the low and the high 52 bits of a product of two 52-bit numbers
to a 64-bit lane. With limbs of `w < 52` bits the high half stands `52 - w` bits above the next limb.
Prior work: Gueron and Krasnov (ARITH 2016), Drucker and Gueron (ePrint 2018/335), and the IFMA backend
of curve25519-dalek (limbs of 51 bits).
-/
namespace NistP.Limbs
open Finset

variable {N L : ℕ}

/-- STATUS: For operands below `2^52` the two halves make up the product. -/
theorem lo52_add_hi52 {a b : ℕ} (ha : a < 2 ^ 52) (hb : b < 2 ^ 52) :
    lo52 a b + 2 ^ 52 * hi52 a b = a * b := by
  rw [lo52, hi52, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_add_div]

theorem lo52_lt (a b : ℕ) : lo52 a b < 2 ^ 52 := Nat.mod_lt _ (by norm_num)

theorem hi52_lt (a b : ℕ) : hi52 a b < 2 ^ 52 := by
  have h1 := Nat.mod_lt a (show 0 < 2 ^ 52 by norm_num)
  have h2 := Nat.mod_lt b (show 0 < 2 ^ 52 by norm_num)
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' h1 h2)

/-- The instructions read 52 bits: what stands above them in an operand needn't be masked. -/
theorem lo52_hi52_mod (a b c d : ℕ) :
    lo52 (a + 2 ^ 52 * c) (b + 2 ^ 52 * d) = lo52 a b ∧
    hi52 (a + 2 ^ 52 * c) (b + 2 ^ 52 * d) = hi52 a b := by
  simp only [lo52, hi52, Nat.add_mul_mod_self_left, and_self]

/-- STATUS: With one operand shifted left by `s`, the product is cut at bit `52 - s`: the high half is
the carry into the next limb of a radix `2^(52 - s)`, the low half is the rest times `2^s`. -/
theorem split_preshift {a b s : ℕ} (hs : s ≤ 52) (ha : a < 2 ^ 52) (hb : b * 2 ^ s < 2 ^ 52) :
    hi52 a (b * 2 ^ s) = a * b / 2 ^ (52 - s) ∧
    lo52 a (b * 2 ^ s) = a * b % 2 ^ (52 - s) * 2 ^ s := by
  have e : 2 ^ 52 = 2 ^ (52 - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [lo52, hi52, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, ← mul_assoc, e,
    Nat.mul_div_mul_right _ _ (by positivity), Nat.mul_mod_mul_right]
  exact ⟨rfl, rfl⟩

/-- STATUS: The low half of `D 2^s` depends on the low `52 - s` bits of `D` only, so a number `D` of any
size times `2^s` is one low multiply-add and one shift. -/
theorem shift_by_lo52 (D : ℕ) {s : ℕ} (hs : s < 52) :
    lo52 D (2 ^ s) + 2 ^ 52 * (D / 2 ^ (52 - s)) = D * 2 ^ s := by
  have e : 2 ^ 52 = 2 ^ (52 - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs.le]
  rw [lo52, ← Nat.mul_mod]
  have : D / 2 ^ (52 - s) = D * 2 ^ s / 2 ^ 52 := by
    rw [e, Nat.mul_div_mul_right _ _ (by positivity)]
  rw [this, Nat.mod_add_div]

theorem mixWrap_cases (N L i j : ℕ) : mixWrap N L i j = 1 ∨ mixWrap N L i j = 2 := by
  unfold mixWrap; split_ifs <;> simp

theorem ifmaLo_add_ifmaHi {a b : ℕ → ℕ} (ha : ∀ i < L, 2 * a i < 2 ^ 52) (hb : ∀ i < L, b i < 2 ^ 52)
    (k : ℕ) : ifmaLo N L a b k + ifmaHi N L a b k * 2 ^ 52 = mixMul N L (up a) (up b) k := by
  simp only [ifmaLo, ifmaHi, mixMul, sumTo_eq, sum_mul, ← sum_add_distrib, up]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have h1 := ha i hi
  have h2 := hb _ (Nat.mod_lt (k + L - i) (by omega))
  rcases mixWrap_cases N L i ((k + L - i) % L) with h | h <;> rw [h]
  · have := lo52_add_hi52 (a := (1 : ℤ).toNat * a i) (by simp; omega) h2
    zify at this ⊢; simp at this ⊢; linarith
  · have := lo52_add_hi52 (a := (2 : ℤ).toNat * a i) h1 h2
    zify at this ⊢; simp at this ⊢; linarith

/-- STATUS: A mixed-radix product modulo `2^N - 1` on 52-bit multipliers: low halves stay, the sums of
high halves go to the next limb shifted by `52 - w`. It needs `2 a i < 2^52` and `b i < 2^52`. -/
theorem ifmaCol_modEq (hL : 0 < L) (hw : ∀ i < L, mixWidth N L i ≤ 52) {a b : ℕ → ℕ}
    (ha : ∀ i < L, 2 * a i < 2 ^ 52) (hb : ∀ i < L, b i < 2 ^ 52) :
    mixVal N L (ifmaCol N L a b) ≡ mixVal N L (up a) * mixVal N L (up b) [ZMOD 2 ^ N - 1] := by
  refine Int.ModEq.trans ?_ (mixVal_mixMul _ _)
  have := modEq_move (mixLayout (N := N) hL) hL (mix_wrap hL) (mixMul N L (up a) (up b))
    fun j => ifmaHi N L a b j * 2 ^ (52 - mixWidth N L j)
  rw [mixVal, valAt_congr]
  · exact this
  · intro i hi
    rw [ifmaCol, ← ifmaLo_add_ifmaHi ha hb, mul_assoc, ← pow_add, Nat.sub_add_cancel (hw i hi)]
    split_ifs <;> ring

/-- STATUS: However the columns `c k` are split into sums of low and of high halves, moving the high sums
to the next limb, shifted by `52 - w`, keeps the value modulo `2^N - 1`. -/
theorem join_modEq (hL : 0 < L) (hw : ∀ i < L, mixWidth N L i ≤ 52) {lo hi c : ℕ → ℤ}
    (h : ∀ k < L, lo k + hi k * 2 ^ 52 = c k) :
    mixVal N L (fun k => let j := if k = 0 then L - 1 else k - 1
      lo k + hi j * 2 ^ (52 - mixWidth N L j)) ≡ mixVal N L c [ZMOD 2 ^ N - 1] := by
  have := modEq_move (mixLayout (N := N) hL) hL (mix_wrap hL) c
    fun j => hi j * 2 ^ (52 - mixWidth N L j)
  rw [mixVal, valAt_congr]
  · exact this
  · intro i hi'
    rw [← h i hi', mul_assoc, ← pow_add, Nat.sub_add_cancel (hw i hi')]
    split_ifs <;> ring

/-- STATUS: A Toeplitz block whose entries all lie in `[0, 2^52)` is the sum of its low halves plus `2^52`
times the sum of its high halves. -/
theorem toep_halves {T : ℤ → ℤ} {x : ℕ → ℤ} {n : ℕ} {r : ℤ}
    (h : ∀ j < n, (0 ≤ T (r - j) ∧ T (r - j) < 2 ^ 52) ∧ 0 ≤ x j ∧ x j < 2 ^ 52) :
    (sumTo n fun j => ((lo52 (T (r - j)).toNat (x j).toNat : ℕ) : ℤ))
      + (sumTo n fun j => ((hi52 (T (r - j)).toNat (x j).toNat : ℕ) : ℤ)) * 2 ^ 52 = toep T n x r := by
  simp only [toep, sumTo_eq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h j (mem_range.1 hj)
  have := lo52_add_hi52 (a := (T (r - j)).toNat) (b := (x j).toNat) (by omega) (by omega)
  zify at this
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3] at this
  linarith

theorem ifmaLo_range (a b : ℕ → ℕ) (k : ℕ) :
    0 ≤ ifmaLo N L a b k ∧ ifmaLo N L a b k ≤ L * (2 ^ 52 - 1) := by
  refine ⟨sumTo_nonneg fun _ _ => by positivity, ?_⟩
  rw [ifmaLo, sumTo_eq]
  refine (sum_le_card_nsmul _ _ (2 ^ 52 - 1) fun i _ => ?_).trans (by simp)
  have := lo52_lt ((mixWrap N L i ((k + L - i) % L)).toNat * a i) (b ((k + L - i) % L))
  omega

/-- STATUS: The columns of a mixed-radix product on 52-bit multipliers are bounded by `L (2^52 - 1)` plus the shifted high part of a bound of the
plain column below. -/
theorem ifmaCol_bound (hL : 0 < L) {a b : ℕ → ℕ} (ha : ∀ i < L, 2 * a i < 2 ^ 52)
    (hb : ∀ i < L, b i < 2 ^ 52) {C : ℕ → ℤ} (hC : ∀ k < L, mixMul N L (up a) (up b) k ≤ C k)
    {k : ℕ} (hk : k < L) : 0 ≤ ifmaCol N L a b k ∧ ifmaCol N L a b k ≤ ifmaColHi N L C k := by
  have hhi : ∀ j < L, 0 ≤ ifmaHi N L a b j ∧ ifmaHi N L a b j ≤ C j / 2 ^ 52 := fun j hj => by
    refine ⟨sumTo_nonneg fun _ _ => by positivity, Int.le_ediv_of_mul_le (by norm_num) ?_⟩
    have := ifmaLo_add_ifmaHi (N := N) ha hb j
    have := (ifmaLo_range (N := N) (L := L) a b j).1
    have := hC j hj
    linarith
  have h1 := ifmaLo_range (N := N) (L := L) a b k
  have h2 := hhi (if k = 0 then L - 1 else k - 1) (by split_ifs <;> omega)
  unfold ifmaCol ifmaColHi
  exact ⟨add_nonneg h1.1 (mul_nonneg h2.1 (by positivity)),
    add_le_add h1.2 (mul_le_mul_of_nonneg_right h2.2 (by positivity))⟩

/-- The unit of magnitude: `2^w - 1 + 2^s`. -/
def unitS (N L s i : ℕ) : ℤ := 2 ^ mixWidth N L i - 1 + 2 ^ s

/-- The side conditions of the table below: operands of magnitudes up to `m` and `n` fit the multiplier,
and `r` products of total magnitude `M` give columns below `2^64` that one carry brings to one unit. -/
def IfmaOk (N L s m n r M : ℕ) : Prop :=
  let T := unitS N L s
  let C := fun k => (r - 1 : ℤ) * (L * (2 ^ 52 - 1)) + ifmaColHi N L (fun k => M * mixMul N L T T k) k
  ∀ i < L, mixWidth N L i ≤ 52 ∧ 2 * (m * T i) < 2 ^ 52 ∧ n * T i < 2 ^ 52 ∧ C i < 2 ^ 64 ∧
    parCarryHi 1 L (mixWidth N L) C i ≤ T i ∧ 0 ≤ mixMul N L T T i

instance {s m n r M : ℕ} : Decidable (IfmaOk N L s m n r M) := by unfold IfmaOk; infer_instance

/-- STATUS: Closed table for a product on 52-bit multipliers: if the side conditions evaluate to true,
operands of magnitudes `m' ≤ m`, `n' ≤ n`, `m' n' ≤ M` give columns within 64 bits and, after one parallel
carry, a result of magnitude 1 with the right value. -/
theorem ifma_mul (hL : 0 < L) {s m n M m' n' : ℕ} (ok : IfmaOk N L s m n 1 M) {a b : ℕ → ℕ}
    (ha : Mag L (unitS N L s) m' (up a)) (hb : Mag L (unitS N L s) n' (up b))
    (hm : m' ≤ m) (hn : n' ≤ n) (hM : m' * n' ≤ M) :
    let col := ifmaCol N L a b
    let r := parCarry 1 L (mixWidth N L) col
    (∀ k < L, 0 ≤ col k ∧ col k < 2 ^ 64) ∧ Mag L (unitS N L s) 1 r ∧
    mixVal N L r ≡ mixVal N L (up a) * mixVal N L (up b) [ZMOD 2 ^ N - 1] := by
  intro col r
  simp only [IfmaOk, Nat.cast_one, sub_self, zero_mul, zero_add] at ok
  have hT : ∀ i < L, 0 ≤ unitS N L s i := fun i _ => by
    have : (0 : ℤ) < 2 ^ mixWidth N L i := by positivity
    have : (0 : ℤ) < 2 ^ s := by positivity
    unfold unitS; omega
  have ha' : ∀ i < L, 2 * a i < 2 ^ 52 := fun i hi => by
    have h1 := ((ha.mono hm hT) i hi).2; have h2 := (ok i hi).2.1
    simp only [up] at h1; zify; linarith
  have hb' : ∀ i < L, b i < 2 ^ 52 := fun i hi => by
    have h1 := ((hb.mono hn hT) i hi).2; have h2 := (ok i hi).2.2.1
    simp only [up] at h1; zify; linarith
  have hc := fun k hk => ifmaCol_bound (N := N) hL ha' hb'
    (C := fun k => M * mixMul N L (unitS N L s) (unitS N L s) k) (k := k)
    (fun k hk => (ha.mul hb k).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (ok k hk).2.2.2.2.2)) hk
  refine ⟨fun k hk => ⟨(hc k hk).1, (hc k hk).2.trans_lt (ok k hk).2.2.2.1⟩, fun k hk => ?_, ?_⟩
  · have := parCarry_bound (w := mixWidth N L) (A := fun _ => 0) hL zero_le_one hc hk
    refine ⟨le_trans ?_ this.1, this.2.trans (by simpa using (ok k hk).2.2.2.2.1)⟩
    simp [parCarryLo]
  · exact (parCarry_modEq (mixLayout hL) hL (mix_wrap hL) _).trans
      (ifmaCol_modEq hL (fun i hi => (ok i hi).1) ha' hb')

theorem ifmaColHi_add (C D : ℕ → ℤ) (k : ℕ) : ifmaColHi N L C k + ifmaColHi N L D k
    ≤ L * (2 ^ 52 - 1) + ifmaColHi N L (fun k => C k + D k) k := by
  unfold ifmaColHi
  dsimp only
  generalize (if k = 0 then L - 1 else k - 1) = j
  have h : C j / 2 ^ 52 + D j / 2 ^ 52 ≤ (C j + D j) / 2 ^ 52 := by omega
  have := mul_le_mul_of_nonneg_right h (show (0 : ℤ) ≤ 2 ^ (52 - mixWidth N L j) by positivity)
  linarith

theorem ifmaColHi_mono {C D : ℕ → ℤ} (hL : 0 < L) (h : ∀ k < L, C k ≤ D k) {k : ℕ} (hk : k < L) :
    ifmaColHi N L C k ≤ ifmaColHi N L D k :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (ediv_two_pow_mono (h _ (by split_ifs <;> omega)) 52) (by positivity))

/-- STATUS: The closed table on 52-bit multipliers for a sum `a b + c d` in one set of columns. -/
theorem ifma_mul2 (hL : 0 < L) {s m n M m₁ n₁ m₂ n₂ : ℕ} (ok : IfmaOk N L s m n 2 M)
    {a b c d : ℕ → ℕ}
    (ha : Mag L (unitS N L s) m₁ (up a)) (hb : Mag L (unitS N L s) n₁ (up b))
    (hc : Mag L (unitS N L s) m₂ (up c)) (hd : Mag L (unitS N L s) n₂ (up d))
    (hm : m₁ ≤ m ∧ m₂ ≤ m) (hn : n₁ ≤ n ∧ n₂ ≤ n) (hM : m₁ * n₁ + m₂ * n₂ ≤ M) :
    let col := fun k => ifmaCol N L a b k + ifmaCol N L c d k
    let r := parCarry 1 L (mixWidth N L) col
    (∀ k < L, 0 ≤ col k ∧ col k < 2 ^ 64) ∧ Mag L (unitS N L s) 1 r ∧
    mixVal N L r ≡ mixVal N L (up a) * mixVal N L (up b) + mixVal N L (up c) * mixVal N L (up d)
      [ZMOD 2 ^ N - 1] := by
  intro col r
  simp only [IfmaOk, Nat.cast_ofNat, show (2 : ℤ) - 1 = 1 by norm_num, one_mul] at ok
  have hT : ∀ i < L, 0 ≤ unitS N L s i := fun i _ => by
    have : (0 : ℤ) < 2 ^ mixWidth N L i := by positivity
    have : (0 : ℤ) < 2 ^ s := by positivity
    unfold unitS; omega
  have left : ∀ {a m'}, Mag L (unitS N L s) m' (up a) → m' ≤ m → ∀ i < L, 2 * a i < 2 ^ 52 :=
    fun ha hm i hi => by
      have h1 := ((ha.mono hm hT) i hi).2; have h2 := (ok i hi).2.1
      simp only [up] at h1; zify; linarith
  have right : ∀ {b n'}, Mag L (unitS N L s) n' (up b) → n' ≤ n → ∀ i < L, b i < 2 ^ 52 :=
    fun hb hn i hi => by
      have h1 := ((hb.mono hn hT) i hi).2; have h2 := (ok i hi).2.2.1
      simp only [up] at h1; zify; linarith
  have hcol : ∀ k < L, 0 ≤ col k ∧ col k ≤ L * (2 ^ 52 - 1)
      + ifmaColHi N L (fun k => M * mixMul N L (unitS N L s) (unitS N L s) k) k := fun k hk => by
    have h1 := ifmaCol_bound (N := N) hL (left ha hm.1) (right hb hn.1) (fun k _ => (ha.mul hb k).2) hk
    have h2 := ifmaCol_bound (N := N) hL (left hc hm.2) (right hd hn.2) (fun k _ => (hc.mul hd k).2) hk
    refine ⟨add_nonneg h1.1 h2.1, (add_le_add h1.2 h2.2).trans ((ifmaColHi_add _ _ k).trans
      (add_le_add le_rfl (ifmaColHi_mono hL (fun j hj => ?_) hk)))⟩
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (ok j hj).2.2.2.2.2
  refine ⟨fun k hk => ⟨(hcol k hk).1, (hcol k hk).2.trans_lt (ok k hk).2.2.2.1⟩, fun k hk => ?_, ?_⟩
  · have := parCarry_bound (w := mixWidth N L) (A := fun _ => 0) hL zero_le_one hcol hk
    refine ⟨le_trans ?_ this.1, this.2.trans (by simpa using (ok k hk).2.2.2.2.1)⟩
    simp [parCarryLo]
  · refine (parCarry_modEq (mixLayout hL) hL (mix_wrap hL) _).trans ?_
    have hw : ∀ i < L, mixWidth N L i ≤ 52 := fun i hi => (ok i hi).1
    rw [valAt_add]
    exact (ifmaCol_modEq hL hw (left ha hm.1) (right hb hn.1)).add
      (ifmaCol_modEq hL hw (left hc hm.2) (right hd hn.2))

/-- STATUS: The table for `2^521 - 1`: eleven limbs with slack `2^13` take magnitudes up to 7 and 15;
twelve limbs with slack `2^18` take 127 and 255 with a product up to 2048. Sums of two products: eleven
limbs take a total of 64 with slack `2^13` and any total (210) with `2^15`, twelve limbs 2048. -/
theorem ifma_521_tables :
    IfmaOk 521 11 13 7 15 1 105 ∧ IfmaOk 521 12 18 127 255 1 2048 ∧
    IfmaOk 521 11 13 7 15 2 64 ∧ IfmaOk 521 11 15 7 15 2 210 ∧ IfmaOk 521 12 18 127 255 2 2048 := by
  decide +kernel

/-- A left factor of magnitude 8 doesn't fit when doubled, and ten limbs don't fit at all. -/
example : ¬ IfmaOk 521 11 13 8 15 1 64 ∧ ¬ IfmaOk 521 10 13 1 1 1 1 := by decide +kernel

/-! ## The plain product in a uniform radix -/

theorem schoolLo_add_schoolHi {a b : ℕ → ℕ} (ha : ∀ i < L, a i < 2 ^ 52) (hb : ∀ i < L, b i < 2 ^ 52)
    (k : ℕ) : schoolLo L a b k + schoolHi L a b k * 2 ^ 52 = schoolMul L (up a) (up b) k := by
  simp only [schoolLo, schoolHi, schoolMul, sumTo_eq, sum_mul, ← sum_add_distrib, up]
  refine sum_congr rfl fun i hi => ?_
  split_ifs with h
  · have := lo52_add_hi52 (ha i (mem_range.1 hi)) (hb _ h.2)
    zify at this; linarith
  · simp

/-- STATUS: The `2 L` columns of a plain product in radix `2^w`, `w ≤ 52` (P-384: `w = 48`, the sums of
high halves times 16), have the value of the product. -/
theorem valAt_schoolCol {w : ℕ} (hw : w ≤ 52) (hL : 0 < L) {a b : ℕ → ℕ}
    (ha : ∀ i < L, a i < 2 ^ 52) (hb : ∀ i < L, b i < 2 ^ 52) :
    valAt (2 * L) (fun i => w * i) (schoolCol w L a b)
      = valAt L (fun i => w * i) (up a) * valAt L (fun i => w * i) (up b) := by
  have := valAt_move (uniformLayout w) (L := 2 * L) (by omega) 0 (schoolMul L (up a) (up b))
    fun j => schoolHi L a b j * 2 ^ (52 - w)
  have h0 : schoolHi L a b (2 * L - 1) = 0 := by
    rw [schoolHi, sumTo_eq]
    exact sum_eq_zero fun i hi => by
      have := mem_range.1 hi
      rw [ite_eq_right (by omega)]
  rw [h0, valAt_schoolMul _ _ _ (by omega)] at this
  rw [valAt_congr, this]
  · simp
  · intro i _
    rw [schoolCol, ← schoolLo_add_schoolHi ha hb, mul_assoc, ← pow_add, Nat.sub_add_cancel hw]
    split_ifs <;> ring

/-- An instance, and one outside the hypotheses (the doubled left factor passes `2^52`). -/
example :
    let ok := fun (a b : ℕ → ℕ) => mixVal 521 11 (ifmaCol 521 11 a b) % (2 ^ 521 - 1)
      = mixVal 521 11 (up a) * mixVal 521 11 (up b) % (2 ^ 521 - 1)
    ok (fun i => 2 ^ 51 - 1 - i) (fun i => 2 ^ 52 - 1 - i) ∧ ¬ ok (fun _ => 2 ^ 51) (fun _ => 1) := by
  decide +kernel

end NistP.Limbs
