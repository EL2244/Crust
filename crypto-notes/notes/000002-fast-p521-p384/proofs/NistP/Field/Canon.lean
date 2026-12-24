import NistP.Field.ReduceDefs
import NistP.Field.Limbs

/-!
# Word chains, masks and canonical values

The branch-free building blocks on lists of 64-bit words compute what their names say.
-/
namespace NistP.Limbs

theorem wval_eq (l : List Word) : wval l = hornerN (2 ^ 64) (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [wval, hornerN, List.map_cons, ih]

theorem wval_lt (l : List Word) : wval l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp [wval]
  | cons x xs ih =>
    have := x.isLt
    rw [wval, List.length_cons, Nat.mul_succ, pow_add]
    generalize 2 ^ (64 * xs.length) = M at *
    omega

theorem wval_inj {a b : List Word} (hl : a.length = b.length) (h : wval a = wval b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have := x.isLt; have := y.isLt
      simp only [wval] at h
      rw [BitVec.eq_of_toNat_eq (x := x) (y := y) (by omega), ih (by simpa using hl) (by omega)]

theorem length_toWords (k x : ℕ) : (toWords k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [toWords, ih]

theorem wval_toWords (k x : ℕ) : wval (toWords k x) = x % 2 ^ (64 * k) := by
  induction k generalizing x with
  | zero => simp [toWords, wval, Nat.mod_one]
  | succ k ih =>
    rw [toWords, wval, ih, BitVec.toNat_ofNat, Nat.mul_succ, pow_add, mul_comm (2 ^ (64 * k)),
      Nat.mod_mul]

/-- STATUS: Add with carry: low word plus 2^64 times the carry is a + b + c. -/
theorem adc_spec (a b : Word) (c : Bool) :
    (adc a b c).1.toNat + 2 ^ 64 * (adc a b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  have := a.isLt; have := b.isLt; have := c.toNat_le
  simp only [adc, BitVec.toNat_ofNat]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + c.toNat
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega

/-- STATUS: Subtract with borrow: low word minus 2^64 times the borrow is a - b - c. -/
theorem sbb_spec (a b : Word) (c : Bool) :
    (sbb a b c).1.toNat + b.toNat + c.toNat = a.toNat + 2 ^ 64 * (sbb a b c).2.toNat := by
  have := a.isLt; have := b.isLt; have := c.toNat_le
  simp only [sbb, BitVec.toNat_ofNat]
  by_cases h : a.toNat < b.toNat + c.toNat
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega

/-- The words of `adc` and `sbb` are the wrapping sum and difference. -/
theorem adc_fst (a b : Word) (c : Bool) : (adc a b c).1 = a + b + BitVec.ofNat 64 c.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [adc, BitVec.toNat_add]

theorem sbb_fst (a b : Word) (c : Bool) : (sbb a b c).1 = a - b - BitVec.ofNat 64 c.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.toNat_le
  simp only [sbb, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- STATUS: Multiply-accumulate acc + a b + c of four 64-bit words never overflows two words. -/
theorem mac_spec (acc a b c : Word) :
    (mac acc a b c).1.toNat + 2 ^ 64 * (mac acc a b c).2.toNat
      = acc.toNat + a.toNat * b.toNat + c.toNat := by
  have h1 := acc.isLt; have h2 := c.isLt
  have h3 : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := a.isLt; omega) (by have := b.isLt; omega)
  simp only [mac, BitVec.toNat_ofNat]
  generalize a.toNat * b.toNat = t at *
  omega

theorem length_addW {a b : List Word} (c : Bool) (h : a.length = b.length) :
    (addW a b c).1.length = a.length := by
  induction a generalizing b c with
  | nil => simp [addW]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp [addW, ih _ (by simpa using h)]

theorem length_subW {a b : List Word} (c : Bool) (h : a.length = b.length) :
    (subW a b c).1.length = a.length := by
  induction a generalizing b c with
  | nil => simp [subW]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp [subW, ih _ (by simpa using h)]

/-- STATUS: A chain of add-with-carry adds two numbers of k words, with the carry out. -/
theorem addW_spec {a b : List Word} (c : Bool) (h : a.length = b.length) :
    wval (addW a b c).1 + 2 ^ (64 * a.length) * (addW a b c).2.toNat
      = wval a + wval b + c.toNat := by
  induction a generalizing b c with
  | nil => cases b with
    | nil => simp [addW, wval]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have h1 := ih (adc x y c).2 (b := ys) (by simpa using h)
      have h2 := adc_spec x y c
      simp only [addW, wval, List.length_cons, Nat.mul_succ, pow_add]
      linear_combination 2 ^ 64 * h1 + h2

/-- STATUS: A chain of subtract-with-borrow subtracts two numbers of k words, with the borrow out. -/
theorem subW_spec {a b : List Word} (c : Bool) (h : a.length = b.length) :
    wval (subW a b c).1 + wval b + c.toNat
      = wval a + 2 ^ (64 * a.length) * (subW a b c).2.toNat := by
  induction a generalizing b c with
  | nil => cases b with
    | nil => simp [subW, wval]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have h1 := ih (sbb x y c).2 (b := ys) (by simpa using h)
      have h2 := sbb_spec x y c
      simp only [subW, wval, List.length_cons, Nat.mul_succ, pow_add]
      linear_combination 2 ^ 64 * h1 + h2

/-- STATUS: The borrow out of a subtraction is set exactly if a < b. -/
theorem ltW_iff {a b : List Word} (h : a.length = b.length) :
    ltW a b = true ↔ wval a < wval b := by
  have h1 := subW_spec false h
  have h2 := wval_lt (subW a b false).1
  have h3 := wval_lt a
  rw [length_subW _ h] at h2
  unfold ltW
  generalize 2 ^ (64 * a.length) = M at *
  cases hb : (subW a b false).2 <;> simp [hb] at h1 ⊢ <;> omega

@[simp] theorem maskOf_true : maskOf true = BitVec.allOnes 64 := by decide
@[simp] theorem maskOf_false : maskOf false = 0 := by decide

/-- STATUS: Selection by a mask: a xor (m and (a xor b)) is b for the all-ones mask, a for zero. -/
theorem sel_maskOf (c : Bool) (a b : Word) : sel (maskOf c) a b = if c then b else a := by
  cases c
  · simp [sel]
  · simp only [sel, maskOf_true, BitVec.allOnes_and, ite_true]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem selW_maskOf (c : Bool) {a b : List Word} (h : a.length = b.length) :
    selW (maskOf c) a b = if c then b else a := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp [selW]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have := ih (b := ys) (by simpa using h)
      simp only [selW] at this
      simp only [selW, List.zipWith_cons_cons, this, sel_maskOf]
      cases c <;> rfl

theorem wval_andW (c : Bool) (a : List Word) : wval (andW (maskOf c) a) = c.toNat * wval a := by
  induction a with
  | nil => simp [andW, wval]
  | cons x xs ih =>
    simp only [andW] at ih
    simp only [andW, List.map_cons, wval, ih]
    cases c
    · simp
    · rw [maskOf_true, BitVec.and_allOnes]; simp

theorem length_andW (m : Word) (a : List Word) : (andW m a).length = a.length := by simp [andW]

/-- STATUS: The zero test: the top bit of (x or -x) is 0 for x = 0 and 1 otherwise. -/
theorem nonzeroBit_eq (x : Word) : nonzeroBit x = if x = 0 then 0 else 1 := by
  split
  · subst x; decide
  · rename_i h
    have hx : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have h1 := x.isLt
    have h2 := (x ||| -x).isLt
    have h3 : x.toNat ≤ (x ||| -x).toNat := by rw [BitVec.toNat_or]; exact Nat.left_le_or
    have h4 : (-x).toNat ≤ (x ||| -x).toNat := by rw [BitVec.toNat_or]; exact Nat.right_le_or
    rw [BitVec.toNat_neg] at h4
    apply BitVec.eq_of_toNat_eq
    rw [nonzeroBit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show _ = 1
    omega

theorem maskZero_eq (x : Word) : maskZero x = maskOf (decide (x = 0)) := by
  rw [maskZero, nonzeroBit_eq]
  split
  · rename_i h; rw [decide_eq_true h]; decide
  · rename_i h; rw [decide_eq_false h]; decide

theorem orAll_eq_zero (a : List Word) : orAll a = 0 ↔ wval a = 0 := by
  induction a with
  | nil => simp [orAll, wval]
  | cons x xs ih =>
    have e : x = 0 ↔ x.toNat = 0 := ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    have : x ||| orAll xs = 0 ↔ x = 0 ∧ orAll xs = 0 := BitVec.or_eq_zero_iff
    rw [orAll, this, ih, e, wval]
    omega

/-- STATUS: The or of all words followed by the zero test gives the all-ones mask exactly for the
number zero. -/
theorem isZeroW_eq (a : List Word) : isZeroW a = maskOf (decide (wval a = 0)) := by
  rw [isZeroW, maskZero_eq]; simp only [orAll_eq_zero]

/-- STATUS: The zero test of the word-wise xor decides equality. -/
theorem eqW_eq {a b : List Word} (h : a.length = b.length) : eqW a b = maskOf (decide (a = b)) := by
  rw [eqW, isZeroW, maskZero_eq]
  congr 2
  apply propext
  induction a generalizing b with
  | nil => cases b with
    | nil => simp [orAll]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have : (x ^^^ y) ||| orAll (List.zipWith (· ^^^ ·) xs ys) = 0 ↔ _ := BitVec.or_eq_zero_iff
      rw [List.zipWith_cons_cons, orAll, this, List.cons.injEq, ← ih (by simpa using h)]
      exact and_congr BitVec.xor_eq_zero_iff Iff.rfl

theorem length_reduceOnce {x m : List Word} (c : Bool) (h : x.length = m.length) :
    (reduceOnce x c m).length = x.length := by
  simp [reduceOnce, selW, length_subW _ h]

/-- STATUS: Conditional subtraction under the borrow mask takes a value below 2m (k words and a
carry bit) to its canonical residue modulo m. -/
theorem reduceOnce_spec {x m : List Word} (c : Bool) (h : x.length = m.length)
    (hv : wval x + 2 ^ (64 * x.length) * c.toNat < 2 * wval m) :
    wval (reduceOnce x c m) = (wval x + 2 ^ (64 * x.length) * c.toNat) % wval m := by
  have h1 := subW_spec false h
  have h2 := wval_lt (subW x m false).1
  have h3 := wval_lt x
  have h4 := wval_lt m
  rw [length_subW _ h] at h2
  rw [← h] at h4
  simp only [reduceOnce]
  rw [selW_maskOf _ (length_subW _ h)]
  generalize 2 ^ (64 * x.length) = M at *
  have key : ∀ v r : ℕ, r < wval m → (v = r ∨ v = r + wval m) → r = v % wval m := by
    rintro v r hr (rfl | rfl)
    · exact (Nat.mod_eq_of_lt hr).symm
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  apply key <;> cases hb : (subW x m false).2 <;> cases c <;> simp [hb] at h1 hv ⊢ <;> omega

/-- STATUS: Modular addition of word lists: for a + b < 2m the result is (a + b) mod m. -/
theorem addMod_spec {a b m : List Word} (h : a.length = b.length) (hm : a.length = m.length)
    (hv : wval a + wval b < 2 * wval m) :
    wval (addMod a b m) = (wval a + wval b) % wval m := by
  have h1 := addW_spec false h
  have hl := length_addW false h
  simp only [Bool.toNat_false, add_zero] at h1
  simp only [addMod]
  rw [reduceOnce_spec _ (hl.trans hm) (by rw [hl, h1]; exact hv), hl, h1]

/-- The difference with the modulus added back under the mask of the borrow is `a - b` or
`a - b + m`; it asks only `b ≤ a + m`, so `a` may be any words. -/
theorem subMod_val {a b m : List Word} (h : a.length = b.length) (hm : a.length = m.length)
    (hb : wval b ≤ wval a + wval m) :
    wval (subMod a b m) + wval b = wval a + if wval a < wval b then wval m else 0 := by
  have h1 := subW_spec false h
  have hl := length_subW false h
  have h2 := addW_spec (a := (subW a b false).1) (b := andW (maskOf (subW a b false).2) m) false
    (by rw [hl, length_andW, hm])
  have h3 := wval_lt (addW (subW a b false).1 (andW (maskOf (subW a b false).2) m) false).1
  rw [length_addW _ (by rw [hl, length_andW, hm]), hl] at h3
  have h4 := wval_lt (subW a b false).1
  have h5 := wval_lt m
  have h6 := wval_lt a
  rw [hl] at h2 h4
  rw [← hm] at h5
  rw [wval_andW] at h2
  simp only [subMod]
  generalize (addW (subW a b false).1 (andW (maskOf (subW a b false).2) m) false) = s at *
  generalize 2 ^ (64 * a.length) = M at *
  cases hb : (subW a b false).2 <;> cases hs : s.2 <;> simp [hb, hs] at h1 h2 <;> split <;> omega

/-- STATUS: Modular subtraction of word lists: for a, b < m the result r is below m and
r + b = a modulo m. -/
theorem subMod_spec {a b m : List Word} (h : a.length = b.length) (hm : a.length = m.length)
    (ha : wval a < wval m) (hb : wval b < wval m) :
    wval (subMod a b m) < wval m ∧ wval (subMod a b m) + wval b ≡ wval a [MOD wval m] := by
  have := subMod_val h hm (by omega)
  refine ⟨by split at this <;> omega, ?_⟩
  rw [this]; split <;> simp [Nat.ModEq]

theorem wval_zeros (a : List Word) : wval (a.map fun _ => 0) = 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, wval, ih]; rfl

/-- STATUS: Modular negation of a < m is canonical (0 goes to 0). -/
theorem negMod_spec {a m : List Word} (hm : a.length = m.length) (ha : wval a < wval m) :
    wval (negMod a m) = (wval m - wval a) % wval m := by
  have := subMod_val (a := a.map fun _ => 0) (b := a) (m := m) (by simp) (by simpa using hm)
    (by omega)
  rw [wval_zeros] at this
  rw [negMod]
  split at this
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have e : wval a = 0 := by omega
    rw [e, Nat.sub_zero, Nat.mod_self]; omega

theorem mulRow_spec (v : Word) {acc a : List Word} (c : Word) (h : acc.length = a.length) :
    (mulRow v acc a c).length = a.length + 1 ∧
      wval (mulRow v acc a c) = wval acc + wval a * v.toNat + c.toNat := by
  induction acc generalizing a c with
  | nil => cases a with
    | nil => simp [mulRow, wval]
    | cons _ _ => simp at h
  | cons r rs ih =>
    cases a with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨h0, h1⟩ := ih (mac r y v c).2 (a := ys) (by simpa using h)
      have h2 := mac_spec r y v c
      refine ⟨by simp [mulRow, h0], ?_⟩
      simp only [mulRow, wval]
      linear_combination 2 ^ 64 * h1 + h2

/-- STATUS: The schoolbook product by rows of multiply-accumulate gives acc + a b exactly, in
as many words as a and b have together. -/
theorem mulW_spec (a b : List Word) {acc : List Word} (h : acc.length = a.length) :
    (mulW a acc b).length = a.length + b.length ∧
      wval (mulW a acc b) = wval acc + wval a * wval b := by
  induction b generalizing acc with
  | nil => simp [mulW, wval, h]
  | cons v vs ih =>
    obtain ⟨h0, h1⟩ := mulRow_spec v 0 h
    rw [mulW]
    cases hr : mulRow v acc a 0 with
    | nil => rw [hr] at h0; simp at h0
    | cons r rs =>
      rw [hr] at h0 h1
      obtain ⟨h2, h3⟩ := ih (acc := rs) (by simpa using h0)
      refine ⟨by simp [h2]; omega, ?_⟩
      simp only [wval] at h1 ⊢
      have z : (0 : Word).toNat = 0 := rfl
      rw [z] at h1
      linear_combination 2 ^ 64 * h3 + h1

theorem mulRowIn_spec (v : Word) (acc a : List Word) (c : Word) :
    (mulRowIn v acc a c).length = acc.length ∧ ∃ o, wval (mulRowIn v acc a c)
      + 2 ^ (64 * acc.length) * o = wval acc + wval a * v.toNat + c.toNat := by
  induction acc generalizing a c with
  | nil => exact ⟨rfl, wval a * v.toNat + c.toNat, by simp [mulRowIn, wval]⟩
  | cons r rs ih =>
    obtain ⟨h0, o, h1⟩ := ih a.tail (mac r (a.headD 0) v c).2
    have h2 := mac_spec r (a.headD 0) v c
    have h3 : wval a = (a.headD 0).toNat + 2 ^ 64 * wval a.tail := by cases a <;> rfl
    refine ⟨by simp only [mulRowIn, List.length_cons, h0], o, ?_⟩
    simp only [mulRowIn, wval, List.length_cons, Nat.mul_succ, pow_add]
    rw [h3]
    linear_combination 2 ^ 64 * h1 + h2

theorem mulAddW_aux (a b acc : List Word) : (mulAddW a acc b).length = acc.length ∧
    ∃ o, wval (mulAddW a acc b) + 2 ^ (64 * acc.length) * o = wval acc + wval a * wval b := by
  induction b generalizing acc with
  | nil => exact ⟨rfl, 0, by simp [mulAddW, wval]⟩
  | cons v vs ih =>
    obtain ⟨h0, o, h1⟩ := mulRowIn_spec v acc a 0
    rw [mulAddW]
    cases hr : mulRowIn v acc a 0 with
    | nil =>
      rw [hr] at h0
      obtain rfl : acc = [] := List.length_eq_zero_iff.1 h0.symm
      exact ⟨rfl, wval a * wval (v :: vs), by simp [wval]⟩
    | cons r rs =>
      rw [hr] at h0 h1
      obtain ⟨h2, o', h3⟩ := ih rs
      refine ⟨by simp only [List.length_cons, h2, ← h0], o + o', ?_⟩
      have z : (0 : Word).toNat = 0 := rfl
      simp only [wval, ← h0, z, List.length_cons, Nat.mul_succ, pow_add] at h1 ⊢
      linear_combination 2 ^ 64 * h3 + h1

/-- STATUS: The product by rows cut off at the accumulator's length is acc + a b modulo 2^(64 k), so
it is exact whenever the result fits into the k words. -/
theorem mulAddW_spec (a b acc : List Word) :
    wval (mulAddW a acc b) = (wval acc + wval a * wval b) % 2 ^ (64 * acc.length) := by
  obtain ⟨h0, o, h1⟩ := mulAddW_aux a b acc
  rw [← h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h0 ▸ wval_lt _)]

theorem wval_append (a b : List Word) : wval (a ++ b) = wval a + 2 ^ (64 * a.length) * wval b := by
  induction a with
  | nil => simp [wval]
  | cons x xs ih => simp only [List.cons_append, wval, ih, List.length_cons]; ring

theorem wval_take_drop {k : ℕ} {l : List Word} (h : k ≤ l.length) :
    wval (l.take k) = wval l % 2 ^ (64 * k) ∧ wval (l.drop k) = wval l / 2 ^ (64 * k) := by
  have h1 := wval_append (l.take k) (l.drop k)
  have h2 := wval_lt (l.take k)
  rw [List.take_append_drop] at h1
  rw [List.length_take, min_eq_left h] at h1 h2
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h2, zero_add]
  exact ⟨rfl, rfl⟩

/-- The form with a spare top word: subtract, select by the borrow, drop the top word. -/
theorem reduceOnce_take {x m : List Word} {k : ℕ} (h : x.length = m.length) (hk : k ≤ x.length)
    (hm : wval m ≤ 2 ^ (64 * k)) (hv : wval x < 2 * wval m) :
    wval ((reduceOnce x false m).take k) = wval x % wval m := by
  have h1 := reduceOnce_spec false h (by simpa using hv)
  rw [(wval_take_drop (by rwa [length_reduceOnce _ h])).1, h1]
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ (by omega)).trans_le hm)).trans (by simp)

theorem shrd_toNat (lo hi : Word) {s : ℕ} (h : s ≤ 64) :
    (shrd lo hi s).toNat = lo.toNat / 2 ^ s + hi.toNat % 2 ^ s * 2 ^ (64 - s) := by
  have e : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have h1 : lo.toNat / 2 ^ s < 2 ^ (64 - s) := Nat.div_lt_of_lt_mul (e ▸ lo.isLt)
  rw [shrd, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, e, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, add_comm]

/-- STATUS: Funnel shifts of neighbouring words shift the whole number right by s bits, one word
shorter, if the top word is below 2^s. -/
theorem shrW_spec {s : ℕ} (h : s ≤ 64) (l : List Word) (y : Word) (hy : y.toNat < 2 ^ s) :
    wval (shrW s (l ++ [y])) = wval (l ++ [y]) / 2 ^ s := by
  have e : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have hp : 0 < 2 ^ s := by positivity
  induction l with
  | nil => simp [shrW, wval, Nat.div_eq_of_lt hy]
  | cons x xs ih =>
    obtain ⟨z, zs, hz⟩ : ∃ z zs, xs ++ [y] = z :: zs := by cases xs <;> simp
    rw [List.cons_append, hz, shrW, wval, ← hz, ih, shrd_toNat _ _ h, wval, hz]
    have h1 : z.toNat % 2 ^ s = wval (z :: zs) % 2 ^ s := by
      rw [wval, e, mul_assoc, Nat.add_mul_mod_self_left]
    have h2 := Nat.mod_add_div (wval (z :: zs)) (2 ^ s)
    rw [h1]
    generalize wval (z :: zs) = V at *
    conv_rhs => rw [e, mul_assoc, Nat.add_mul_div_left _ _ hp, ← h2]
    rw [e]; ring

/-- STATUS: Adding m under the mask of the lowest bit, keeping the carry and shifting computes
halfMod on words, which is the half modulo m if m is odd (halfMod_spec). -/
theorem halfW_spec {a m : List Word} (h : a.length = m.length) :
    wval (halfW a m) = halfMod (wval m) (wval a) := by
  have hl : a.length = (andW (maskOf ((a.getD 0 0).getLsbD 0)) m).length := by rw [length_andW, h]
  have h1 := addW_spec false hl
  have hb : ((a.getD 0 0).getLsbD 0).toNat = wval a % 2 := by
    cases a with
    | nil => rfl
    | cons x xs =>
      rw [List.getD_cons_zero, wval, BitVec.getLsbD, Nat.toNat_testBit]; omega
  have hc : ∀ c : Bool, (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by decide
  simp only [halfW]
  rw [shrW_spec (by norm_num) _ _ (by rw [hc]; exact Bool.toNat_lt _), wval_append,
    length_addW _ hl, wval, wval, hc, mul_zero, add_zero, h1, wval_andW, hb]
  rfl

example : wval (addMod [0xffffffffffffffff, 1] [5, 1] [7, 2]) = 0xfffffffffffffffd := by decide
example : wval (mulW [0xffffffffffffffff, 0xffffffffffffffff] [3, 0] [0xffffffffffffffff])
    = 3 + (2 ^ 128 - 1) * (2 ^ 64 - 1) := by decide

end NistP.Limbs
