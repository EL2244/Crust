import NistP.Scalar.RecodeSigned
import NistP.Scalar.WindowChain
import NistP.Scalar.Split

/-!
# Scalars split into parts: no exceptional addition, but for one scalar

First the closed form, for loops over columns; then the soundness of the checker of schedules.
-/
namespace NistP

/-! ## Columns -/

theorem partsMask_succ_add (L w m : ℕ) :
    partsMask L w (m + 1) + 2 ^ (L * m) = partsMask L w m + 2 ^ (L * m) * 2 ^ w := by
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le this
  rw [partsMask, hc, Nat.add_sub_cancel_left]; ring

theorem partsMask_self (L m : ℕ) : partsMask L L m = 2 ^ (L * m) - 1 := by
  induction m with
  | zero => simp [partsMask]
  | succ m ih =>
    have h := partsMask_succ_add L L m
    have : 1 ≤ 2 ^ (L * m) := Nat.one_le_two_pow
    rw [Nat.mul_succ, pow_add]; omega

theorem partsMask_mono {w w' : ℕ} (h : w ≤ w') (L m : ℕ) : partsMask L w m ≤ partsMask L w' m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) 1))

theorem partsMask_lt {L w : ℕ} (h : w ≤ L) (m : ℕ) : partsMask L w m < 2 ^ (L * m) := by
  have := partsMask_mono h L m
  rw [partsMask_self] at this
  have : 1 ≤ 2 ^ (L * m) := Nat.one_le_two_pow
  omega

theorem partsMask_merge (L w r m : ℕ) :
    partsMask L (w + r) m = 2 ^ w * partsMask L r m + partsMask L w m := by
  induction m with
  | zero => simp [partsMask]
  | succ m ih =>
    have h1 := partsMask_succ_add L (w + r) m
    have h2 := partsMask_succ_add L w m
    have h3 := congrArg (2 ^ w * ·) (partsMask_succ_add L r m)
    simp only [Nat.mul_add] at h3
    rw [ih, pow_add] at h1
    nlinarith

theorem partsMask_append (L w a b : ℕ) :
    partsMask L w (a + b) = partsMask L w a + 2 ^ (L * a) * partsMask L w b := by
  induction b with
  | zero => simp [partsMask]
  | succ b ih => rw [← add_assoc, partsMask, ih, partsMask, Nat.mul_add L, pow_add]; ring

/-- A column is a sum of digits `±1` over the bit positions of `partsMask`. -/
theorem partsVal_eq_sval {L w : ℕ} (h : w ≤ L) (X p m : ℕ) :
    partsVal X L p w m = sval (X >>> 1 >>> p) (partsMask L w m) := by
  induction m with
  | zero => simp [partsVal, partsMask]
  | succ m ih =>
    rw [partsVal, partsMask, sval_add (and_mul_pow_eq_zero (partsMask_lt h m) _), ih, sval_pow_mul,
      ← Nat.shiftRight_add (X >>> 1), sval_window]

theorem abs_partsVal_le (X L p w m : ℕ) : |partsVal X L p w m| ≤ partsMask L w m := by
  induction m with
  | zero => simp [partsVal, partsMask]
  | succ m ih =>
    have h := abs_sval_le (X >>> 1 >>> (p + L * m)) (2 ^ w - 1)
    rw [sval_window] at h
    rw [partsVal, partsMask]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (L * m)), Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow]
    exact add_le_add ih (mul_le_mul_of_nonneg_left h (by positivity))

/-- STATUS: Joining blocks of parts: the column of `a + b` parts is the column of the lower `a` parts plus
`2 ^ (L a)` times the column of the upper `b` parts. -/
theorem partsVal_append (X L p w a b : ℕ) :
    partsVal X L p w (a + b)
      = partsVal X L p w a + 2 ^ (L * a) * partsVal X L (p + L * a) w b := by
  induction b with
  | zero => simp [partsVal]
  | succ b ih =>
    rw [← add_assoc, partsVal, ih, partsVal, Nat.mul_add L, pow_add, add_assoc p]; ring

theorem partsVal_one (X L p w : ℕ) : partsVal X L p w 1 = oddDigit X p w := by simp [partsVal]

theorem partsVal_odd {L w m : ℕ} (hL : 1 ≤ L) (hw : 1 ≤ w) (hm : 1 ≤ m) (X p : ℕ) :
    partsVal X L p w m % 2 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have := oddDigit_odd X p hw
  rw [partsVal_append, partsVal_one, Nat.mul_one, pow_succ', mul_assoc]
  omega

/-- STATUS: One step of Horner's rule over columns: the `w + r` bit positions from `p` on in every part are
`2 ^ w` times the upper `r` bit positions plus the column of the lower `w` bit positions. -/
theorem partsVal_merge (X L p w r m : ℕ) :
    partsVal X L p (w + r) m = 2 ^ w * partsVal X L (p + w) r m + partsVal X L p w m := by
  induction m with
  | zero => simp [partsVal]
  | succ m ih =>
    rw [partsVal, partsVal, partsVal, ih, oddDigit_merge, add_right_comm p w]; ring

/-- STATUS: All bit positions of all parts together are the odd scalar `K < 2 ^ (L m)`. -/
theorem partsVal_all {K L m : ℕ} (hK : K % 2 = 1) (hlt : K < 2 ^ (L * m)) :
    partsVal (K + 2 ^ (L * m)) L 0 L m = K := by
  rw [partsVal_eq_sval le_rfl, partsMask_self, Nat.shiftRight_zero]
  exact sval_signBits hK hlt

theorem nzMod_partsVal {n L w m : ℕ} (hL : 1 ≤ L) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (h : partsMask L w m < n) (X p : ℕ) : NzMod n (partsVal X L p w m) :=
  nzMod_of_abs_lt (by have := partsVal_odd hL hw hm X p; omega)
    (lt_of_le_of_lt (abs_partsVal_le X L p w m) (by exact_mod_cast h))

theorem addOkZ_even_odd {n e : ℕ} (he : 1 ≤ e) {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : 2 ^ e * |a| + |b| < n) : AddOkZ n (2 ^ e * a) b := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
  have h0 : (2 : ℤ) ^ (e + 1) * a ≠ 0 := mul_ne_zero (by positivity) (by omega)
  refine addOkZ_of_small h0 (by omega) ?_ ?_ (by rwa [abs_mul, abs_of_pos (by positivity)]) <;>
    rw [pow_succ', mul_assoc] <;> omega

/-- STATUS: For odd `n`, the sum of a block of `a` parts of a column and the block of `b` parts above it is not
exceptional, at any height `2 ^ h'` and for any digits, if the bit positions of `a + b` parts sum to less than `n`. -/
theorem column_tree_ok {n L w a b : ℕ} (hn : n % 2 = 1) (hL : 1 ≤ L) (hw : 1 ≤ w) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (h : partsMask L w (a + b) < n) (X X' p p' h' : ℕ) :
    AddOkZ n (2 ^ h' * partsVal X L p w a) (2 ^ h' * (2 ^ (L * a) * partsVal X' L p' w b)) := by
  refine AddOkZ.two_pow_mul hn (AddOkZ.symm (addOkZ_even_odd (Nat.mul_pos hL ha)
    (partsVal_odd hL hw hb X' p') (partsVal_odd hL hw ha X p) ?_)) h'
  have h1 := abs_partsVal_le X L p w a
  have h2 := mul_le_mul_of_nonneg_left (abs_partsVal_le X' L p' w b)
    (by positivity : (0 : ℤ) ≤ 2 ^ (L * a))
  rw [partsMask_append] at h
  have : ((partsMask L w a + 2 ^ (L * a) * partsMask L w b : ℕ) : ℤ) < n := by exact_mod_cast h
  push_cast at this; linarith

/-- STATUS: A step of Horner's rule over columns is not exceptional while the bit positions used so far are
below `n`. -/
theorem column_step_ok {n L w r m : ℕ} (hL : 1 ≤ L) (hw : 1 ≤ w) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (h : partsMask L (w + r) m < n) (X p : ℕ) :
    AddOkZ n (2 ^ w * partsVal X L (p + w) r m) (partsVal X L p w m) := by
  refine addOkZ_even_odd hw (partsVal_odd hL hr hm X _) (partsVal_odd hL hw hm X _) ?_
  have h1 := abs_partsVal_le X L p w m
  have h2 := mul_le_mul_of_nonneg_left (abs_partsVal_le X L (p + w) r m)
    (by positivity : (0 : ℤ) ≤ 2 ^ w)
  rw [partsMask_merge] at h
  have : ((2 ^ w * partsMask L r m + partsMask L w m : ℕ) : ℤ) < n := by exact_mod_cast h
  push_cast at this; linarith

/-- The first half `R ± T` of a fused step, `R = 2 ^ (w - 1) A`. -/
theorem column_half_ok {n L w r m : ℕ} (hL : 1 ≤ L) (hw : 2 ≤ w) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (h : 2 ^ (w - 1) * partsMask L r m + partsMask L w m < n) (X p : ℕ) :
    AddOkZ n (2 ^ (w - 1) * partsVal X L (p + w) r m) (partsVal X L p w m) := by
  refine addOkZ_even_odd (by omega) (partsVal_odd hL hr hm X _) (partsVal_odd hL (by omega) hm X _) ?_
  have h1 := abs_partsVal_le X L p w m
  have h2 := mul_le_mul_of_nonneg_left (abs_partsVal_le X L (p + w) r m)
    (by positivity : (0 : ℤ) ≤ 2 ^ (w - 1))
  have : ((2 ^ (w - 1) * partsMask L r m + partsMask L w m : ℕ) : ℤ) < n := by exact_mod_cast h
  push_cast at this; linarith

theorem two_mul_partsMask_lt {L w r m : ℕ} (hL : w + r = L) (hr : 1 ≤ r) :
    2 * partsMask L w m < 2 ^ (L * m) := by
  have h1 := partsMask_mono (show 1 + w ≤ L by omega) L m
  rw [partsMask_merge, partsMask_self] at h1
  have : 1 ≤ 2 ^ (L * m) := Nat.one_le_two_pow
  omega

/-- STATUS: The last column.  For odd `K < 2 ^ (L m) ≤ 3 n` the accumulator is minus the column modulo `n`
exactly for `K = n`, and equal to it modulo `n` exactly for `K = splitBad n L w m`, that is `n` with bits
`1 .. w` of every part inverted. -/
theorem column_last {n K L w r m : ℕ} (hL : w + r = L) (hr : 1 ≤ r) (hK : K % 2 = 1)
    (hlt : K < 2 ^ (L * m)) (ht : 2 ^ (L * m) ≤ 3 * n) :
    let X := K + 2 ^ (L * m)
    ((n : ℤ) ∣ 2 ^ w * partsVal X L w r m + partsVal X L 0 w m ↔ K = n) ∧
    ((n : ℤ) ∣ 2 ^ w * partsVal X L w r m - partsVal X L 0 w m ↔ K = splitBad n L w m) := by
  intro X
  have h := last_addition (n := n) hK hlt ht (two_mul_partsMask_lt (m := m) hL hr)
  have h1 := partsVal_merge X L 0 w r m
  rw [hL, partsVal_all hK hlt, Nat.zero_add] at h1
  have h2 : partsVal X L 0 w m = sval (signBits (L * m) K) (partsMask L w m) :=
    partsVal_eq_sval (by omega) X 0 m
  rw [← h2, h1, add_sub_cancel_right] at h
  exact h

/-- The value after the columns `c - 1, .., 0`. -/
theorem foldl_columnOps (X L w m r c : ℕ) :
    (columnOps X L w m c).foldl Op.val (partsVal X L (w * c) r m)
      = partsVal X L 0 (w * c + r) m := by
  induction c generalizing r with
  | zero => simp [columnOps]
  | succ c ih =>
    rw [columnOps, List.foldl_append, foldl_replicate_dbl, List.foldl_cons, Op.val, Nat.mul_succ,
      ← partsVal_merge, ih, add_assoc]

theorem foldl_columnOpsFused {w : ℕ} (hw : 1 ≤ w) (X L m r c : ℕ) :
    (columnOpsFused X L w m c).foldl Op.val (partsVal X L (w * c) r m)
      = partsVal X L 0 (w * c + r) m := by
  induction c generalizing r with
  | zero => simp [columnOpsFused]
  | succ c ih =>
    rw [columnOpsFused, List.foldl_append, foldl_replicate_dbl, List.foldl_cons, Op.val, Nat.mul_succ,
      ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hw, ← partsVal_merge, ih, add_assoc]

/-- STATUS: Horner's rule over the columns of a run-time comb.  Let `n` be odd, let there be `m` parts of
`L = w (c + 1)` bit positions with `2 ^ (L m) ≤ 3 n`, and let the lowest `max w (L - w)` bit positions of all parts sum
to less than `n`. Started from the top column, the rule computes the odd scalar `K < 2 ^ (L m)`, and no
step is exceptional if `K` is neither `n` nor `splitBad n L w m`. -/
theorem columnOps_ok {n K L w c m : ℕ} (hn : n % 2 = 1) (hL : L = w * (c + 1)) (hw : 1 ≤ w)
    (hm : 1 ≤ m) (hK : K % 2 = 1) (hlt : K < 2 ^ (L * m)) (ht : 2 ^ (L * m) ≤ 3 * n)
    (hfit : partsMask L (max w (L - w)) m < n) (h1 : K ≠ n) (h2 : K ≠ splitBad n L w m) :
    let X := K + 2 ^ (L * m)
    ChainOk n (partsVal X L (w * c) w m) (columnOps X L w m c) ∧
      (columnOps X L w m c).foldl Op.val (partsVal X L (w * c) w m) = K := by
  intro X
  have hL1 : 1 ≤ L := by rw [hL]; exact Nat.mul_pos hw (by omega)
  refine ⟨?_, by rw [foldl_columnOps, ← Nat.mul_succ, ← hL]; exact partsVal_all hK hlt⟩
  have small : ∀ r ≤ L - w, partsMask L r m < n := fun r hr =>
    lt_of_le_of_lt (partsMask_mono (by omega) L m) hfit
  suffices h : ∀ c r, 1 ≤ r → w * c + r = L →
      ChainOk n (partsVal X L (w * c) r m) (columnOps X L w m c) from
    h c w hw (by rw [hL, Nat.mul_succ])
  intro c
  induction c with
  | zero => intros; trivial
  | succ c ih =>
    intro r hr e
    rw [Nat.mul_succ] at e
    have hA := nzMod_partsVal hL1 hr hm (small r (by omega)) X (w * c + w)
    rw [columnOps, chainOk_append, foldl_replicate_dbl, Nat.mul_succ]
    refine ⟨chainOk_replicate_dbl hn w hA, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · have hl := column_last (n := n) (m := m) (show w + r = L by omega) hr hK hlt ht
        simp only [Nat.mul_zero, Nat.zero_add] at hA ⊢
        exact ⟨hA.two_pow_mul hn w, nzMod_partsVal hL1 hw hm
          (lt_of_le_of_lt (partsMask_mono (by omega) L m) hfit) X 0,
          fun h => h2 (hl.2.1 h), fun h => h1 (hl.1.1 h)⟩
      · have : w ≤ w * c := Nat.le_mul_of_pos_right _ hc
        exact column_step_ok hL1 hw hr hm (small _ (by omega)) X _
    · rw [Op.val, ← partsVal_merge]
      exact ih (w + r) (by omega) (by omega)

/-- STATUS: Horner's rule over columns of width `w ≥ 2` in which the last doubling and the addition are
made as `2 R + T` by way of `R + T`.  For odd `n`, `2 ^ (L m) ≤ 3 n` and `|R| + |T|` below `n` in the last
column (`hfit`), it computes the odd scalar `K < 2 ^ (L m)`, and no step is exceptional for `K ≠ n`. -/
theorem columnOpsFused_ok {n K L w c m : ℕ} (hn : n % 2 = 1) (hL : L = w * (c + 1)) (hw : 2 ≤ w)
    (hm : 1 ≤ m) (hK : K % 2 = 1) (hlt : K < 2 ^ (L * m)) (ht : 2 ^ (L * m) ≤ 3 * n)
    (hfit : 2 ^ (w - 1) * partsMask L (L - w) m + partsMask L w m < n) (h1 : K ≠ n) :
    let X := K + 2 ^ (L * m)
    ChainOk n (partsVal X L (w * c) w m) (columnOpsFused X L w m c) ∧
      (columnOpsFused X L w m c).foldl Op.val (partsVal X L (w * c) w m) = K := by
  intro X
  have hL1 : 1 ≤ L := by rw [hL]; exact Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, by
    rw [foldl_columnOpsFused (by omega), ← Nat.mul_succ, ← hL]; exact partsVal_all hK hlt⟩
  have hp : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have small : ∀ r ≤ L - w, 2 ^ (w - 1) * partsMask L r m + partsMask L w m < n := fun r hr =>
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (partsMask_mono hr L m)) _) hfit
  have small' : ∀ r ≤ L - w, partsMask L r m < n := fun r hr => by
    have := small r hr
    have := Nat.mul_le_mul_right (partsMask L r m) hp
    omega
  suffices h : ∀ c r, 1 ≤ r → w * c + r = L →
      ChainOk n (partsVal X L (w * c) r m) (columnOpsFused X L w m c) from
    h c w (by omega) (by rw [hL, Nat.mul_succ])
  intro c
  induction c with
  | zero => intros; trivial
  | succ c ih =>
    intro r hr e
    rw [Nat.mul_succ] at e
    have hA := nzMod_partsVal hL1 hr hm (small' r (by omega)) X (w * c + w)
    have hv : 2 * (2 ^ (w - 1) * partsVal X L (w * c + w) r m) + partsVal X L (w * c) w m
        = partsVal X L (w * c) (w + r) m := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), ← partsVal_merge]
    rw [columnOpsFused, chainOk_append, foldl_replicate_dbl, Nat.mul_succ]
    refine ⟨chainOk_replicate_dbl hn _ hA, ⟨column_half_ok hL1 hw hr hm (small r (by omega)) X _, ?_⟩, ?_⟩
    · rw [hv]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rw [Nat.mul_zero, show w + r = L by omega, partsVal_all hK hlt]
        exact fun h => h1 ((natCast_dvd_iff_of_odd hK (by omega)).1 h)
      · have : w ≤ w * c := Nat.le_mul_of_pos_right _ hc
        exact nzMod_partsVal hL1 (by omega) hm (small' _ (by omega)) X _
    · rw [Op.val, hv]
      exact ih (w + r) (by omega) (by omega)

/-- STATUS: The repair by a doubling.  For the one exceptional scalar, twice the accumulator before the
last addition, and twice the last column, are both `K P`. -/
theorem column_last_repair {G : Type*} [AddCommGroup G] {P : G} {n L w r m : ℕ}
    (hP : addOrderOf P = n) (hn : n % 2 = 1) (hnt : n < 2 ^ (L * m)) (hL : w + r = L)
    (hr : 1 ≤ r) (ht : 2 ^ (L * m) ≤ 3 * n) :
    let K := splitBad n L w m
    let X := K + 2 ^ (L * m)
    let A := (2 ^ w * partsVal X L w r m) • P
    let T := partsVal X L 0 w m • P
    A + A = (K : ℤ) • P ∧ T + T = (K : ℤ) • P := by
  intro K X A T
  have hK : K % 2 = 1 := xor_two_mul_odd hn _
  have hlt : K < 2 ^ (L * m) := Nat.xor_lt_two_pow hnt (two_mul_partsMask_lt hL hr)
  have hAT : A = T := zsmul_congr hP ((column_last hL hr hK hlt ht).2.2 rfl)
  have h1 := partsVal_merge X L 0 w r m
  rw [hL, partsVal_all hK hlt, Nat.zero_add] at h1
  have : A + T = (K : ℤ) • P := by rw [h1, add_smul]
  rw [hAT] at this ⊢
  exact ⟨this, this⟩

/-- STATUS: For odd `n`, at least two columns, and the lowest `L - w` bit positions of all parts summing to less
than `n`: for every scalar no step of Horner's rule before the last addition is exceptional, and the
accumulator is then `2 ^ w` times the upper `L - w` bit positions of all parts. -/
theorem columnOps_dropLast_ok {n L w c m : ℕ} (hn : n % 2 = 1) (hL : L = w * (c + 2)) (hw : 1 ≤ w)
    (hm : 1 ≤ m) (hfit : partsMask L (L - w) m < n) (X : ℕ) :
    ChainOk n (partsVal X L (w * (c + 1)) w m) (columnOps X L w m (c + 1)).dropLast ∧
      (columnOps X L w m (c + 1)).dropLast.foldl Op.val (partsVal X L (w * (c + 1)) w m)
        = 2 ^ w * partsVal X L w (L - w) m ∧ NzMod n (2 ^ w * partsVal X L w (L - w) m) := by
  have hL1 : 1 ≤ L := by rw [hL]; exact Nat.mul_pos hw (by omega)
  have small : ∀ r ≤ L - w, partsMask L r m < n := fun r hr =>
    lt_of_le_of_lt (partsMask_mono hr L m) hfit
  suffices h : ∀ c r, 1 ≤ r → w * (c + 1) + r = L →
      ChainOk n (partsVal X L (w * (c + 1)) r m) (columnOps X L w m (c + 1)).dropLast ∧
      (columnOps X L w m (c + 1)).dropLast.foldl Op.val (partsVal X L (w * (c + 1)) r m)
        = 2 ^ w * partsVal X L w (L - w) m by
    have e : w * (c + 1) + w = L := by rw [hL, Nat.mul_succ w (c + 1)]
    exact ⟨(h c w hw e).1, (h c w hw e).2,
      (nzMod_partsVal hL1 (by rw [Nat.mul_succ] at e; omega) hm hfit X w).two_pow_mul hn w⟩
  intro c
  induction c with
  | zero =>
    intro r hr e
    simp only [Nat.zero_add, Nat.mul_one] at e ⊢
    rw [columnOps, columnOps, List.dropLast_concat, foldl_replicate_dbl, show L - w = r by omega]
    exact ⟨chainOk_replicate_dbl hn w (nzMod_partsVal hL1 hr hm (small r (by omega)) X _), rfl⟩
  | succ c ih =>
    intro r hr e
    have hne : columnOps X L w m (c + 1) ≠ [] := by simp [columnOps]
    rw [Nat.mul_succ] at e
    have hwc : w ≤ w * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [columnOps, List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil hne,
      chainOk_append, List.foldl_append, foldl_replicate_dbl, List.foldl_cons, ChainOk, Op.val,
      Nat.mul_succ w (c + 1), ← partsVal_merge]
    have := ih (w + r) (by omega) (by omega)
    exact ⟨⟨chainOk_replicate_dbl hn w (nzMod_partsVal hL1 hr hm (small r (by omega)) X _),
      column_step_ok hL1 hw hr hm (small _ (by omega)) X _, this.1⟩, this.2⟩

/-- STATUS: The last step with a selection, for odd `n < 2 ^ (L m) ≤ 3 n` and `partsMask L (max w r) m < n`.
Let `A` be the accumulator before the last addition and `T` the last column, for an odd `K < 2 ^ (L m)`,
`K ≠ n`.  Both are finite.  If `K` is the exceptional scalar, `2 A = 2 T = K P`; otherwise `A + T` is not exceptional and is `K P`. -/
theorem column_last_select {G : Type*} [AddCommGroup G] {P : G} {n K L w r m : ℕ}
    (hP : addOrderOf P = n) (hn : n % 2 = 1) (hL : w + r = L) (hw : 1 ≤ w) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hK : K % 2 = 1) (hlt : K < 2 ^ (L * m)) (hnt : n < 2 ^ (L * m)) (ht : 2 ^ (L * m) ≤ 3 * n)
    (hfit : partsMask L (max w r) m < n) (h1 : K ≠ n) :
    let X := K + 2 ^ (L * m)
    let A := (2 ^ w * partsVal X L w r m) • P
    let T := partsVal X L 0 w m • P
    A ≠ 0 ∧ T ≠ 0 ∧
      if K = splitBad n L w m then A + A = (K : ℤ) • P ∧ T + T = (K : ℤ) • P
      else AddOk A T ∧ A + T = (K : ℤ) • P := by
  intro X A T
  have hA := (nzMod_partsVal (n := n) (L := L) (by omega) hr hm
    (lt_of_le_of_lt (partsMask_mono (le_max_right w r) L m) hfit) X w).two_pow_mul hn w
  have hT := nzMod_partsVal (n := n) (L := L) (by omega) hw hm
    (lt_of_le_of_lt (partsMask_mono (le_max_left w r) L m) hfit) X 0
  refine ⟨(nzMod_iff hP _).1 hA, (nzMod_iff hP _).1 hT, ?_⟩
  split
  · rename_i h
    subst h
    exact column_last_repair hP hn hnt hL hr ht
  · rename_i h2
    have hl := column_last (n := n) hL hr hK hlt ht
    have e := partsVal_merge X L 0 w r m
    rw [hL, partsVal_all hK hlt, Nat.zero_add] at e
    exact ⟨(addOkZ_iff hP _ _).1 ⟨hA, hT, fun h => h2 (hl.2.1 h), fun h => h1 (hl.1.1 h)⟩,
      by rw [e, add_smul]⟩

/-! ## The checker of schedules -/

/-- The line uses earlier registers only and is not exceptional modulo `n`. -/
def SplitLine.Ok (n H : ℕ) (regs : List ℤ) : SplitLine → Prop
  | .leaf s M => NzMod n (sval (H >>> s) M)
  | .dbl i => i < regs.length ∧ NzMod n (regs.getD i 0)
  | .add i j => i < regs.length ∧ j < regs.length ∧ AddOkZ n (regs.getD i 0) (regs.getD j 0)
  | .dblAdd i j => i < regs.length ∧ j < regs.length ∧ DblAddOkZ n (regs.getD i 0) (regs.getD j 0)

/-- No line of the schedule is exceptional. -/
def SplitOk (n H : ℕ) : List ℤ → List SplitLine → Prop
  | _, [] => True
  | regs, l :: ls => l.Ok n H regs ∧ SplitOk n H (regs ++ [l.val H regs]) ls

/-- The value of a set of bit positions. -/
def symVal (H : ℕ) (r : ℕ × ℕ) : ℤ := sval (H >>> r.1) r.2

theorem getD_map_symVal {H : ℕ} {regs : List (ℕ × ℕ)} {i : ℕ} {r : ℕ × ℕ} (h : regs[i]? = some r) :
    i < (regs.map (symVal H)).length ∧ (regs.map (symVal H)).getD i 0 = symVal H r ∧
      symVal H r ∈ regs.map (symVal H) := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨by simpa using hi, by simp [List.getD_eq_getElem?_getD, h], ?_⟩
  exact List.mem_map_of_mem (List.mem_of_getElem? h)

theorem ne_zero_of_nzMod_sval {n H M : ℕ} (h : NzMod n (sval H M)) : M ≠ 0 := by
  rintro rfl; exact h (by simp)

theorem addOkZ_of_lowerPlace {n A B : ℕ} (H₁ H₂ : ℕ) (hA : A ≠ 0) (hB : B ≠ 0) (h : A + B < n)
    (hl : (lowerPlace A B || lowerPlace B A) = true) : AddOkZ n (sval H₁ A) (sval H₂ B) := by
  simp only [lowerPlace, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
  rcases hl with hl | hl
  · exact addOkZ_sval_of_val _ _ hl.1 hl.2 hB h
  · exact (addOkZ_sval_of_val _ _ hl.1 hl.2 hA (by omega)).symm

theorem last_addOkZ {n t K A B : ℕ} (hK : K % 2 = 1) (hlt : K < 2 ^ t) (ht : 2 ^ t ≤ 3 * n)
    (hd : A &&& B = 0) (hs : A + B = 2 ^ t - 1) (hB : 2 * B < 2 ^ t)
    (ha : NzMod n (sval (signBits t K) A)) (hb : NzMod n (sval (signBits t K) B)) :
    AddOkZ n (sval (signBits t K) A) (sval (signBits t K) B) ↔ K ∉ [n, n ^^^ 2 * B] := by
  have h := last_addition (n := n) hK hlt ht hB
  have e : (K : ℤ) - sval (signBits t K) B = sval (signBits t K) A := by
    have := sval_add hd (signBits t K)
    rw [hs, sval_signBits hK hlt] at this
    linarith
  rw [e] at h
  simp only [AddOkZ, ha, hb, true_and, List.mem_cons, List.not_mem_nil, or_false, not_or]
  rw [NzMod, NzMod, h.1, h.2, and_comm]

theorem SplitLine.check_spec {n t K : ℕ} (hn : n % 2 = 1) (hK : K % 2 = 1) (hlt : K < 2 ^ t)
    (ht : 2 ^ t ≤ 3 * n) {regs : List (ℕ × ℕ)} {l : SplitLine} {r : ℕ × ℕ} {e : List ℕ}
    (h : l.check n t (regs[·]?) = some (r, e)) :
    let H := signBits t K
    let vals := regs.map (symVal H)
    l.val H vals = symVal H r ∧
      ((∀ v ∈ vals, NzMod n v) → (l.Ok n H vals ↔ K ∉ e) ∧ (K ∉ e → NzMod n (symVal H r))) := by
  intro H vals
  cases l with
  | leaf s M =>
    simp only [SplitLine.check] at h
    split at h
    · rename_i hc
      cases h
      have := nzMod_sval (H >>> s) hc.1 hc.2
      exact ⟨rfl, fun _ => ⟨by simpa [SplitLine.Ok] using this, fun _ => this⟩⟩
    · cases h
  | dbl i =>
    simp only [SplitLine.check] at h
    split at h
    · rename_i s M hi
      cases h
      obtain ⟨h1, h2, h3⟩ := getD_map_symVal (H := H) hi
      have hv : symVal H (s, 2 * M) = 2 * symVal H (s + 1, M) := sval_two_mul H s M
      refine ⟨by rw [SplitLine.val, h2, hv], fun hz => ⟨?_, fun _ => hv ▸ (hz _ h3).two_mul hn⟩⟩
      rw [SplitLine.Ok, h2]
      exact iff_of_true ⟨h1, hz _ h3⟩ List.not_mem_nil
    · cases h
  | add i j =>
    simp only [SplitLine.check] at h
    split at h
    · rename_i s A s' B hi hj
      obtain ⟨h1, h2, h3⟩ := getD_map_symVal (H := H) hi
      obtain ⟨g1, g2, g3⟩ := getD_map_symVal (H := H) hj
      split at h
      · rename_i hc
        obtain ⟨rfl, hd⟩ := hc
        have hv : symVal H (s, A + B) = symVal H (s, A) + symVal H (s, B) := sval_add hd _
        have fin : ∀ e : List ℕ, ((∀ v ∈ vals, NzMod n v) →
            (AddOkZ n (symVal H (s, A)) (symVal H (s, B)) ↔ K ∉ e)) →
            (SplitLine.add i j).val H vals = symVal H (s, A + B) ∧
            ((∀ v ∈ vals, NzMod n v) → ((SplitLine.add i j).Ok n H vals ↔ K ∉ e) ∧
              (K ∉ e → NzMod n (symVal H (s, A + B)))) := by
          intro e he
          refine ⟨by rw [SplitLine.val, h2, g2, hv], fun hz => ⟨?_, fun hk => ?_⟩⟩
          · rw [SplitLine.Ok, h2, g2, ← he hz]
            exact ⟨fun h => h.2.2, fun h => ⟨h1, g1, h⟩⟩
          · rw [hv]; exact ((he hz).2 hk).2.2.2
        split at h
        · rename_i hs
          cases h
          refine fin _ fun hz => ?_
          exact iff_of_true (addOkZ_sval_of_disjoint (H >>> s) hd (ne_zero_of_nzMod_sval (hz _ h3))
            (ne_zero_of_nzMod_sval (hz _ g3)) hs) List.not_mem_nil
        · split at h
          · rename_i hs
            obtain ⟨rfl, hs⟩ := hs
            split at h
            · rename_i hB
              cases h
              exact fin _ fun hz => last_addOkZ hK hlt ht hd hs hB (hz _ h3) (hz _ g3)
            · split at h
              · rename_i hA
                cases h
                refine fin _ fun hz => ?_
                rw [← last_addOkZ hK hlt ht (by rwa [Nat.and_comm]) (by omega) hA (hz _ g3) (hz _ h3)]
                exact ⟨AddOkZ.symm, AddOkZ.symm⟩
              · cases h
          · cases h
      · cases h
    · cases h
  | dblAdd i j =>
    simp only [SplitLine.check] at h
    split at h
    · rename_i s' A s B hi hj
      obtain ⟨h1, h2, h3⟩ := getD_map_symVal (H := H) hi
      obtain ⟨g1, g2, g3⟩ := getD_map_symVal (H := H) hj
      split at h
      · rename_i hc
        obtain ⟨rfl, hd, hs, hl⟩ := hc
        have hv : symVal H (s, 2 * A + B) = 2 * symVal H (s + 1, A) + symVal H (s, B) := by
          rw [symVal, sval_add hd, sval_two_mul]; rfl
        have fin : ∀ e : List ℕ, ((∀ v ∈ vals, NzMod n v) →
            (NzMod n (symVal H (s, 2 * A + B)) ↔ K ∉ e)) →
            (SplitLine.dblAdd i j).val H vals = symVal H (s, 2 * A + B) ∧
            ((∀ v ∈ vals, NzMod n v) → ((SplitLine.dblAdd i j).Ok n H vals ↔ K ∉ e) ∧
              (K ∉ e → NzMod n (symVal H (s, 2 * A + B)))) := by
          intro e he
          refine ⟨by rw [SplitLine.val, h2, g2, hv], fun hz => ⟨?_, (he hz).2⟩⟩
          rw [SplitLine.Ok, h2, g2, ← he hz, DblAddOkZ, hv]
          exact ⟨fun h => h.2.2.2, fun h => ⟨h1, g1, addOkZ_of_lowerPlace _ _
            (ne_zero_of_nzMod_sval (hz _ h3)) (ne_zero_of_nzMod_sval (hz _ g3)) hs hl, h⟩⟩
        split at h
        · rename_i hs'
          cases h
          refine fin _ fun hz => ?_
          have : B ≠ 0 := ne_zero_of_nzMod_sval (hz _ g3)
          exact iff_of_true (nzMod_sval (H >>> s) (M := 2 * A + B) (by omega) hs') List.not_mem_nil
        · split at h
          · rename_i hs'
            obtain ⟨rfl, hs'⟩ := hs'
            cases h
            refine fin _ fun _ => ?_
            rw [hs', symVal, Nat.shiftRight_zero, sval_signBits hK hlt, NzMod,
              natCast_dvd_iff_of_odd hK (by omega)]
            simp
          · cases h
      · cases h
    · cases h

theorem lookBack_eq (rev : List (ℕ × ℕ)) : lookBack rev.length rev = (rev.reverse[·]?) := by
  funext i
  rw [lookBack]
  split
  · rw [List.getElem?_reverse ‹_›]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt ‹_›)]

theorem splitSyms_spec {n t K : ℕ} (hn : n % 2 = 1) (hK : K % 2 = 1) (hlt : K < 2 ^ t)
    (ht : 2 ^ t ≤ 3 * n) : ∀ (ls : List SplitLine) {rev rs : List (ℕ × ℕ)} {es : List ℕ},
      splitSyms n t rev.length rev ls = some (rs, es) →
      splitRun (signBits t K) (rev.reverse.map (symVal (signBits t K))) ls
        = rs.reverse.map (symVal (signBits t K)) ∧
      ((∀ v ∈ rev.reverse.map (symVal (signBits t K)), NzMod n v) →
        (SplitOk n (signBits t K) (rev.reverse.map (symVal (signBits t K))) ls ↔ K ∉ es))
  | [], rev, rs, es, h => by
    cases h; simp [splitRun, SplitOk]
  | l :: ls, rev, rs, es, h => by
    rw [splitSyms, lookBack_eq] at h
    split at h
    · cases h
    · rename_i r e hl
      split at h
      · cases h
      · rename_i rs' es' hls
        cases h
        obtain ⟨hv, hok⟩ := SplitLine.check_spec hn hK hlt ht hl
        obtain ⟨h1, h2⟩ := splitSyms_spec hn hK hlt ht ls (rev := r :: rev) hls
        rw [List.reverse_cons, List.map_append, List.map_singleton] at h1 h2
        rw [splitRun, SplitOk, hv]
        refine ⟨h1, fun hz => ?_⟩
        rw [(hok hz).1, List.mem_append, not_or]
        refine and_congr_right fun hk => h2 fun v hv => ?_
        rcases List.mem_append.1 hv with hv | hv
        · exact hz v hv
        · rw [List.mem_singleton.1 hv]; exact (hok hz).2 hk

/-- STATUS: The checker is sound and exact.  If it returns a list of scalars, then for every odd
`K < 2 ^ t` the last register of the schedule is `K`, and some line is exceptional modulo `n` exactly if `K`
is in the list. -/
theorem splitCheck_spec {n t K : ℕ} {prog : List SplitLine} {es : List ℕ}
    (h : splitCheck n t prog = some es) (hn : n % 2 = 1) (hK : K % 2 = 1) (hlt : K < 2 ^ t) :
    (splitRun (signBits t K) [] prog).getLast? = some (K : ℤ) ∧
      (SplitOk n (signBits t K) [] prog ↔ K ∉ es) := by
  rw [splitCheck] at h
  split at h
  · rename_i rs es' hs
    split at h
    · rename_i hc
      cases h
      obtain ⟨h1, h2⟩ := splitSyms_spec hn hK hlt hc.1 prog (rev := []) hs
      refine ⟨?_, h2 (by simp)⟩
      rw [List.reverse_nil, List.map_nil] at h1
      rw [h1, List.getLast?_map, List.getLast?_reverse, hc.2, Option.map_some, symVal, Nat.shiftRight_zero,
        sval_signBits hK hlt]
    · cases h
  · cases h

/-- STATUS: If `splitClean` accepts a list of lines, none of them is exceptional modulo the odd number `n`
for any odd `K < 2 ^ t`.  Applied to a schedule without its last line, this covers the exceptional scalars
too. -/
theorem splitClean_spec {n t K : ℕ} {ls : List SplitLine} (h : splitClean n t ls = true)
    (hn : n % 2 = 1) (hK : K % 2 = 1) (hlt : K < 2 ^ t) : SplitOk n (signBits t K) [] ls := by
  rw [splitClean] at h
  split at h
  · rename_i rs hs
    exact ((splitSyms_spec hn hK hlt (by simpa using h) ls (rev := []) hs).2 (by simp)).2 (by simp)
  · cases h

theorem splitRun_prefix (H : ℕ) : ∀ (ls : List SplitLine) (regs : List ℤ),
    ∃ t, splitRun H regs ls = regs ++ t
  | [], regs => ⟨[], by simp [splitRun]⟩
  | l :: ls, regs => by
    obtain ⟨t, e⟩ := splitRun_prefix H ls (regs ++ [l.val H regs])
    exact ⟨l.val H regs :: t, by rw [splitRun, e]; simp⟩

theorem SplitLine.Ok.append {n H : ℕ} {regs : List ℤ} {l : SplitLine} (h : l.Ok n H regs) (t : List ℤ) :
    l.Ok n H (regs ++ t) ∧ l.val H (regs ++ t) = l.val H regs := by
  cases l with
  | leaf s M => exact ⟨h, rfl⟩
  | dbl i =>
    simp only [SplitLine.Ok, SplitLine.val, List.getD_append _ _ _ _ h.1, List.length_append]
    exact ⟨⟨by have := h.1; omega, h.2⟩, trivial⟩
  | add i j =>
    simp only [SplitLine.Ok, SplitLine.val, List.getD_append _ _ _ _ h.1,
      List.getD_append _ _ _ _ h.2.1, List.length_append]
    exact ⟨⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩, trivial⟩
  | dblAdd i j =>
    simp only [SplitLine.Ok, SplitLine.val, List.getD_append _ _ _ _ h.1,
      List.getD_append _ _ _ _ h.2.1, List.length_append]
    exact ⟨⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩, trivial⟩

theorem SplitOk.line_aux {n H : ℕ} : ∀ (ls : List SplitLine) (regs : List ℤ), SplitOk n H regs ls →
    ∀ r (l : SplitLine), ls[r]? = some l → l.Ok n H (splitRun H regs ls) ∧
      (splitRun H regs ls).getD (regs.length + r) 0 = l.val H (splitRun H regs ls)
  | [], _, _, _, _, h => by simp at h
  | l₀ :: ls, regs, hok, 0, l, h => by
    obtain rfl : l₀ = l := by simpa using h
    obtain ⟨t, e⟩ := splitRun_prefix H ls (regs ++ [l₀.val H regs])
    rw [splitRun, e, List.append_assoc]
    obtain ⟨a, b⟩ := hok.1.append ([l₀.val H regs] ++ t)
    exact ⟨a, by rw [b]; simp⟩
  | l₀ :: ls, regs, hok, r + 1, l, h => by
    have := SplitOk.line_aux ls _ hok.2 r l (by simpa using h)
    rwa [List.length_append, List.length_singleton, add_assoc, add_comm 1 r] at this

/-- STATUS: In a schedule without exceptional lines, all additions are non-exceptional at once, as
statements about the final registers `R`, and register `r` is the sum.  This is what sums over a common
denominator need, which are right only if no pair of their level is exceptional. -/
theorem SplitOk.add_line {G : Type*} [AddCommGroup G] {P : G} {n H : ℕ} (hP : addOrderOf P = n)
    {prog : List SplitLine} (h : SplitOk n H [] prog) {r i j : ℕ} (hr : prog[r]? = some (.add i j)) :
    let R := splitRun H [] prog
    AddOk (R.getD i 0 • P) (R.getD j 0 • P) ∧ R.getD r 0 • P = R.getD i 0 • P + R.getD j 0 • P := by
  intro R
  obtain ⟨a, b⟩ := SplitOk.line_aux prog [] h r _ hr
  rw [List.length_nil, Nat.zero_add] at b
  exact ⟨(addOkZ_iff hP _ _).1 a.2.2, by rw [← add_smul]; exact congrArg (· • P) b⟩

/-- The value of a register that is a table entry. -/
theorem SplitOk.leaf_line {n H : ℕ} {prog : List SplitLine} (h : SplitOk n H [] prog) {r s M : ℕ}
    (hr : prog[r]? = some (.leaf s M)) : (splitRun H [] prog).getD r 0 = sval (H >>> s) M := by
  simpa [SplitLine.val] using (SplitOk.line_aux prog [] h r _ hr).2

section Impl
variable {G S : Type*} [AddCommGroup G]

/-- The state `st r` of register `r` comes from the line `l` by an operation that is right where it is not
exceptional.  The relation may depend on the register (signs, formats).  Sums over a denominator that is
common to several pairs need all these pairs at once: see `SplitOk.add_line` and `column_tree_ok`.  A
routine that does several lines in one piece is matched by a relation that describes its input at the
registers in between. -/
def SplitLine.Impl (Rep : ℕ → S → G → Prop) (st : ℕ → S) (H : ℕ) (P : G) (r : ℕ) : SplitLine → Prop
  | .leaf s M => Rep r (st r) (sval (H >>> s) M • P)
  | .dbl i => ∀ A, Rep i (st i) A → A ≠ 0 → Rep r (st r) (A + A)
  | .add i j => ∀ A B, Rep i (st i) A → Rep j (st j) B → AddOk A B → Rep r (st r) (A + B)
  | .dblAdd i j => ∀ A B, Rep i (st i) A → Rep j (st j) B → DblAddOk A B → Rep r (st r) (A + A + B)

theorem splitRun_rep {Rep : ℕ → S → G → Prop} {st : ℕ → S} {H n : ℕ} {P : G} (hP : addOrderOf P = n) :
    ∀ (ls : List SplitLine) (regs : List ℤ), SplitOk n H regs ls →
      (∀ k (l : SplitLine), ls[k]? = some l → l.Impl Rep st H P (regs.length + k)) →
      (∀ i < regs.length, Rep i (st i) (regs.getD i 0 • P)) →
      (splitRun H regs ls).length = regs.length + ls.length ∧
      ∀ i < regs.length + ls.length, Rep i (st i) ((splitRun H regs ls).getD i 0 • P)
  | [], regs, _, _, h => ⟨rfl, h⟩
  | l :: ls, regs, hok, himp, h => by
    have h0 := himp 0 l rfl
    have hnew : Rep regs.length (st regs.length) (l.val H regs • P) := by
      have hl := hok.1
      cases l with
      | leaf s M => exact h0
      | dbl i =>
        rw [SplitLine.val, two_mul, add_smul]
        exact h0 _ (h i hl.1) ((nzMod_iff hP _).1 hl.2)
      | add i j =>
        rw [SplitLine.val, add_smul]
        exact h0 _ _ (h i hl.1) (h j hl.2.1) ((addOkZ_iff hP _ _).1 hl.2.2)
      | dblAdd i j =>
        rw [SplitLine.val, add_smul, two_mul, add_smul]
        exact h0 _ _ (h i hl.1) (h j hl.2.1) ((dblAddOkZ_iff hP _ _).1 hl.2.2)
    have := splitRun_rep hP ls (regs ++ [l.val H regs]) hok.2
      (fun k l' hk => by
        have := himp (k + 1) l' (by simpa using hk)
        rwa [List.length_append, List.length_singleton, add_assoc, add_comm 1 k])
      (fun i hi => by
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [List.getD_append _ _ _ _ hi]; exact h i hi
        · simpa using hnew)
    rw [List.length_append, List.length_singleton, add_assoc, add_comm 1] at this
    exact this

/-- STATUS: An implementation that follows an accepted schedule, with operations that are right where they
are not exceptional, ends with `K P` in its last register, for every odd `K < 2 ^ t` outside the list of
exceptional scalars. -/
theorem splitCheck_rep {Rep : ℕ → S → G → Prop} {st : ℕ → S} {n t K : ℕ} {P : G}
    {prog : List SplitLine} {es : List ℕ} (hP : addOrderOf P = n) (hn : n % 2 = 1)
    (h : splitCheck n t prog = some es) (hK : K % 2 = 1) (hlt : K < 2 ^ t) (hes : K ∉ es)
    (himp : ∀ r (l : SplitLine), prog[r]? = some l → l.Impl Rep st (signBits t K) P r) :
    Rep (prog.length - 1) (st (prog.length - 1)) ((K : ℤ) • P) := by
  obtain ⟨h1, h2⟩ := splitCheck_spec h hn hK hlt
  obtain ⟨hlen, hrep⟩ := splitRun_rep (Rep := Rep) (st := st) hP prog [] (h2.2 hes)
    (by simpa using himp) (by simp)
  simp only [List.length_nil, Nat.zero_add] at hlen hrep
  rw [List.getLast?_eq_getElem?, hlen] at h1
  have hpos : prog.length - 1 < prog.length := by
    have := (List.getElem?_eq_some_iff.1 h1).1
    omega
  have := hrep _ hpos
  rwa [List.getD_eq_getElem?_getD, h1] at this

end Impl

/-- The entries of a column schedule in terms of digits: `g` neighbouring parts from height `2 ^ h` on. -/
theorem sval_leaf {L w : ℕ} (hw : w ≤ L) (t K s h g : ℕ) :
    sval (signBits t K >>> s) (2 ^ h * partsMask L w g)
      = 2 ^ h * partsVal (K + 2 ^ t) L (s + h) w g := by
  rw [sval_pow_mul, partsVal_eq_sval hw, ← Nat.shiftRight_add, signBits]

end NistP
