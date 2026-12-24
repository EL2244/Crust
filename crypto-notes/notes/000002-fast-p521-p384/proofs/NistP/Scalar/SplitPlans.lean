import NistP.Spec.Params
import NistP.Scalar.SplitThm
import NistP.Scalar.WindowSchemes

/-!
# Split schedules for P-384 and P-521

Each instance is checked by the kernel.  `splitCheck n t prog = some es` says (by `splitCheck_spec`) that
for every odd `K < 2 ^ t` the schedule on integers ends in `K` and has an exceptional line exactly for `K` in
`es`; `splitCheck_rep` carries this over to an implementation, for `K` outside `es`.

The table says for which lanes a schedule was made; it is a guide, not a theorem.

| schedule | meant for |
|---|---|
| `check384x4` | P-384, four IFMA lanes |
| `check384x8w4` | P-384, eight lanes without IFMA |
| `check384x8w2_fused` | P-384, four lanes without IFMA |
| `check384merged` | P-384, eight IFMA lanes |
| `check521x4` | P-521, four IFMA lanes, up to its last addition of `±(1 + 2 ^ 130 + 2 ^ 260 + 2 ^ 390) P` |
| `check521x8` | P-521, eight lanes with or without IFMA |
| `check521merged` | P-521, four lanes without IFMA, two or four IFMA lanes |
| `check521merged_full` | P-521, eight IFMA lanes |

The other schedules are for comparison.  "Fused" means `2 R + T` by way of `R + T`.
-/
set_option exponentiation.threshold 600

namespace NistP

/-! ## P-384: `K` is the odd one of `k` and `n - k`, with 384 digits `±1` -/

/-- The exceptional scalar of four parts of 96 bits with digits of four bits. -/
def bad384x4 : ℕ := params384.n - (6 + 6 * 2 ^ 96 + 30 * 2 ^ 192 + 30 * 2 ^ 288)

/-- The exceptional scalar of eight parts of 48 bits with digits of two bits. -/
def bad384x8w2 : ℕ :=
  0xfffffffffff9fffffffffff9fffffffffff9fffffffffff9c7634d81f4312ddf581a0db448b0a77aecea196accc52975

/-- The exceptional scalar of eight parts of 48 bits with digits of four bits. -/
def bad384x8w4 : ℕ :=
  0xffffffffffe1ffffffffffe1ffffffffffe1ffffffffffe1c7634d81f4292ddf581a0dac48b0a77aecf2196accc5296d

theorem bad384x4_eq : bad384x4 = splitBad params384.n 96 4 4 ∧ bad384x4 =
    0xffffffffffffffffffffffe1ffffffffffffffffffffffe1c7634d81f4372ddf581a0dac48b0a77aecec196accc5296d := by
  decide +kernel

theorem bad384x8w2_eq : bad384x8w2 = splitBad params384.n 48 2 8 := by decide +kernel

theorem bad384x8w4_eq : bad384x8w4 = splitBad params384.n 48 4 8 := by decide +kernel

/-- STATUS: P-384, four parts of 96 bits, 24 columns of four bits: one exceptional scalar besides `n`. -/
theorem check384x4 : splitCheck params384.n 384 (columnProg false (splitColumns 96 4 1 4))
    = some [params384.n, bad384x4] := by decide +kernel

/-- STATUS: P-384, eight parts of 48 bits, 12 columns of four bits: one exceptional scalar besides `n`. -/
theorem check384x8w4 : splitCheck params384.n 384 (columnProg false (splitColumns 48 4 1 8))
    = some [params384.n, bad384x8w4] := by decide +kernel

/-- STATUS: P-384, eight parts of 48 bits, 24 columns of two bits, a table entry for two neighbouring parts:
one exceptional scalar besides `n`. -/
theorem check384x8w2 : splitCheck params384.n 384 (columnProg false (splitColumns 48 2 2 4))
    = some [params384.n, bad384x8w2] := by decide +kernel

/-- STATUS: P-384, eight parts of 48 bits, 24 columns of two bits, with `4 A + C` made as `(2 A + C) + 2 A`: no
exceptional scalar but `n`. -/
theorem check384x8w2_fused : splitCheck params384.n 384 (columnProg true (splitColumns 48 2 2 4))
    = some [params384.n] := by decide +kernel

/-- STATUS: P-384, four parts of 96 bits with each `2 R + T` made by way of `R + T`: no exceptional scalar
but `n`. -/
theorem check384x4_fused : splitCheck params384.n 384 (columnProg true (splitColumns 96 4 1 4))
    = some [params384.n] := by decide +kernel

/-- STATUS: P-384, two parts of 192 bits, columns of four and of six bits: one exceptional scalar each besides
`n`, and it is below `n`. -/
theorem check384x2 :
    splitCheck params384.n 384 (columnProg false (splitColumns 192 4 1 2))
      = some [params384.n, params384.n - (6 + 30 * 2 ^ 192)] ∧
    splitCheck params384.n 384 (columnProg false (splitColumns 192 6 1 2))
      = some [params384.n, params384.n - (102 + 126 * 2 ^ 192)] := by decide +kernel

/-- Merged digits `32 a + b`, each the sum of two table entries, at the given shifts. -/
def mergedColumns (shifts : List ℕ) : List (ℕ × List ℕ) :=
  shifts.map fun s => (s, [span 0 5, span 5 5])

/-- STATUS: P-384, merged digits of ten bits with one window of four below the top one: the exceptional scalars
are `n` and `n + 1306`, neither of which is the odd one of `k` and `n - k` for `1 ≤ k < n`. -/
theorem check384merged : splitCheck params384.n 384 (columnProg false
      (mergedColumns [374] ++ (370, [span 0 4]) :: mergedColumns ((List.range 37).reverse.map (10 * ·))))
    = some [params384.n, params384.n + 1306] := by decide +kernel

/-- STATUS: A table entry for two parts: the sum of `2 ^ L d'` and `d`, both digits odd and below `2 ^ w`
in size, is not exceptional if `L ≥ 1` and `2 ^ L 2 ^ w + 2 ^ w ≤ n`. -/
theorem two_part_entry_ok {n L w : ℕ} (hL : 1 ≤ L) (h : 2 ^ L * 2 ^ w + 2 ^ w ≤ n) {d d' : ℤ}
    (hd : d % 2 = 1) (hd' : d' % 2 = 1) (b : |d| < 2 ^ w) (b' : |d'| < 2 ^ w) :
    AddOkZ n (2 ^ L * d') d := by
  refine addOkZ_even_odd hL hd' hd ?_
  have : ((2 ^ L * 2 ^ w + 2 ^ w : ℕ) : ℤ) ≤ n := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left b'.le (by positivity : (0 : ℤ) ≤ 2 ^ L)
  push_cast at *; linarith

/-! ## P-521: `K ||| 1 < 2 ^ 520`, with 520 digits `±1`; everything stays below `n` -/

/-- STATUS: P-521, four parts of 130 bits, 26 columns of five bits: no odd `K < 2 ^ 520` is exceptional. -/
theorem check521x4 : splitCheck params521.n 520 (columnProg false (splitColumns 130 5 1 4))
    = some [] := by decide +kernel

/-- STATUS: P-521, eight parts of 64 bits, 16 columns of four bits, after two more digits of the top part: no
odd `K < 2 ^ 520` is exceptional. -/
theorem check521x8 : splitCheck params521.n 520 (columnProg false
      ((68, [span 448 4]) :: (64, [span 448 4]) :: splitColumns 64 4 1 8)) = some [] := by
  decide +kernel

/-- STATUS: P-521, 52 merged digits of ten bits: no odd `K < 2 ^ 520` is exceptional. -/
theorem check521merged : splitCheck params521.n 520 (columnProg false
      (mergedColumns ((List.range 52).reverse.map (10 * ·)))) = some [] := by decide +kernel

/-- STATUS: P-521 with an odd `K < 2 ^ 521` (521 digits, the top one `+1`) and 52 merged digits of ten
bits: the exceptional scalars are `n` and `n - 18`.  (So `n + 18`, which is below `2 ^ 521`, can stand for
`-(n - 18)`.) -/
theorem check521merged_full : splitCheck params521.n 521 (columnProg false
      ((520, [1]) :: mergedColumns ((List.range 52).reverse.map (10 * ·))))
    = some [params521.n, params521.n - 18] := by decide +kernel

/-- STATUS: In the schedules of `check384x4`, `check384x8w4` and `check384x8w2`, only the last line
can be exceptional: all table entries, column sums, doublings and earlier additions are not, for every odd
`K < 2 ^ 384` (by `splitClean_spec`). -/
theorem clean384 :
    splitClean params384.n 384 (columnProg false (splitColumns 96 4 1 4)).dropLast = true ∧
    splitClean params384.n 384 (columnProg false (splitColumns 48 4 1 8)).dropLast = true ∧
    splitClean params384.n 384 (columnProg false (splitColumns 48 2 2 4)).dropLast = true := by
  decide +kernel

/-- The last line is needed for the exception: the whole schedule is not clean. -/
example : splitClean params384.n 384 (columnProg false (splitColumns 96 4 1 4)) = false := by
  decide +kernel

/-! ## From `k` to `k P`

The statements `split_mul*` are about Horner's rule over the columns; the sums inside the columns are covered by
`column_tree_ok` (with `fit384`) and by `clean384`.  `SplitMul`
follows the whole schedules that the table above names. -/

section
variable {G : Type*} [AddCommGroup G] {P : G}

/-- STATUS: A split multiplication with the selection at the end, for `1 ≤ k < n` under conditions on sizes.
With `K` the odd one of `k` and `n - k`: the chain from the top column up to the last addition is not
exceptional; the last step adds the lowest column, or
doubles if `K` is the exceptional scalar; and `±K P = k P`. -/
theorem split_mul {n k L w c m : ℕ} (hP : addOrderOf P = n) (hn : n % 2 = 1) (hL : L = w * (c + 2))
    (hw : 1 ≤ w) (hm : 1 ≤ m) (hnt : n < 2 ^ (L * m)) (ht : 2 ^ (L * m) ≤ 3 * n)
    (hfit : partsMask L (L - w) m < n) (hk0 : 1 ≤ k) (hk : k < n) :
    let K := (makeOdd n k).1
    let X := K + 2 ^ (L * m)
    let top := partsVal X L (w * (c + 1)) w m
    let ops := (columnOps X L w m (c + 1)).dropLast
    let A := ops.foldl Op.val top • P
    let T := partsVal X L 0 w m • P
    ChainOk n top ops ∧ A ≠ 0 ∧ T ≠ 0 ∧
      (if K = splitBad n L w m then A + A = (K : ℤ) • P ∧ T + T = (K : ℤ) • P
        else AddOk A T ∧ A + T = (K : ℤ) • P) ∧
      sgn (makeOdd n k).2 • (K : ℤ) • P = (k : ℤ) • P := by
  intro K X top ops A T
  obtain ⟨h1, h2, h3, h4⟩ := makeOdd_spec hn hk
  obtain ⟨c1, c2, -⟩ := columnOps_dropLast_ok hn hL hw hm hfit X
  have hw2 : w + w ≤ L := by rw [hL]; nlinarith
  have := column_last_select hP hn (show w + (L - w) = L by omega) hw (by omega) hm h1
    (lt_of_le_of_lt h2 hnt) hnt ht (by rwa [max_eq_right (by omega)]) (fun e => by
      have := h3.1 e; omega)
  have eA : A = (2 ^ w * partsVal X L w (L - w) m) • P := congrArg (· • P) c2
  rw [eA]
  exact ⟨c1, this.1, this.2.1, this.2.2, by rw [smul_smul]; exact zsmul_congr hP h4⟩

/-- STATUS: P-384 in four parts of 96 bits with columns of four bits, for `1 ≤ k < n`: `split_mul` applies, and
the exceptional scalar is `n - (6 + 6 * 2 ^ 96 + 30 * 2 ^ 192 + 30 * 2 ^ 288)`. -/
theorem split_mul_384x4 {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 1 ≤ k)
    (hk : k < params384.n) :
    let K := (makeOdd params384.n k).1
    let X := K + 2 ^ 384
    let top := partsVal X 96 92 4 4
    let ops := (columnOps X 96 4 4 23).dropLast
    let A := ops.foldl Op.val top • P
    let T := partsVal X 96 0 4 4 • P
    ChainOk params384.n top ops ∧ A ≠ 0 ∧ T ≠ 0 ∧
      (if K = bad384x4 then A + A = (K : ℤ) • P ∧ T + T = (K : ℤ) • P
        else AddOk A T ∧ A + T = (K : ℤ) • P) ∧
      sgn (makeOdd params384.n k).2 • (K : ℤ) • P = (k : ℤ) • P := by
  rw [bad384x4_eq.1]
  exact split_mul (L := 96) (w := 4) (c := 22) (m := 4) hP (by decide +kernel) rfl (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk0 hk

/-- STATUS: The side conditions of `split_mul`, of `column_tree_ok` and of `columnOpsFused_ok` hold for P-384 in
eight parts of 48 bits, with columns of two and of four bits, and in four parts of 96 bits. -/
theorem fit384 :
    params384.n < 2 ^ (48 * 8) ∧ 2 ^ (48 * 8) ≤ 3 * params384.n ∧
    partsMask 48 (48 - 2) 8 < params384.n ∧ partsMask 48 (48 - 4) 8 < params384.n ∧
    partsMask 96 (96 - 4) 4 < params384.n ∧
    2 ^ (2 - 1) * partsMask 48 (48 - 2) 8 + partsMask 48 2 8 < params384.n ∧
    2 ^ (4 - 1) * partsMask 48 (48 - 4) 8 + partsMask 48 4 8 < params384.n ∧
    2 ^ (4 - 1) * partsMask 96 (96 - 4) 4 + partsMask 96 4 4 < params384.n ∧
    partsMask 48 2 8 < params384.n ∧ partsMask 48 4 8 < params384.n ∧
    partsMask 96 4 4 < params384.n := by decide +kernel

/-- STATUS: A split multiplication with columns of width `w ≥ 2` and `2 R + T` made by way of `R + T`
needs no selection: under conditions on sizes, for `1 ≤ k < n` no step of Horner's rule is exceptional,
the chain ends in `K`, and `±K P = k P`. -/
theorem split_mul_fused {n k L w c m : ℕ} (hP : addOrderOf P = n) (hn : n % 2 = 1)
    (hL : L = w * (c + 1)) (hw : 2 ≤ w) (hm : 1 ≤ m) (hnt : n < 2 ^ (L * m))
    (ht : 2 ^ (L * m) ≤ 3 * n) (hfit : 2 ^ (w - 1) * partsMask L (L - w) m + partsMask L w m < n)
    (hk0 : 1 ≤ k) (hk : k < n) :
    let K := (makeOdd n k).1
    let X := K + 2 ^ (L * m)
    ChainOk n (partsVal X L (w * c) w m) (columnOpsFused X L w m c) ∧
      (columnOpsFused X L w m c).foldl Op.val (partsVal X L (w * c) w m) = K ∧
      sgn (makeOdd n k).2 • (K : ℤ) • P = (k : ℤ) • P := by
  intro K X
  obtain ⟨h1, h2, h3, h4⟩ := makeOdd_spec hn hk
  have := columnOpsFused_ok hn hL hw hm h1 (lt_of_le_of_lt h2 hnt) ht hfit (fun e => by
    have := h3.1 e; omega)
  exact ⟨this.1, this.2, by rw [smul_smul]; exact zsmul_congr hP h4⟩

/-- STATUS: P-384 in eight parts of 48 bits with columns of four bits, for `1 ≤ k < n`, with the selection
of the doubling for the one exceptional scalar. -/
theorem split_mul_384x8w4 {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 1 ≤ k) (hk : k < params384.n) :
    let K := (makeOdd params384.n k).1
    let X := K + 2 ^ 384
    let top := partsVal X 48 44 4 8
    let ops := (columnOps X 48 4 8 11).dropLast
    let A := ops.foldl Op.val top • P
    let T := partsVal X 48 0 4 8 • P
    ChainOk params384.n top ops ∧ A ≠ 0 ∧ T ≠ 0 ∧
      (if K = bad384x8w4 then A + A = (K : ℤ) • P ∧ T + T = (K : ℤ) • P
        else AddOk A T ∧ A + T = (K : ℤ) • P) ∧
      sgn (makeOdd params384.n k).2 • (K : ℤ) • P = (k : ℤ) • P := by
  rw [bad384x8w4_eq]
  exact split_mul (L := 48) (w := 4) (c := 10) (m := 8) hP (by decide +kernel) rfl (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk0 hk

/-- STATUS: P-384 in eight parts of 48 bits with columns of two bits, for `1 ≤ k < n`, with the selection
of the doubling for the one exceptional scalar. -/
theorem split_mul_384x8w2 {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 1 ≤ k) (hk : k < params384.n) :
    let K := (makeOdd params384.n k).1
    let X := K + 2 ^ 384
    let top := partsVal X 48 46 2 8
    let ops := (columnOps X 48 2 8 23).dropLast
    let A := ops.foldl Op.val top • P
    let T := partsVal X 48 0 2 8 • P
    ChainOk params384.n top ops ∧ A ≠ 0 ∧ T ≠ 0 ∧
      (if K = bad384x8w2 then A + A = (K : ℤ) • P ∧ T + T = (K : ℤ) • P
        else AddOk A T ∧ A + T = (K : ℤ) • P) ∧
      sgn (makeOdd params384.n k).2 • (K : ℤ) • P = (k : ℤ) • P := by
  rw [bad384x8w2_eq]
  exact split_mul (L := 48) (w := 2) (c := 22) (m := 8) hP (by decide +kernel) rfl (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk0 hk

/-- STATUS: P-384 in eight parts of 48 bits with columns of two bits and `4 A + C` made as `(2 A + C) + 2 A`: no
step of Horner's rule is exceptional for `1 ≤ k < n`, and the chain ends at `K` with `±K P = k P`. -/
theorem split_mul_384x8w2_fused {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 1 ≤ k)
    (hk : k < params384.n) :
    let K := (makeOdd params384.n k).1
    let X := K + 2 ^ 384
    ChainOk params384.n (partsVal X 48 46 2 8) (columnOpsFused X 48 2 8 23) ∧
      (columnOpsFused X 48 2 8 23).foldl Op.val (partsVal X 48 46 2 8) = K ∧
      sgn (makeOdd params384.n k).2 • (K : ℤ) • P = (k : ℤ) • P :=
  split_mul_fused (L := 48) (w := 2) (c := 23) (m := 8) hP (by decide +kernel) rfl (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk0 hk

/-- STATUS: The method with the short scalar for any schedule that the checker accepts without
exceptions.  For `1 ≤ k < n` and `K` the one of `k`, `n - k` below `2 ^ t`: no line is exceptional for
`K ||| 1`, an implementation that follows the schedule from right table entries ends at `(K ||| 1) P`,
the subtraction of `P` is not exceptional where `K` is even, and the selected result is `k P` up to the
known sign. -/
theorem short_schedule_mul {S : Type*} {Rep : ℕ → S → G → Prop} {st : ℕ → S} {n t k : ℕ}
    {prog : List SplitLine} (hP : addOrderOf P = n) (hn : n % 2 = 1) (ht : 1 ≤ t)
    (h1 : n < 2 ^ (t + 1)) (h2 : 2 ^ t + 2 ≤ n) (h : splitCheck n t prog = some []) (hk0 : 0 < k)
    (hk : k < n) :
    let K := (makeShort t n k).1
    SplitOk n (signBits t (K ||| 1)) [] prog ∧
      ((∀ r (l : SplitLine), prog[r]? = some l → l.Impl Rep st (signBits t (K ||| 1)) P r) →
        Rep (prog.length - 1) (st (prog.length - 1)) (((K ||| 1 : ℕ) : ℤ) • P)) ∧
      (K % 2 = 0 → AddOk (((K ||| 1 : ℕ) : ℤ) • P) (-P)) ∧
      sgn (makeShort t n k).2 •
        (if K % 2 = 1 then ((K ||| 1 : ℕ) : ℤ) • P else ((K ||| 1 : ℕ) : ℤ) • P + -P) = k • P := by
  intro K
  obtain ⟨s, hlt⟩ := safe_makeShort (w := 0) ht h1 (by simpa using h2) hk
  exact ⟨(splitCheck_spec h hn s.odd hlt).2.2 (by simp),
    splitCheck_rep hP hn h s.odd hlt (by simp), short_select hP h1 h2 hk0 hk⟩

/-- The side conditions of `short_schedule_mul` hold for P-521 with `t = 520`. -/
theorem short_fit521 : params521.n % 2 = 1 ∧ params521.n < 2 ^ (520 + 1) ∧ 2 ^ 520 + 2 ≤ params521.n := by
  decide +kernel

/-- In these schedules for P-384 the exceptional scalar cannot be replaced by `2 n - K`, as it can with
one part: that number has more than 384 bits. -/
theorem avoid_too_long : 2 ^ 384 ≤ 2 * params384.n - bad384x4 ∧
    2 ^ 384 ≤ 2 * params384.n - bad384x8w2 ∧ 2 ^ 384 ≤ 2 * params384.n - bad384x8w4 := by
  decide +kernel

/-- STATUS: Split multiplication of a short scalar.  If `n` is odd and `2 ^ (L m) ≤ n`, no step of
Horner's rule over the columns of `K ||| 1` is exceptional, for any `K < 2 ^ (L m)`. -/
theorem split_short {n K L w c m : ℕ} (hn : n % 2 = 1) (hL : L = w * (c + 1)) (hw : 1 ≤ w)
    (hm : 1 ≤ m) (hlt : K < 2 ^ (L * m)) (ht : 2 ^ (L * m) ≤ n) :
    let X := (K ||| 1) + 2 ^ (L * m)
    ChainOk n (partsVal X L (w * c) w m) (columnOps X L w m c) ∧
      (columnOps X L w m c).foldl Op.val (partsVal X L (w * c) w m) = (K ||| 1 : ℕ) := by
  have hwL : w ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hK : (K ||| 1) % 2 = 1 := by rw [or_one_eq]; omega
  have hlt' : K ||| 1 < 2 ^ (L * m) :=
    Nat.or_lt_two_pow hlt (Nat.one_lt_two_pow (Nat.mul_pos (by omega) hm).ne')
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have e : L = w := by simpa using hL
    subst e
    exact ⟨trivial, partsVal_all hK hlt'⟩
  refine columnOps_ok hn hL hw hm hK hlt' (by omega)
    (lt_of_lt_of_le (partsMask_lt (by omega) m) ht) (by omega) fun e => ?_
  have h2 : 2 * partsMask L w m < 2 ^ (L * m) :=
    two_mul_partsMask_lt (r := w * c) (by rw [hL, Nat.mul_succ, add_comm]) (Nat.mul_pos hw hc)
  have := Nat.xor_lt_two_pow hlt' h2
  rw [e, splitBad, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  omega

end

/-! ## Wrong schedules are refused -/

/-- The same bit positions twice. -/
example : splitCheck params384.n 384 [.leaf 0 (2 ^ 383 - 1), .leaf 0 (2 ^ 383 - 1), .add 0 1] = none := by
  decide +kernel

/-- A column is left out. -/
example : splitCheck params384.n 384 (columnProg false (splitColumns 96 4 1 4).tail) = none := by
  decide +kernel

/-- One doubling too many between two columns. -/
example : splitCheck params384.n 384 (columnProg false
    ((splitColumns 96 4 1 4).map fun c => (if c.1 = 92 then 93 else c.1, c.2))) = none := by
  decide +kernel

/-- Fused steps with digits of one bit: `R` and `T` can be equal. -/
example : splitCheck 1009 10 (columnProg true (splitColumns 10 1 1 1)) = none := by decide +kernel

/-- An early join whose size is not below `n` is not accepted. -/
example : splitCheck params384.n 384
    [.leaf 0 (span 383 1), .leaf 0 (span 1 382), .add 0 1, .leaf 0 1, .add 2 3] = none := by
  decide +kernel

end NistP
