import NistP.Scalar.SplitPlans

/-!
# More loop theorems, one round for each window or column

The loops whose rounds end with `2 R + T` made by way of `R + T` ("fused"), the loop over the columns of a
split scalar, and the windows of the routines that do eight scalar multiplications at once.  As in `window_loop`,
the states are counted down to `0` and the relation between states and points may depend on the round.

As a guide, not a theorem, `p384Columns_fused_loop` is the loop of P-384
in four lanes without IFMA, and `split_loop` that in four IFMA lanes and in eight lanes without IFMA.  Eight at once take
`p384FiveHigh_loop` on P-384 (IFMA lanes) and, on P-521, `p521Short_loop_width`
with `w = 6, m = 86` (four lanes without IFMA) and `w = 10, m = 51` (IFMA lanes).
-/
set_option exponentiation.threshold 600

namespace NistP
variable {G S : Type*} [AddCommGroup G] {P : G} {n : ℕ}

/-! ## Fused rounds -/

/-- STATUS: Loop theorem for rounds of `w i - 1` doublings (`w i ≥ 1`) and one step `2 R + T` made by way of
`R + T`.  Let the points `acc i` obey `acc i = 2 ^ (w i) acc (i + 1) + ent i` with none of these steps
exceptional.  If the loop starts at `acc m` and its body is right on non-exceptional input, the last state represents
`acc 0`. -/
theorem window_loop_fused (Rep : ℕ → S → G → Prop) (st : ℕ → S) (acc ent : ℕ → G) (w : ℕ → ℕ) (m : ℕ)
    (hacc : ∀ i < m, acc i = 2 ^ w i • acc (i + 1) + ent i)
    (hdbl : ∀ i < m, ∀ j < w i, 2 ^ j • acc (i + 1) ≠ 0)
    (hadd : ∀ i < m, DblAddOk (2 ^ (w i - 1) • acc (i + 1)) (ent i))
    (body : ∀ i < m, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j < w i, 2 ^ j • A ≠ 0) →
      DblAddOk (2 ^ (w i - 1) • A) (ent i) → Rep i (st i) (2 ^ w i • A + ent i))
    (start : Rep m (st m) (acc m)) : Rep 0 (st 0) (acc 0) := by
  induction m with
  | zero => exact start
  | succ m ih =>
    have hm := Nat.lt_succ_self m
    exact ih (fun i h => hacc i (h.trans hm)) (fun i h => hdbl i (h.trans hm))
      (fun i h => hadd i (h.trans hm)) (fun i h => body i (h.trans hm))
      (hacc m hm ▸ body m hm _ start (hdbl m hm) (hadd m hm))

/-- STATUS: Loop theorem for fused windows of one width `w ≥ 2`, for odd `n` and every odd `K ≠ n` with
`K / 2 + 2 ^ (w + 1) < n`.  If the first of the states represents the value of the digits above the `m`
windows, times `P`, and the body takes a state for `A` to a state for `2 ^ w A + d P` whenever the doublings
are of finite points and the fused step is not exceptional, the last state represents `K P`. -/
theorem fused_loop {w K : ℕ} (hP : addOrderOf P = n) (hn : n % 2 = 1) (hodd : K % 2 = 1) (hKn : K ≠ n)
    (hw : 2 ≤ w) (h : K >>> 1 + 2 ^ (w + 1) < n) (Rep : ℕ → S → G → Prop) (st : ℕ → S) (m : ℕ)
    (body : ∀ i < m, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j < w, 2 ^ j • A ≠ 0) →
      DblAddOk (2 ^ (w - 1) • A) (oddDigit K (w * i) w • P) →
      Rep i (st i) (2 ^ w • A + oddDigit K (w * i) w • P))
    (start : Rep m (st m) ((oddPrefix K (w * m) : ℤ) • P)) : Rep 0 (st 0) ((K : ℤ) • P) := by
  have hwin : ∀ i, NzMod n (oddPrefix K (w * i + w)) ∧
      DblAddOkZ n (2 ^ (w - 1) * oddPrefix K (w * i + w)) (oddDigit K (w * i) w) := by
    intro i
    cases i with
    | zero =>
      have h3 : K < 3 * n := by
        have := lt_of_le_of_lt (Nat.le_add_right _ _) h
        rw [Nat.shiftRight_eq_div_pow] at this; omega
      obtain ⟨a, -, c⟩ := fused_last hodd hw le_rfl h h3
      simpa using And.intro a (c.2 hKn)
    | succ i =>
      refine fused_small hw le_rfl (lt_of_le_of_lt (Nat.add_le_add_right ?_ _) h)
      simp only [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ]; omega))
        (by positivity)
  have := window_loop_fused Rep st (fun i => (oddPrefix K (w * i) : ℤ) • P)
    (fun i => oddDigit K (w * i) w • P) (fun _ => w) m
    (fun i _ => by rw [two_pow_nsmul_zsmul, ← add_smul, Nat.mul_succ, ← oddPrefix_step])
    (fun i _ j _ => by
      rw [two_pow_nsmul_zsmul, ← nzMod_iff hP, Nat.mul_succ]; exact (hwin i).1.two_pow_mul hn j)
    (fun i _ => by rw [two_pow_nsmul_zsmul, ← dblAddOkZ_iff hP, Nat.mul_succ]; exact (hwin i).2)
    body start
  simpa [oddPrefix_zero hodd] using this

/-- STATUS: On a curve of prime order (P-384, P-521), with `m` fused windows of any width `w` from 2 to 250
below a top digit under `2 ^ w`, and `K` the odd one of `k` and `n - k`, no scalar needs special treatment:
if the loop starts at the top digit times `P` and each round is right on non-exceptional input, the last
state represents `K P`, and `±K P = k P`, for every finite `P` and `1 ≤ k ≤ n - 1`. -/
theorem Curve.fused_loop (C : Curve) {P : C.Point} (hP : P ≠ 0) {k w m : ℕ} (h0 : 0 < k) (hk : k < C.n)
    (hw : 2 ≤ w) (hw' : w ≤ 250) (hm : C.bits ≤ w * m + w) (Rep : ℕ → S → C.Point → Prop) (st : ℕ → S) :
    let x := makeOdd C.n k
    (∀ i < m, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j < w, 2 ^ j • A ≠ 0) →
      DblAddOk (2 ^ (w - 1) • A) (oddDigit x.1 (w * i) w • P) →
      Rep i (st i) (2 ^ w • A + oddDigit x.1 (w * i) w • P)) →
    Rep m (st m) ((oddPrefix x.1 (w * m) : ℤ) • P) →
    Rep 0 (st 0) ((x.1 : ℤ) • P) ∧ oddPrefix x.1 (w * m) < 2 ^ w ∧ sgn x.2 • (x.1 : ℤ) • P = k • P := by
  intro x body start
  have h1 : 2 ^ (w + 3) ≤ 2 ^ (C.bits - 1) :=
    Nat.pow_le_pow_right (by omega) (by have := C.bits_large; omega)
  have h2 := C.n_lower
  have h3 : 2 ^ (w + 3) = 4 * 2 ^ (w + 1) := by ring
  have h4 : 0 < 2 ^ (w + 1) := by positivity
  have hn : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨a, b, c, d⟩ := makeOdd_spec hn hk
  refine ⟨NistP.fused_loop (C.addOrderOf_eq hP) hn a (fun e => by have := c.1 e; omega) hw ?_ Rep st m body
    start, oddPrefix_lt (by omega) ((b.trans_lt (C.n_lt_p.trans C.p_upper)).trans_le
      (Nat.pow_le_pow_right two_pos hm)), smul_of_choice (C.addOrderOf_eq hP) d⟩
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-! ## Columns of a run-time comb -/

section Columns
variable {X L w m : ℕ}

/-- STATUS: Loop theorem for Horner's rule over the columns of a run-time comb, with fused rounds: if the
chain on integers from `a` meets no exception, the loop starts at `a P` and each round is right on
non-exceptional input, the last state represents the chain's value times `P`. -/
theorem columnOpsFused_loop (hP : addOrderOf P = n) (hn : n % 2 = 1) (hw : 1 ≤ w)
    (Rep : ℕ → S → G → Prop) (st : ℕ → S) : ∀ (c : ℕ) (a : ℤ), ChainOk n a (columnOpsFused X L w m c) →
      (∀ i < c, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j : ℕ, 2 ^ j • A ≠ 0) →
        DblAddOk (2 ^ (w - 1) • A) (partsVal X L (w * i) w m • P) →
        Rep i (st i) (2 ^ w • A + partsVal X L (w * i) w m • P)) →
      Rep c (st c) (a • P) → Rep 0 (st 0) ((columnOpsFused X L w m c).foldl Op.val a • P)
  | 0, _, _, _, h => h
  | c + 1, a, hok, body, h => by
    rw [columnOpsFused, chainOk_append, foldl_replicate_dbl] at hok
    rw [columnOpsFused, List.foldl_append, foldl_replicate_dbl, List.foldl_cons]
    have ha : NzMod n a := fun hd => hok.2.1.1.1 (hd.mul_left _)
    refine columnOpsFused_loop hP hn hw Rep st c _ hok.2.2 (fun i hi => body i (by omega)) ?_
    have := body c (by omega) _ h
      (fun j => by rw [two_pow_nsmul_zsmul, ← nzMod_iff hP]; exact ha.two_pow_mul hn j)
      (by rw [two_pow_nsmul_zsmul, ← dblAddOkZ_iff hP]; exact hok.2.1)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
    rwa [two_pow_nsmul_zsmul, ← add_smul, pow_succ', mul_assoc] at this

/-- STATUS: Loop theorem for Horner's rule over the columns of a run-time comb, all rounds but the lowest: if the
chain on integers from `a` meets no exception before its last addition, the loop starts at `a P` and the
rounds `c, .., 1` are right on non-exceptional input, state `1` represents a point `A` with `2 ^ w A` the
accumulator before that addition. -/
theorem columnOps_loop (hP : addOrderOf P = n) (hn : n % 2 = 1) (Rep : ℕ → S → G → Prop) (st : ℕ → S) :
    ∀ (c : ℕ) (a : ℤ), ChainOk n a (columnOps X L w m (c + 1)).dropLast →
      (∀ i, 1 ≤ i → i ≤ c → ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j : ℕ, 2 ^ j • A ≠ 0) →
        AddOk (2 ^ w • A) (partsVal X L (w * i) w m • P) →
        Rep i (st i) (2 ^ w • A + partsVal X L (w * i) w m • P)) →
      Rep (c + 1) (st (c + 1)) (a • P) →
      ∃ A, Rep 1 (st 1) A ∧ 2 ^ w • A = (columnOps X L w m (c + 1)).dropLast.foldl Op.val a • P
  | 0, a, _, _, h => ⟨_, h, by
    rw [columnOps, columnOps, List.dropLast_concat, foldl_replicate_dbl, two_pow_nsmul_zsmul]⟩
  | c + 1, a, hok, body, h => by
    have hne : columnOps X L w m (c + 1) ≠ [] := by simp [columnOps]
    rw [columnOps, List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil hne] at hok ⊢
    rw [chainOk_append, foldl_replicate_dbl] at hok
    rw [List.foldl_append, foldl_replicate_dbl, List.foldl_cons]
    have ha : NzMod n a := fun hd => hok.2.1.1 (hd.mul_left _)
    refine columnOps_loop hP hn Rep st c _ hok.2.2 (fun i h1 hi => body i h1 (by omega)) ?_
    have := body (c + 1) (by omega) le_rfl _ h
      (fun j => by rw [two_pow_nsmul_zsmul, ← nzMod_iff hP]; exact ha.two_pow_mul hn j)
      (by rw [two_pow_nsmul_zsmul, ← addOkZ_iff hP]; exact hok.2.1)
    rwa [two_pow_nsmul_zsmul, ← add_smul] at this

/-- STATUS: A split multiplication as a loop over given columns, for `1 ≤ k < n` under the conditions on sizes
of `split_mul` and `K` the odd one of `k` and `n - k`.  If the loop starts at the top column and all rounds
but the lowest are right on non-exceptional input, state `1` represents a point `A` such that `2 ^ w A` plus
the lowest column, or twice that column for the one exceptional scalar, is `K P`; and `±K P = k P`. -/
theorem split_loop {k c : ℕ} (hP : addOrderOf P = n) (hn : n % 2 = 1) (hL : L = w * (c + 2))
    (hw : 1 ≤ w) (hm : 1 ≤ m) (hnt : n < 2 ^ (L * m)) (ht : 2 ^ (L * m) ≤ 3 * n)
    (hfit : partsMask L (L - w) m < n) (hk0 : 1 ≤ k) (hk : k < n) (Rep : ℕ → S → G → Prop) (st : ℕ → S) :
    let K := (makeOdd n k).1
    let col := fun i => partsVal (K + 2 ^ (L * m)) L (w * i) w m • P
    (∀ i, 1 ≤ i → i ≤ c → ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j : ℕ, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ w • A) (col i) → Rep i (st i) (2 ^ w • A + col i)) →
    Rep (c + 1) (st (c + 1)) (col (c + 1)) →
    (∃ A, Rep 1 (st 1) A ∧ 2 ^ w • A ≠ 0 ∧ col 0 ≠ 0 ∧
      if K = splitBad n L w m then col 0 + col 0 = (K : ℤ) • P
      else AddOk (2 ^ w • A) (col 0) ∧ 2 ^ w • A + col 0 = (K : ℤ) • P) ∧
    sgn (makeOdd n k).2 • (K : ℤ) • P = (k : ℤ) • P := by
  intro K col body start
  obtain ⟨a, b, c', d, e⟩ := split_mul hP hn hL hw hm hnt ht hfit hk0 hk
  obtain ⟨A, h1, h2⟩ := columnOps_loop hP hn Rep st c _ a body start
  refine ⟨⟨A, h1, h2 ▸ b, c', ?_⟩, e⟩
  rw [h2]
  split
  · rw [ite_eq_left ‹_›] at d; exact d.2
  · rw [ite_eq_right ‹_›] at d; exact d

/-- The conditions hold for P-384 in four parts of 96 bits and in eight of 48, with columns of four bits. -/
example : ∀ x ∈ [(96, 22, 4), (48, 10, 8)], x.1 = 4 * (x.2.1 + 2) ∧ params384.n < 2 ^ (x.1 * x.2.2) ∧
    2 ^ (x.1 * x.2.2) ≤ 3 * params384.n ∧ partsMask x.1 (x.1 - 4) x.2.2 < params384.n := by decide +kernel

end Columns

/-- STATUS: P-384 in eight parts of 48 bits with columns of two bits, a loop of 23 rounds
`(2 A + C) + 2 A` over given columns `C`: if it starts at the top column and each round is right on
non-exceptional input, the last state represents `K P`, and `±K P = k P`, for every finite `P` and
`1 ≤ k ≤ n - 1`.

Remark: `p384x8w2_schedule` includes the sums of the columns. -/
theorem p384Columns_fused_loop {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    (Rep : ℕ → S → P384.Point → Prop) (st : ℕ → S) :
    let x := makeOdd P384.n k
    let col := fun i => partsVal (x.1 + 2 ^ 384) 48 (2 * i) 2 8 • P
    (∀ i < 23, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j : ℕ, 2 ^ j • A ≠ 0) →
      DblAddOk (2 • A) (col i) → Rep i (st i) (4 • A + col i)) →
    Rep 23 (st 23) (col 23) → Rep 0 (st 0) ((x.1 : ℤ) • P) ∧ sgn x.2 • (x.1 : ℤ) • P = k • P := by
  intro x col body start
  have ho := P384.addOrderOf_eq hP
  obtain ⟨a, b, c⟩ := split_mul_384x8w2_fused ho h0 hk
  have := columnOpsFused_loop (X := x.1 + 2 ^ 384) (L := 48) (w := 2) (m := 8) ho (by decide +kernel)
    (by decide) Rep st 23 _ a body start
  exact ⟨b ▸ this, c.trans (natCast_zsmul ..)⟩

/-! ## The windows of eight multiplications at once -/

/-- STATUS: P-384, a loop of 76 rounds of five doublings and one addition, for the odd one `K` of `n + k` and
`2 n - k`: if it starts at the top digit times `P` and each round is right on non-exceptional input, the
last state represents `K P`, and `±K P = k P`, for every finite `P` and `1 ≤ k ≤ n - 1`.

Remark: the last doubling and the addition must be two steps here; see `fused_fails_near_2n`. -/
theorem p384FiveHigh_loop {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    (Rep : ℕ → S → P384.Point → Prop) (st : ℕ → S) :
    let x := makeOddHigh P384.n k
    (∀ i < 76, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ 5, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ 5 • A) (oddDigit x.1 (5 * i) 5 • P) →
      Rep i (st i) (2 ^ 5 • A + oddDigit x.1 (5 * i) 5 • P)) →
    Rep 76 (st 76) ((oddPrefix x.1 (5 * 76) : ℤ) • P) →
    Rep 0 (st 0) ((x.1 : ℤ) • P) ∧ oddPrefix x.1 (5 * 76) < 32 ∧ sgn x.2 • (x.1 : ℤ) • P = k • P :=
  fun body start =>
  ⟨(p384FiveHigh.safe k h0 hk).loop (P384.addOrderOf_eq hP) p384FiveHigh.n_odd (by decide)
      (by decide +kernel) (by decide +kernel) Rep st 76 body start, p384FiveHigh.start_lt h0 hk,
    smul_of_choice (P384.addOrderOf_eq hP) (p384FiveHigh.congr k h0 hk)⟩

/-- STATUS: P-521 with `K` the one of `k`, `n - k` below `2 ^ 520`, as a loop of `m` rounds of `w` doublings
and one addition after a top digit below `2 ^ w`, for any `1 ≤ w ≤ 500` and `520 ≤ w (m + 1)`.  If it starts
at the top digit times `P` and each round is right on non-exceptional input, the last state represents
`(K ||| 1) P`; where `K` is even, neither `(K ||| 1) P - P` nor its negative is an exceptional addition; and
the selected result is `k P` up to the known sign, for every finite `P` and `1 ≤ k ≤ n - 1`. -/
theorem p521Short_loop_width {P : P521.Point} (hP : P ≠ 0) {k w m : ℕ} (h0 : 0 < k) (hk : k < P521.n)
    (hw : 1 ≤ w) (hw' : w ≤ 500) (hm : 520 ≤ w * m + w) (Rep : ℕ → S → P521.Point → Prop) (st : ℕ → S) :
    let K := (makeShort 520 P521.n k).1
    (∀ i < m, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ w, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ w • A) (oddDigit (K ||| 1) (w * i) w • P) →
      Rep i (st i) (2 ^ w • A + oddDigit (K ||| 1) (w * i) w • P)) →
    Rep m (st m) ((oddPrefix (K ||| 1) (w * m) : ℤ) • P) →
    Rep 0 (st 0) (((K ||| 1 : ℕ) : ℤ) • P) ∧ oddPrefix (K ||| 1) (w * m) < 2 ^ w ∧
      (K % 2 = 0 → AddOk (((K ||| 1 : ℕ) : ℤ) • P) (-P) ∧ AddOk (-(((K ||| 1 : ℕ) : ℤ) • P)) P) ∧
      sgn (makeShort 520 P521.n k).2 •
        (if K % 2 = 1 then ((K ||| 1 : ℕ) : ℤ) • P else ((K ||| 1 : ℕ) : ℤ) • P + -P) = k • P := by
  intro K body start
  have ho := P521.addOrderOf_eq hP
  have h1 : 2 ^ (w + 1) ≤ 2 ^ 501 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ 520 + 2 ^ 501 < P521.n := by decide +kernel
  have h3 : 2 ^ 520 >>> w ≤ 2 ^ 520 := Nat.shiftRight_le ..
  obtain ⟨s, hlt⟩ := safe_makeShort (w := w) (t := 520) (by decide) (by decide +kernel)
    ((Nat.add_le_add_left h1 _).trans h2.le) hk
  obtain ⟨a, b⟩ := short_select (t := 520) ho (by decide +kernel) (by decide +kernel) h0 hk
  exact ⟨s.loop ho (by decide +kernel) hw ((Nat.add_le_add h3 h1).trans_lt h2)
      (((Nat.add_le_add_left h1 _).trans_lt h2).trans_le (by omega)) Rep st m body start,
    oddPrefix_lt hw (hlt.trans_le (Nat.pow_le_pow_right (by omega) hm)),
    fun h => ⟨a h, by simpa using (a h).neg_left.neg_right⟩, b⟩

example : ∀ x ∈ [(5, 103), (6, 86), (10, 51)], 520 ≤ x.1 * x.2 + x.1 := by decide

end NistP
