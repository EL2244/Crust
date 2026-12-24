import NistP.Scalar.Merge
import NistP.Spec.P521
import NistP.Spec.P384

/-!
# The window methods for P-521 and P-384

An `OddScheme` is a choice of an odd `K ≡ ±k`, a list of window widths and a bound on the top digit, with the
proof that no step is exceptional for `1 ≤ k ≤ n - 1`.

The table is a guide, not a theorem: what ties code to a scheme is its model, where there is one.

| scheme | suits |
|---|---|
| `p521Six` | P-521, 64-bit words |
| `p521Ten` | P-521, eight lanes (paired windows) |
| `p521Short_loop` | P-521, two or four lanes (paired windows) |
| `p384Six` | P-384, 64-bit words and two lanes |
| `p384SixAway` | P-384, 64-bit words, n + u for n - u |
| `p384Ten` | P-384, eight lanes (paired windows) |
| `p384FiveHigh` | P-384, eight multiplications side by side |
-/
namespace NistP

/-- A window method with odd digits for the order `n`.  The accumulator starts at the top digit, which is below
`2 ^ top`; the windows have the widths `ws ++ [w]`, the highest first. -/
structure OddScheme (n : ℕ) where
  choose : ℕ → ℕ × Bool
  bound : ℕ
  ws : List ℕ
  w : ℕ
  top : ℕ
  n_odd : n % 2 = 1
  top_pos : 1 ≤ top
  fit : windowsFit n bound (ws ++ [w]) = true
  bound_lt : bound < 2 ^ ((ws ++ [w]).sum + top)
  safe : ∀ k, 0 < k → k < n → Safe n w bound (choose k).1
  congr : ∀ k, 0 < k → k < n → (n : ℤ) ∣ sgn (choose k).2 * (choose k).1 - k

namespace OddScheme
variable {n : ℕ} (s : OddScheme n)

/-- The integer chain for the scalar `k`. -/
def ops (k : ℕ) : List (Op ℤ) := oddOps (s.choose k).1 (s.ws ++ [s.w])

/-- The top digit. -/
def start (k : ℕ) : ℕ := oddPrefix (s.choose k).1 (s.ws ++ [s.w]).sum

theorem start_lt {k : ℕ} (h0 : 0 < k) (hk : k < n) : s.start k < 2 ^ s.top :=
  oddPrefix_lt s.top_pos (lt_of_le_of_lt (s.safe k h0 hk).le s.bound_lt)

theorem chainOk {k : ℕ} (h0 : 0 < k) (hk : k < n) : ChainOk n (s.start k) (s.ops k) :=
  have h := s.safe k h0 hk
  (oddOps_ok_iff s.n_odd h.odd h.le _ _ s.fit).2 ⟨h.ne_n, h.ne_bad⟩

/-- STATUS: Each window of a scheme, for `1 ≤ k ≤ n - 1`: the accumulator before the doublings is finite and the
addition is not exceptional. -/
theorem window {k : ℕ} (h0 : 0 < k) (hk : k < n) {pre post : List ℕ} {v : ℕ} (hv : 1 ≤ v)
    (e : s.ws ++ [s.w] = pre ++ v :: post) :
    NzMod n (oddPrefix (s.choose k).1 (post.sum + v)) ∧
      AddOkZ n (2 ^ v * oddPrefix (s.choose k).1 (post.sum + v)) (oddDigit (s.choose k).1 post.sum v) := by
  have := s.chainOk h0 hk
  rw [start, ops, e] at this
  exact oddOps_window hv this

/-- STATUS: Loop theorem for a scheme, one round for each window, with a relation that may depend on the
number of windows left.  If each round takes a state for `A` to a state for `2 ^ v A + d P` whenever the
doublings are of finite points and the addition is not exceptional, the last state represents `K P`, and
`±K P = k P`. -/
theorem loop {G S : Type*} [AddCommGroup G] {P : G} (hP : addOrderOf P = n) {k : ℕ} (h0 : 0 < k)
    (hk : k < n) (hpos : ∀ v ∈ s.ws ++ [s.w], 1 ≤ v) (Rep : ℕ → S → G → Prop) (st : ℕ → S)
    (body : ∀ pre v post, s.ws ++ [s.w] = pre ++ v :: post → ∀ A,
      Rep (post.length + 1) (st (post.length + 1)) A → (∀ j : ℕ, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ v • A) (oddDigit (s.choose k).1 post.sum v • P) →
      Rep post.length (st post.length) (2 ^ v • A + oddDigit (s.choose k).1 post.sum v • P))
    (h : Rep (s.ws.length + 1) (st (s.ws.length + 1)) ((s.start k : ℤ) • P)) :
    Rep 0 (st 0) (((s.choose k).1 : ℤ) • P) ∧
      sgn (s.choose k).2 • ((s.choose k).1 : ℤ) • P = k • P := by
  refine ⟨?_, smul_of_choice hP (s.congr k h0 hk)⟩
  have key : ∀ post pre, s.ws ++ [s.w] = pre ++ post →
      Rep post.length (st post.length) ((oddPrefix (s.choose k).1 post.sum : ℤ) • P) →
      Rep 0 (st 0) ((oddPrefix (s.choose k).1 0 : ℤ) • P) := by
    intro post
    induction post with
    | nil => exact fun _ _ h => h
    | cons v post ih =>
      intro pre e hr
      obtain ⟨a, b⟩ := s.window h0 hk (hpos v (by simp [e])) e
      refine ih (pre ++ [v]) (by simp [e]) ?_
      rw [List.sum_cons, add_comm v] at hr
      have := body pre v post e _ hr
        (fun j => by rw [two_pow_nsmul_zsmul, ← nzMod_iff hP]; exact a.two_pow_mul s.n_odd j)
        (by rw [two_pow_nsmul_zsmul, ← addOkZ_iff hP]; exact b)
      rwa [two_pow_nsmul_zsmul, ← add_smul, ← oddPrefix_step] at this
  have := key (s.ws ++ [s.w]) [] rfl (by simpa [start] using h)
  rwa [oddPrefix_zero (s.safe k h0 hk).odd] at this

/-- STATUS: For every scheme, every point `P` of order `n` and every `1 ≤ k ≤ n - 1`: an implementation whose
doubling is right on finite points and whose addition is right on non-exceptional pairs ends, if it follows the
scheme's digits, at `k P` up to the known sign; and `k P` is finite. -/
theorem mul {G S E : Type*} [AddCommGroup G] (c : PointChain G S E) {P : G} (hP : addOrderOf P = n)
    {k : ℕ} (h0 : 0 < k) (hk : k < n) {es : List (Op E)} {τ : Bool} {s₀ : S}
    (hf : c.Follows P τ es (s.ops k)) (h : c.Rep s₀ ((sgn τ * s.start k) • P)) :
    c.Rep (es.foldl c.step s₀) (sgn ((s.ops k).foldl c.turn τ ^^ (s.choose k).2) • k • P) ∧
      k • P ≠ 0 := by
  have := c.mul_windows hP s.n_odd (s.safe k h0 hk) s.ws s.fit hf h
  rw [← smul_of_choice hP (s.congr k h0 hk), smul_smul, smul_smul, sgn_xor, mul_assoc (sgn _),
    sgn_mul_self, mul_one]
  refine ⟨this, ?_⟩
  rw [smul_of_choice hP (s.congr k h0 hk), ← natCast_zsmul, ← nzMod_iff hP]
  exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)

end OddScheme

/-- `k` or `n - k`, where bit `w` of `n` is clear. -/
def OddScheme.plain (n : ℕ) (ws : List ℕ) (w top : ℕ)
    (h : (n % 2 = 1 ∧ 1 ≤ w ∧ 1 ≤ top ∧ n % 2 ^ (w + 1) < 2 ^ w) ∧
      windowsFit n n (ws ++ [w]) = true ∧ n < 2 ^ ((ws ++ [w]).sum + top)) : OddScheme n :=
  ⟨makeOdd n, n, ws, w, top, h.1.1, h.1.2.2.1, h.2.1, h.2.2,
    fun _ h0 hk => safe_makeOdd h.1.1 h.1.2.1 h0 hk h.1.2.2.2,
    fun _ _ hk => (makeOdd_spec h.1.1 hk).2.2.2⟩

/-- `k` or `n - k` with the one exceptional scalar replaced, where bit `w` of `n` is set. -/
def OddScheme.avoiding (n : ℕ) (ws : List ℕ) (w top : ℕ)
    (h : (n % 2 = 1 ∧ 1 ≤ w ∧ 1 ≤ top ∧ 2 ^ w < n % 2 ^ (w + 1)) ∧
      windowsFit n (2 * n - badScalar n w) (ws ++ [w]) = true ∧
      2 * n - badScalar n w < 2 ^ ((ws ++ [w]).sum + top)) : OddScheme n :=
  ⟨fun k => avoid n (badScalar n w) (makeOdd n k), _, ws, w, top, h.1.1, h.1.2.2.1, h.2.1, h.2.2,
    fun _ h0 hk => (safe_avoid h.1.1 h.1.2.1 h0 hk h.1.2.2.2).1,
    fun _ h0 hk => (safe_avoid h.1.1 h.1.2.1 h0 hk h.1.2.2.2).2⟩

/-- `k` or `n - k` with all values within `2 ^ c` below `n` reflected, where bit `w` of `n` is set. -/
def OddScheme.away (n c : ℕ) (ws : List ℕ) (w top : ℕ)
    (h : (n % 2 = 1 ∧ 1 ≤ w ∧ 1 ≤ top ∧ 2 ^ w < n % 2 ^ (w + 1) ∧ w < c) ∧
      windowsFit n (n + 2 ^ c) (ws ++ [w]) = true ∧
      n + 2 ^ c < 2 ^ ((ws ++ [w]).sum + top)) : OddScheme n :=
  ⟨makeOddAway c n, _, ws, w, top, h.1.1, h.1.2.2.1, h.2.1, h.2.2,
    fun _ h0 hk => (safe_makeOddAway h.1.1 h.1.2.1 h0 hk h.1.2.2.2.1 h.1.2.2.2.2).1,
    fun _ h0 hk => (safe_makeOddAway h.1.1 h.1.2.1 h0 hk h.1.2.2.2.1 h.1.2.2.2.2).2⟩

/-- `n + k` or `2 n - k`, where bit `w` of `n` is set. -/
def OddScheme.high (n : ℕ) (ws : List ℕ) (w top : ℕ)
    (h : (n % 2 = 1 ∧ 1 ≤ w ∧ 1 ≤ top ∧ 2 ^ w < n % 2 ^ (w + 1)) ∧
      windowsFit n (2 * n) (ws ++ [w]) = true ∧ 2 * n < 2 ^ ((ws ++ [w]).sum + top)) : OddScheme n :=
  ⟨makeOddHigh n, _, ws, w, top, h.1.1, h.1.2.2.1, h.2.1, h.2.2,
    fun _ h0 hk => safe_makeOddHigh h.1.1 h.1.2.1 h0 hk h.1.2.2.2,
    fun _ _ hk => (makeOddHigh_spec h.1.1 hk).2.2.2.2⟩

/-! ## P-521 -/

/-- STATUS: P-521: 130 windows of four bits after the top digit 1 meet no exceptional step for `1 ≤ k ≤
n - 1` (for comparison). -/
def p521Four : OddScheme params521.n := .plain _ (List.replicate 129 4) 4 1 (by decide +kernel)
/-- STATUS: P-521: 104 windows of five bits after the top digit 1 meet no exceptional step for `1 ≤ k ≤
n - 1` (for comparison). -/
def p521Five : OddScheme params521.n := .plain _ (List.replicate 103 5) 5 1 (by decide +kernel)
/-- STATUS: P-521: 86 windows of six bits after a top digit below 32 meet no exceptional step for `1 ≤ k
≤ n - 1`. -/
def p521Six : OddScheme params521.n := .plain _ (List.replicate 85 6) 6 5 (by decide +kernel)
/-- STATUS: P-521: 74 windows of seven bits after a top digit below 8 meet no exceptional step for `1 ≤
k ≤ n - 1` (for comparison). -/
def p521Seven : OddScheme params521.n := .plain _ (List.replicate 73 7) 7 3 (by decide +kernel)
/-- STATUS: P-521: 52 windows of ten bits after the top digit 1, with `n + 18` for `n - 18`
(`badScalar_521`), meet no exceptional step for `1 ≤ k ≤ n - 1`. -/
def p521Ten : OddScheme params521.n := .avoiding _ (List.replicate 51 10) 10 1 (by decide +kernel)

/-! ## P-384 -/

/-- STATUS: P-384: 95 windows of four bits after a top digit below 16, with `n + 6` for `n - 6`
(`badScalar_384`), meet no exceptional step for `1 ≤ k ≤ n - 1` (for comparison). -/
def p384Four : OddScheme params384.n := .avoiding _ (List.replicate 94 4) 4 4 (by decide +kernel)
/-- STATUS: P-384: 76 windows of five bits after a top digit below 16, with `n + 38` for `n - 38`, meet
no exceptional step for `1 ≤ k ≤ n - 1` (for comparison). -/
def p384Five : OddScheme params384.n := .avoiding _ (List.replicate 75 5) 5 4 (by decide +kernel)
/-- STATUS: P-384: 76 windows of five bits after a top digit below 32, for `K` between `n` and `2 n`,
meet no exceptional step for `1 ≤ k ≤ n - 1` (no scalar is replaced). -/
def p384FiveHigh : OddScheme params384.n := .high _ (List.replicate 75 5) 5 5 (by decide +kernel)
/-- STATUS: P-384: 63 windows of six bits after a top digit below 64, with `n + 102` for `n - 102`, meet
no exceptional step for `1 ≤ k ≤ n - 1`. -/
def p384Six : OddScheme params384.n := .avoiding _ (List.replicate 62 6) 6 6 (by decide +kernel)
/-- STATUS: P-384: 63 windows of six bits after a top digit below 64, with `n + u` for `n - u` for all
even `u < 256`, meet no exceptional step for `1 ≤ k ≤ n - 1`. -/
def p384SixAway : OddScheme params384.n := .away _ 8 (List.replicate 62 6) 6 6 (by decide +kernel)
/-- STATUS: P-384: 63 windows of six bits and a last one of three bits after a top digit below 8, with
no scalar replaced, meet no exceptional step for `1 ≤ k ≤ n - 1` (for comparison). -/
def p384SixThree : OddScheme params384.n := .plain _ (List.replicate 63 6) 3 3 (by decide +kernel)
/-- STATUS: P-384: 54 windows of seven bits after a top digit below 64 meet no exceptional step for `1 ≤
k ≤ n - 1` (for comparison). -/
def p384Seven : OddScheme params384.n := .plain _ (List.replicate 53 7) 7 6 (by decide +kernel)
/-- STATUS: P-384: one window of four bits and 37 of ten bits after a top digit below 1024 meet no
exceptional step for `1 ≤ k ≤ n - 1`. -/
def p384Ten : OddScheme params384.n := .plain _ (4 :: List.replicate 36 10) 10 10 (by decide +kernel)

/-- Without the replacement, six-bit windows for P-384 fail at `k = 102`. -/
example : ¬ ChainOk params384.n (oddPrefix (makeOdd params384.n 102).1 378)
    (oddOps (makeOdd params384.n 102).1 (List.replicate 63 6)) := by decide +kernel

/-- With it they do not. -/
example : ChainOk params384.n (p384Six.start 102) (p384Six.ops 102) := by decide +kernel

/-- STATUS: On P-521, 86 windows of six bits, with one doubling routine, one addition routine and one
invariant for all steps (otherwise see `p521Six_loop`) and any table lookup that gives the signed multiples,
started at the top digit times `P`, compute `±k P` for every finite `P` and `1 ≤ k ≤ n - 1`. -/
theorem p521Six_mul {S E : Type*} (c : PointChain P521.Point S E) {P : P521.Point} (hP : P ≠ 0) {k : ℕ}
    (h0 : 0 < k) (hk : k < P521.n) (ent : Bool → ℤ → E)
    (hent : ∀ τ d, d % 2 = 1 → |d| < 64 → c.RepE (ent τ d) ((sgn τ * d) • P)) {τ : Bool} {s₀ : S}
    (h : c.Rep s₀ ((sgn τ * p521Six.start k) • P)) :
    c.Rep ((c.dress ent τ (p521Six.ops k)).foldl c.step s₀)
      (sgn ((p521Six.ops k).foldl c.turn τ ^^ (makeOdd P521.n k).2) • k • P) :=
  (p521Six.mul c (P521.addOrderOf_eq hP) h0 hk (c.follows_dress _ τ (fun τ d hd =>
    have := mem_oddOps (W := 6) (by decide) (.inl hd)
    hent τ d this.1 this.2) fun _ _ hd => (not_mem_oddOps hd).elim) h).1

/-- STATUS: On P-384, 63 windows of six bits with `n + 102` in place of `n - 102`, with one doubling
routine, one addition routine and one invariant for all steps (otherwise see `p384Six_loop`) and any
table lookup that gives the signed multiples, started at the top digit times `P`, compute `±k P` for every
finite `P` and `1 ≤ k ≤ n - 1`. -/
theorem p384Six_mul {S E : Type*} (c : PointChain P384.Point S E) {P : P384.Point} (hP : P ≠ 0) {k : ℕ}
    (h0 : 0 < k) (hk : k < P384.n) (ent : Bool → ℤ → E)
    (hent : ∀ τ d, d % 2 = 1 → |d| < 64 → c.RepE (ent τ d) ((sgn τ * d) • P)) {τ : Bool} {s₀ : S}
    (h : c.Rep s₀ ((sgn τ * p384Six.start k) • P)) :
    c.Rep ((c.dress ent τ (p384Six.ops k)).foldl c.step s₀)
      (sgn ((p384Six.ops k).foldl c.turn τ ^^ (p384Six.choose k).2) • k • P) :=
  (p384Six.mul c (P384.addOrderOf_eq hP) h0 hk (c.follows_dress _ τ (fun τ d hd =>
    have := mem_oddOps (W := 6) (by decide) (.inl hd)
    hent τ d this.1 this.2) fun _ _ hd => (not_mem_oddOps hd).elim) h).1

/-- STATUS: P-521, a loop of 86 rounds of six doublings and one addition, with a relation that may depend
on the round: if it starts at the top digit times `P` and each round is right on non-exceptional input,
the last state represents `K P`, and `±K P = k P`, for every finite `P` and `1 ≤ k ≤ n - 1`. -/
theorem p521Six_loop {S : Type*} {P : P521.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P521.n)
    (Rep : ℕ → S → P521.Point → Prop) (st : ℕ → S) :
    let x := p521Six.choose k
    (∀ i < 86, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ 6, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ 6 • A) (oddDigit x.1 (6 * i) 6 • P) →
      Rep i (st i) (2 ^ 6 • A + oddDigit x.1 (6 * i) 6 • P)) →
    Rep 86 (st 86) ((oddPrefix x.1 (6 * 86) : ℤ) • P) →
    Rep 0 (st 0) ((x.1 : ℤ) • P) ∧ sgn x.2 • (x.1 : ℤ) • P = k • P := fun body start =>
  ⟨(p521Six.safe k h0 hk).loop (P521.addOrderOf_eq hP) p521Six.n_odd (by decide) (by decide +kernel)
      (by decide +kernel) Rep st 86 body start,
    smul_of_choice (P521.addOrderOf_eq hP) (p521Six.congr k h0 hk)⟩

/-- STATUS: P-521, a loop of 52 rounds of ten doublings and one addition (`n + 18` for `n - 18`), with a
relation that may depend on the round: if it starts at the top digit times `P` and each round is right on
non-exceptional input, the last state represents `K P`, and `±K P = k P`, for every finite `P` and
`1 ≤ k ≤ n - 1`. -/
theorem p521Ten_loop {S : Type*} {P : P521.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P521.n)
    (Rep : ℕ → S → P521.Point → Prop) (st : ℕ → S) :
    let x := p521Ten.choose k
    (∀ i < 52, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ 10, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ 10 • A) (oddDigit x.1 (10 * i) 10 • P) →
      Rep i (st i) (2 ^ 10 • A + oddDigit x.1 (10 * i) 10 • P)) →
    Rep 52 (st 52) ((oddPrefix x.1 (10 * 52) : ℤ) • P) →
    Rep 0 (st 0) ((x.1 : ℤ) • P) ∧ sgn x.2 • (x.1 : ℤ) • P = k • P := fun body start =>
  ⟨(p521Ten.safe k h0 hk).loop (P521.addOrderOf_eq hP) p521Ten.n_odd (by decide) (by decide +kernel)
      (by decide +kernel) Rep st 52 body start,
    smul_of_choice (P521.addOrderOf_eq hP) (p521Ten.congr k h0 hk)⟩

/-- STATUS: P-384, a loop of 63 rounds of six doublings and one addition (`n + 102` for `n - 102`), with a
relation that may depend on the round: if it starts at the top digit times `P` and each round is right on
non-exceptional input, the last state represents `K P`, and `±K P = k P`, for every finite `P` and
`1 ≤ k ≤ n - 1`. -/
theorem p384Six_loop {S : Type*} {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    (Rep : ℕ → S → P384.Point → Prop) (st : ℕ → S) :
    let x := p384Six.choose k
    (∀ i < 63, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ 6, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ 6 • A) (oddDigit x.1 (6 * i) 6 • P) →
      Rep i (st i) (2 ^ 6 • A + oddDigit x.1 (6 * i) 6 • P)) →
    Rep 63 (st 63) ((oddPrefix x.1 (6 * 63) : ℤ) • P) →
    Rep 0 (st 0) ((x.1 : ℤ) • P) ∧ sgn x.2 • (x.1 : ℤ) • P = k • P := fun body start =>
  ⟨(p384Six.safe k h0 hk).loop (P384.addOrderOf_eq hP) p384Six.n_odd (by decide) (by decide +kernel)
      (by decide +kernel) Rep st 63 body start,
    smul_of_choice (P384.addOrderOf_eq hP) (p384Six.congr k h0 hk)⟩

/-- STATUS: P-384, a loop of 63 rounds of six doublings and one addition (`n + u` for `n - u`, `u < 256`),
with a relation that may depend on the round: if it starts at the top digit times `P` and each round is
right on non-exceptional input, the last state represents `K P`, and `±K P = k P`, for every finite `P` and
`1 ≤ k ≤ n - 1`. -/
theorem p384SixAway_loop {S : Type*} {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    (Rep : ℕ → S → P384.Point → Prop) (st : ℕ → S) :
    let x := p384SixAway.choose k
    (∀ i < 63, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ 6, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ 6 • A) (oddDigit x.1 (6 * i) 6 • P) →
      Rep i (st i) (2 ^ 6 • A + oddDigit x.1 (6 * i) 6 • P)) →
    Rep 63 (st 63) ((oddPrefix x.1 (6 * 63) : ℤ) • P) →
    Rep 0 (st 0) ((x.1 : ℤ) • P) ∧ sgn x.2 • (x.1 : ℤ) • P = k • P := fun body start =>
  ⟨(p384SixAway.safe k h0 hk).loop (P384.addOrderOf_eq hP) p384SixAway.n_odd (by decide) (by decide +kernel)
      (by decide +kernel) Rep st 63 body start,
    smul_of_choice (P384.addOrderOf_eq hP) (p384SixAway.congr k h0 hk)⟩

/-! ## With `2 R + T` by way of `R + T` no scalar is special

The loop theorems for such steps are in `WindowLoops`. -/

/-- STATUS: With `2 R + T` made by way of `R + T` (not a doubling followed by an addition), `520 / w`
and `383 / w` windows of width `w = 4, 5, 6, 7, 10` meet `fusedFit` up to `n` on P-521 and P-384; by
`oddOpsFused_ok_iff` only `K = n` is then exceptional. -/
theorem fusedFit_curves : ∀ w ∈ [4, 5, 6, 7, 10],
    fusedFit params521.n params521.n (List.replicate (520 / w - 1) w ++ [w]) = true ∧
    fusedFit params384.n params384.n (List.replicate (383 / w - 1) w ++ [w]) = true := by
  decide +kernel

/-- STATUS: (Negative) Close to `2 n` a chain with each `2 R + T` made by way of `R + T` has an exceptional step: on
P-384 with windows of five bits, for `K = 2 n - 3` and `K = 2 n - 9`. -/
theorem fused_fails_near_2n : ∀ u ∈ [3, 9], ¬ ChainOk params384.n (oddPrefix (2 * params384.n - u) 380)
    (oddOpsFused (2 * params384.n - u) (List.replicate 76 5)) := by decide +kernel

/-- The scalar that is exceptional for a plain last addition is not for a fused one. -/
example : ChainOk params384.n (oddPrefix (params384.n - 102) 378)
    (oddOpsFused (params384.n - 102) (List.replicate 63 6)) := by decide +kernel

/-! ## The shorter of `k` and `n - k`, made odd, with a correction at the end -/

/-- STATUS: The end of the method with the short scalar, however `(K ||| 1) P` was made: for
`1 ≤ k ≤ n - 1` the subtraction of `P` is not exceptional where `K` is even, and the selected result is
`k P` up to the known sign. -/
theorem short_select {G : Type*} [AddCommGroup G] {P : G} {n t : ℕ} (hP : addOrderOf P = n)
    (h1 : n < 2 ^ (t + 1)) (h2 : 2 ^ t + 2 ≤ n) {k : ℕ} (h0 : 0 < k) (hk : k < n) :
    let K := (makeShort t n k).1
    (K % 2 = 0 → AddOk (((K ||| 1 : ℕ) : ℤ) • P) (-P)) ∧
      sgn (makeShort t n k).2 •
        (if K % 2 = 1 then ((K ||| 1 : ℕ) : ℤ) • P else ((K ||| 1 : ℕ) : ℤ) • P + -P) = k • P := by
  intro K
  obtain ⟨a, b, c⟩ := makeShort_spec h1 hk
  obtain ⟨d, e, f⟩ := short_correction (n := n) (K := K) (by omega)
  refine ⟨fun h => ?_, ?_⟩
  · have := (addOkZ_iff hP _ _).1 (f.2 (by omega))
    simpa using this
  · rw [← smul_of_choice hP c]
    congr 1
    split
    · rw [d ‹_›]
    · rw [← e (by omega), add_smul]; simp

/-- STATUS: The method with the short scalar, under conditions on sizes, for every `1 ≤ k ≤ n - 1`: with
`K` the one of `k`, `n - k` below `2 ^ t`, the chain for `K ||| 1` has no exceptional step and ends at
`K ||| 1`, the top digit fits, the subtraction of `P` is not exceptional where `K` is even, and the
selected result is `k P` up to the known sign. -/
theorem short_mul {G : Type*} [AddCommGroup G] {P : G} {n t w top : ℕ} (hP : addOrderOf P = n)
    (ws : List ℕ) (hn : n % 2 = 1) (ht : 1 ≤ t) (h1 : n < 2 ^ (t + 1)) (h2 : 2 ^ t + 2 ^ (w + 1) ≤ n)
    (hfit : windowsFit n (2 ^ t) (ws ++ [w]) = true) (htop : (ws ++ [w]).sum + top = t)
    (htop' : 1 ≤ top) {k : ℕ} (h0 : 0 < k) (hk : k < n) :
    let K := (makeShort t n k).1
    ChainOk n (oddPrefix (K ||| 1) (ws ++ [w]).sum) (oddOps (K ||| 1) (ws ++ [w])) ∧
      (oddOps (K ||| 1) (ws ++ [w])).foldl Op.val (oddPrefix (K ||| 1) (ws ++ [w]).sum) = (K ||| 1 : ℕ) ∧
      oddPrefix (K ||| 1) (ws ++ [w]).sum < 2 ^ top ∧
      (K % 2 = 0 → AddOk (((K ||| 1 : ℕ) : ℤ) • P) (-P)) ∧
      sgn (makeShort t n k).2 •
        (if K % 2 = 1 then ((K ||| 1 : ℕ) : ℤ) • P else ((K ||| 1 : ℕ) : ℤ) • P + -P) = k • P := by
  intro K
  obtain ⟨s, hlt⟩ := safe_makeShort (w := w) ht h1 h2 hk
  have hw : 2 ≤ 2 ^ (w + 1) := by
    have : 0 < 2 ^ w := by positivity
    rw [pow_succ]; omega
  exact ⟨(oddOps_ok_iff hn s.odd s.le w ws hfit).2 ⟨s.ne_n, s.ne_bad⟩,
    by rw [oddOps_val, oddPrefix_zero s.odd], oddPrefix_lt htop' (htop ▸ hlt), short_select hP h1 (by omega) h0 hk⟩

/-- STATUS: P-521 with the short scalar below `2 ^ 520`: a top digit of `w` bits and 51, 103 or 129
windows of `w = 10`, 5 or 4 bits meet the conditions on sizes of `short_mul`. -/
theorem short_521 : params521.n < 2 ^ (520 + 1) ∧ ∀ w ∈ [4, 5, 10],
    2 ^ 520 + 2 ^ (w + 1) ≤ params521.n ∧
    windowsFit params521.n (2 ^ 520) (List.replicate (520 / w - 2) w ++ [w]) = true ∧
    (List.replicate (520 / w - 2) w ++ [w]).sum + w = 520 := by decide +kernel

/-- STATUS: The case `w = 10`, `m = 51` of `p521Short_loop_width`, which is in `WindowLoops`. -/
theorem p521Short_loop {S : Type*} {P : P521.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P521.n)
    (Rep : ℕ → S → P521.Point → Prop) (st : ℕ → S) :
    let K := (makeShort 520 P521.n k).1
    (∀ i < 51, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ 10, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ 10 • A) (oddDigit (K ||| 1) (10 * i) 10 • P) →
      Rep i (st i) (2 ^ 10 • A + oddDigit (K ||| 1) (10 * i) 10 • P)) →
    Rep 51 (st 51) ((oddPrefix (K ||| 1) (10 * 51) : ℤ) • P) →
    Rep 0 (st 0) (((K ||| 1 : ℕ) : ℤ) • P) ∧
      (K % 2 = 0 → AddOk (((K ||| 1 : ℕ) : ℤ) • P) (-P) ∧ AddOk (-(((K ||| 1 : ℕ) : ℤ) • P)) P) ∧
      sgn (makeShort 520 P521.n k).2 •
        (if K % 2 = 1 then ((K ||| 1 : ℕ) : ℤ) • P else ((K ||| 1 : ℕ) : ℤ) • P + -P) = k • P := by
  intro K body start
  have ho := P521.addOrderOf_eq hP
  have s := (safe_makeShort (w := 10) (t := 520) (by decide) (by decide +kernel) (by decide +kernel) hk).1
  obtain ⟨a, b⟩ := short_select (t := 520) ho (by decide +kernel) (by decide +kernel) h0 hk
  exact ⟨s.loop ho (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) Rep st 51
    body start, fun h => ⟨a h, by simpa using (a h).neg_left.neg_right⟩, b⟩

end NistP
