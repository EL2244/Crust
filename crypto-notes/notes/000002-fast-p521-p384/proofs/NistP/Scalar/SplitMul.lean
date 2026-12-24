import NistP.Scalar.SplitPlans

/-!
# Split schedules from the scalar to the result, with the sums inside the columns

`split_mul` speaks of Horner's rule over given columns.  Here the whole schedule is followed: table entries,
the trees that sum a column, doublings and the additions of Horner's rule.  That the table entries are right
is a hypothesis.  `TablePlans` makes them from given multiples; for split scalars these, and the points
`2 ^ (L j) P`, come from a run of doublings (see `run_six_eight`), which no plan contains.  `SplitPlans`
says which schedule is meant for which lanes.
-/
set_option exponentiation.threshold 600

namespace NistP
variable {G S : Type*} [AddCommGroup G] {P : G} {Rep : ℕ → S → G → Prop} {st : ℕ → S}

theorem splitOk_append {n H : ℕ} : ∀ (l₁ l₂ : List SplitLine) (regs : List ℤ),
    SplitOk n H regs (l₁ ++ l₂) ↔ SplitOk n H regs l₁ ∧ SplitOk n H (splitRun H regs l₁) l₂
  | [], _, _ => by simp [SplitOk, splitRun]
  | l :: l₁, l₂, regs => by simp [SplitOk, splitRun, splitOk_append l₁, and_assoc]

theorem splitRun_append {H : ℕ} : ∀ (l₁ l₂ : List SplitLine) (regs : List ℤ),
    splitRun H regs (l₁ ++ l₂) = splitRun H (splitRun H regs l₁) l₂
  | [], _, _ => rfl
  | _ :: l₁, l₂, _ => splitRun_append l₁ l₂ _

/-- In a schedule without exceptional lines no register is a multiple of `n`. -/
theorem SplitOk.nzMod {n H : ℕ} (hn : n % 2 = 1) {prog : List SplitLine} (h : SplitOk n H [] prog) {r : ℕ}
    (hr : r < prog.length) : NzMod n ((splitRun H [] prog).getD r 0) := by
  obtain ⟨a, b⟩ := SplitOk.line_aux prog [] h r _ (List.getElem?_eq_getElem hr)
  rw [List.length_nil, Nat.zero_add] at b
  rw [b]
  generalize prog[r] = l at a
  cases l with
  | leaf s M => exact a
  | dbl i => exact a.2.two_mul hn
  | add i j => exact a.2.2.2.2.2
  | dblAdd i j => exact a.2.2.2

/-- STATUS: A schedule that the checker accepts with no exceptional scalar below `n`.  For
`1 ≤ k < n < 2 ^ t` and `K` the odd one of `k` and `n - k`: no line is exceptional, an implementation that
follows the schedule from right table entries ends at `K P`, and `±K P = k P`. -/
theorem odd_schedule_mul {n t k : ℕ} {prog : List SplitLine} {es : List ℕ} (hP : addOrderOf P = n)
    (hn : n % 2 = 1) (ht : n < 2 ^ t) (h : splitCheck n t prog = some es) (hes : ∀ e ∈ es, n ≤ e)
    (hk0 : 0 < k) (hk : k < n) :
    let x := makeOdd n k
    SplitOk n (signBits t x.1) [] prog ∧
      ((∀ r (l : SplitLine), prog[r]? = some l → l.Impl Rep st (signBits t x.1) P r) →
        Rep (prog.length - 1) (st (prog.length - 1)) ((x.1 : ℤ) • P)) ∧
      sgn x.2 • (x.1 : ℤ) • P = k • P := by
  intro x
  obtain ⟨a, b, c, d⟩ := makeOdd_spec hn hk
  have hK : (makeOdd n k).1 ∉ es := fun hm => by have := c.1 (b.antisymm (hes _ hm)); omega
  exact ⟨(splitCheck_spec h hn a (b.trans_lt ht)).2.2 hK, splitCheck_rep hP hn h a (b.trans_lt ht) hK,
    smul_of_choice hP d⟩

/-- STATUS: A schedule whose last line is an addition, whose other lines are never exceptional, and which has
one exceptional scalar `bad` besides `n`.  For `1 ≤ k < n < 2 ^ t` and `K` the odd one of `k` and `n - k`: an
implementation that follows the other lines from right table entries holds the finite operands `A` and `T`
of the last addition; if `K = bad` then `2 A = 2 T = K P`, otherwise `A + T` is not exceptional and is
`K P`; and `±K P = k P`. -/
theorem odd_schedule_select {n t k bad i j : ℕ} {init : List SplitLine} (hP : addOrderOf P = n)
    (hn : n % 2 = 1) (ht : n < 2 ^ t) (h : splitCheck n t (init ++ [.add i j]) = some [n, bad])
    (hc : splitClean n t init = true) (hi : i < init.length) (hj : j < init.length)
    (hk0 : 0 < k) (hk : k < n) :
    let x := makeOdd n k
    let R := splitRun (signBits t x.1) [] init
    let A := R.getD i 0 • P
    let T := R.getD j 0 • P
    SplitOk n (signBits t x.1) [] init ∧
      ((∀ r (l : SplitLine), init[r]? = some l → l.Impl Rep st (signBits t x.1) P r) →
        Rep i (st i) A ∧ Rep j (st j) T) ∧ A ≠ 0 ∧ T ≠ 0 ∧
      (if x.1 = bad then A + A = (x.1 : ℤ) • P ∧ T + T = (x.1 : ℤ) • P
        else AddOk A T ∧ A + T = (x.1 : ℤ) • P) ∧
      sgn x.2 • (x.1 : ℤ) • P = k • P := by
  intro x R A T
  obtain ⟨a, b, c, d⟩ := makeOdd_spec hn hk
  have hKn : x.1 ≠ n := fun e => by have := c.1 e; omega
  have hok := splitClean_spec hc hn a (b.trans_lt ht)
  obtain ⟨hv, hs⟩ := splitCheck_spec h hn a (b.trans_lt ht)
  have hlen : R.length = init.length := by
    simpa using (splitRun_rep (Rep := fun _ (_ : Unit) _ => True) (st := fun _ => ()) hP init [] hok
      (fun _ l _ => by cases l <;> simp [SplitLine.Impl]) (by simp)).1
  have hA := hok.nzMod hn hi
  have hT := hok.nzMod hn hj
  have hsum : R.getD i 0 + R.getD j 0 = x.1 := by
    simpa [splitRun_append, splitRun, SplitLine.val] using hv
  have hAT : A + T = (x.1 : ℤ) • P := by rw [← add_smul, hsum]
  rw [splitOk_append] at hs
  replace hs : AddOkZ n (R.getD i 0) (R.getD j 0) ↔ x.1 ≠ bad := by
    have e : x.1 ∉ [n, bad] ↔ x.1 ≠ bad := by simp [hKn]
    rw [← e, ← hs]
    exact ⟨fun h => ⟨hok, ⟨hlen ▸ hi, hlen ▸ hj, h⟩, trivial⟩, fun h => h.2.1.2.2⟩
  refine ⟨hok, fun himp => ?_, (nzMod_iff hP _).1 hA, (nzMod_iff hP _).1 hT, ?_, smul_of_choice hP d⟩
  · have := (splitRun_rep (Rep := Rep) (st := st) hP init [] hok (by simpa using himp) (by simp)).2
    exact ⟨this i (by simpa using hi), this j (by simpa using hj)⟩
  · split
    · rename_i e
      have hK : NzMod n (R.getD i 0 + R.getD j 0) := by
        rw [hsum]
        have : x.1 ≤ n := b
        have : x.1 % 2 = 1 := a
        exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)
      have : A = T := zsmul_congr hP (by_contra fun hd => hs.1 ⟨hA, hT, hd, hK⟩ e)
      exact ⟨by rw [← hAT, this], by rw [← hAT, this]⟩
    · exact ⟨(addOkZ_iff hP _ _).1 (hs.2 ‹_›), hAT⟩

/-! ## P-384 -/

/-- Four parts of 96 bits, columns of four bits. -/
def prog384x4 : List SplitLine := columnProg false (splitColumns 96 4 1 4)
/-- Eight parts of 48 bits, columns of four bits. -/
def prog384x8w4 : List SplitLine := columnProg false (splitColumns 48 4 1 8)
/-- Eight parts of 48 bits, columns of two bits, fused steps. -/
def prog384x8w2 : List SplitLine := columnProg true (splitColumns 48 2 2 4)
/-- Merged digits of ten bits. -/
def prog384merged : List SplitLine := columnProg false
  (mergedColumns [374] ++ (370, [span 0 4]) :: mergedColumns ((List.range 37).reverse.map (10 * ·)))

/-- STATUS: P-384 in four parts of 96 bits, the whole schedule for `1 ≤ k < n`: no line before the
last addition is exceptional, an implementation of these lines from right table entries holds the two finite
operands, and their sum, or twice either of them for the one exceptional scalar, is `K P` with `±K P = k P`. -/
theorem p384x4_schedule {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 0 < k) (hk : k < params384.n) :
    let x := makeOdd params384.n k
    let init := prog384x4.dropLast
    let R := splitRun (signBits 384 x.1) [] init
    let A := R.getD 281 0 • P
    let T := R.getD 277 0 • P
    prog384x4 = init ++ [.add 281 277] ∧ SplitOk params384.n (signBits 384 x.1) [] init ∧
      ((∀ r (l : SplitLine), init[r]? = some l → l.Impl Rep st (signBits 384 x.1) P r) →
        Rep 281 (st 281) A ∧ Rep 277 (st 277) T) ∧ A ≠ 0 ∧ T ≠ 0 ∧
      (if x.1 = bad384x4 then A + A = (x.1 : ℤ) • P ∧ T + T = (x.1 : ℤ) • P
        else AddOk A T ∧ A + T = (x.1 : ℤ) • P) ∧
      sgn x.2 • (x.1 : ℤ) • P = k • P :=
  have e : prog384x4 = prog384x4.dropLast ++ [.add 281 277] := by decide +kernel
  ⟨e, odd_schedule_select hP (by decide +kernel) (by decide +kernel) (e ▸ check384x4) clean384.1
    (by decide +kernel) (by decide +kernel) hk0 hk⟩

/-- STATUS: P-384 in eight parts of 48 bits with columns of four bits, the whole schedule for
`1 ≤ k < n`: no line before the last addition is exceptional, an implementation of these lines from right
table entries holds the two finite operands, and their sum, or twice either of them for the one exceptional
scalar, is `K P` with `±K P = k P`. -/
theorem p384x8w4_schedule {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 0 < k) (hk : k < params384.n) :
    let x := makeOdd params384.n k
    let init := prog384x8w4.dropLast
    let R := splitRun (signBits 384 x.1) [] init
    let A := R.getD 233 0 • P
    let T := R.getD 229 0 • P
    prog384x8w4 = init ++ [.add 233 229] ∧ SplitOk params384.n (signBits 384 x.1) [] init ∧
      ((∀ r (l : SplitLine), init[r]? = some l → l.Impl Rep st (signBits 384 x.1) P r) →
        Rep 233 (st 233) A ∧ Rep 229 (st 229) T) ∧ A ≠ 0 ∧ T ≠ 0 ∧
      (if x.1 = bad384x8w4 then A + A = (x.1 : ℤ) • P ∧ T + T = (x.1 : ℤ) • P
        else AddOk A T ∧ A + T = (x.1 : ℤ) • P) ∧
      sgn x.2 • (x.1 : ℤ) • P = k • P :=
  have e : prog384x8w4 = prog384x8w4.dropLast ++ [.add 233 229] := by decide +kernel
  ⟨e, odd_schedule_select hP (by decide +kernel) (by decide +kernel) (e ▸ check384x8w4) clean384.2.1
    (by decide +kernel) (by decide +kernel) hk0 hk⟩

/-- STATUS: P-384 in eight parts of 48 bits with columns of two bits and fused steps, the whole
schedule for `1 ≤ k < n`: no line is exceptional, and an implementation from right table entries ends at
`K P` with `±K P = k P`. -/
theorem p384x8w2_schedule {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 0 < k) (hk : k < params384.n) :
    let x := makeOdd params384.n k
    SplitOk params384.n (signBits 384 x.1) [] prog384x8w2 ∧
      ((∀ r (l : SplitLine), prog384x8w2[r]? = some l → l.Impl Rep st (signBits 384 x.1) P r) →
        Rep (prog384x8w2.length - 1) (st (prog384x8w2.length - 1)) ((x.1 : ℤ) • P)) ∧
      sgn x.2 • (x.1 : ℤ) • P = k • P :=
  odd_schedule_mul hP (by decide +kernel) (by decide +kernel) check384x8w2_fused (by decide +kernel) hk0 hk

/-- STATUS: P-384 with merged digits of ten bits, the whole schedule for `1 ≤ k < n`: no line
is exceptional, and an implementation from right table entries ends at `K P` with `±K P = k P`. -/
theorem p384merged_schedule {k : ℕ} (hP : addOrderOf P = params384.n) (hk0 : 0 < k) (hk : k < params384.n) :
    let x := makeOdd params384.n k
    SplitOk params384.n (signBits 384 x.1) [] prog384merged ∧
      ((∀ r (l : SplitLine), prog384merged[r]? = some l → l.Impl Rep st (signBits 384 x.1) P r) →
        Rep (prog384merged.length - 1) (st (prog384merged.length - 1)) ((x.1 : ℤ) • P)) ∧
      sgn x.2 • (x.1 : ℤ) • P = k • P :=
  odd_schedule_mul hP (by decide +kernel) (by decide +kernel) check384merged (by decide +kernel) hk0 hk

/-! ## P-521 with 521 digits -/

/-- The top digit `+1` and 52 merged digits of ten bits. -/
def prog521merged : List SplitLine :=
  columnProg false ((520, [1]) :: mergedColumns ((List.range 52).reverse.map (10 * ·)))

/-- STATUS: P-521 with merged digits of ten bits and `n + 18` in place of `n - 18`, the whole
schedule for `1 ≤ k < n`: no line is exceptional, and an implementation from right table entries ends at
`K P` with `±K P = k P`. -/
theorem p521merged_schedule {k : ℕ} (hP : addOrderOf P = params521.n) (hk0 : 0 < k) (hk : k < params521.n) :
    let x := p521Ten.choose k
    SplitOk params521.n (signBits 521 x.1) [] prog521merged ∧
      ((∀ r (l : SplitLine), prog521merged[r]? = some l → l.Impl Rep st (signBits 521 x.1) P r) →
        Rep (prog521merged.length - 1) (st (prog521merged.length - 1)) ((x.1 : ℤ) • P)) ∧
      sgn x.2 • (x.1 : ℤ) • P = k • P := by
  intro x
  have s := p521Ten.safe k hk0 hk
  have hlt : x.1 < 2 ^ 521 := s.le.trans_lt (by decide +kernel)
  have hK : x.1 ∉ [params521.n, params521.n - 18] := by
    simpa using ⟨s.ne_n, badScalar_521.2.2 ▸ s.ne_bad⟩
  exact ⟨(splitCheck_spec check521merged_full p521Ten.n_odd s.odd hlt).2.2 hK,
    splitCheck_rep hP p521Ten.n_odd check521merged_full s.odd hlt hK,
    smul_of_choice hP (p521Ten.congr k hk0 hk)⟩

/-! ## P-521 with 520 digits -/

/-- Eight parts of 64 bits, columns of four bits, after two more digits of the top part. -/
def prog521x8 : List SplitLine :=
  columnProg false ((68, [span 448 4]) :: (64, [span 448 4]) :: splitColumns 64 4 1 8)
/-- 52 merged digits of ten bits. -/
def prog521short : List SplitLine := columnProg false (mergedColumns ((List.range 52).reverse.map (10 * ·)))

/-- STATUS: P-521 in eight parts of 64 bits, and with 52 merged digits of ten bits, the whole schedules for
`1 ≤ k < n` and `K` the one of `k`, `n - k` below `2 ^ 520`: no line is exceptional, an implementation from
right table entries ends at `(K ||| 1) P`, the subtraction of `P` is not exceptional where `K` is even, and
the selected result is `k P` up to the known sign. -/
theorem p521short_schedules {k : ℕ} (hP : addOrderOf P = params521.n) (hk0 : 0 < k) (hk : k < params521.n) :
    ∀ prog ∈ [prog521x8, prog521short],
    let K := (makeShort 520 params521.n k).1
    SplitOk params521.n (signBits 520 (K ||| 1)) [] prog ∧
      ((∀ r (l : SplitLine), prog[r]? = some l → l.Impl Rep st (signBits 520 (K ||| 1)) P r) →
        Rep (prog.length - 1) (st (prog.length - 1)) (((K ||| 1 : ℕ) : ℤ) • P)) ∧
      (K % 2 = 0 → AddOk (((K ||| 1 : ℕ) : ℤ) • P) (-P)) ∧
      sgn (makeShort 520 params521.n k).2 •
        (if K % 2 = 1 then ((K ||| 1 : ℕ) : ℤ) • P else ((K ||| 1 : ℕ) : ℤ) • P + -P) = k • P := by
  intro prog h
  refine short_schedule_mul hP short_fit521.1 (by decide) short_fit521.2.1 short_fit521.2.2 ?_ hk0 hk
  rcases List.mem_pair.1 h with rfl | rfl
  exacts [check521x8, check521merged]

/-- The hypothesis on an implementation can be met: the registers hold the points themselves. -/
example {n H : ℕ} {prog : List SplitLine} (h : SplitOk n H [] prog) (r : ℕ) (l : SplitLine)
    (hr : prog[r]? = some l) : l.Impl (fun _ => Eq) (fun r => (splitRun H [] prog).getD r 0 • P) H P r := by
  have := (SplitOk.line_aux prog [] h r l hr).2
  rw [List.length_nil, Nat.zero_add] at this
  cases l <;> simp only [SplitLine.Impl, this, SplitLine.val]
  · rintro _ rfl _; rw [two_mul, add_smul]
  · rintro _ _ rfl rfl _; rw [add_smul]
  · rintro _ _ rfl rfl _; rw [add_smul, two_mul, add_smul]

end NistP
