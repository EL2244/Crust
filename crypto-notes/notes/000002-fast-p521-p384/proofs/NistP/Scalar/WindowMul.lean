import NistP.Scalar.WindowOdd
import NistP.Spec.Curve

/-!
# Variable-base multiplication by odd windows, from the scalar to the result

Five ways to choose an odd number for `k` so that no addition is exceptional (four with `K ≡ ±k`, one with a
correction at the end), the theorem for an implementation, and the parameters of the two curves.
-/
namespace NistP

/-- `K` is an odd number up to `B` and neither of the two exceptional scalars of a lowest window of width `w`.
Together with conditions on the size of `B` against `n` this excludes all exceptions. -/
structure Safe (n w B K : ℕ) : Prop where
  odd : K % 2 = 1
  le : K ≤ B
  ne_n : K ≠ n
  ne_bad : K ≠ badScalar n w

section Choice
variable {n k w : ℕ}

/-- STATUS: For odd `n` with bit `w ≥ 1` clear and every `0 < k < n`, the odd one of `k` and `n - k` is
neither of the two exceptional scalars (`Safe`). -/
theorem safe_makeOdd (hn : n % 2 = 1) (hw : 1 ≤ w) (h0 : 0 < k) (hk : k < n)
    (hr : n % 2 ^ (w + 1) < 2 ^ w) : Safe n w n (makeOdd n k).1 := by
  obtain ⟨a, b, c, -⟩ := makeOdd_spec hn hk
  have := (badScalar_spec hn hw).2.2.2.2 hr
  exact ⟨a, b, by omega, by omega⟩

/-- STATUS: For odd `n` with bit `w ≥ 1` set and every `0 < k < n`, replacing the exceptional scalar `b`
by `2 n - b` and turning the sign gives an odd number congruent to `±k` that is neither of the two
exceptional scalars. -/
theorem safe_avoid (hn : n % 2 = 1) (hw : 1 ≤ w) (h0 : 0 < k) (hk : k < n)
    (hr : 2 ^ w < n % 2 ^ (w + 1)) :
    let x := avoid n (badScalar n w) (makeOdd n k)
    Safe n w (2 * n - badScalar n w) x.1 ∧ (n : ℤ) ∣ sgn x.2 * x.1 - k := by
  obtain ⟨a, b, c, d⟩ := makeOdd_spec hn hk
  have hb := (badScalar_spec hn hw).2.2.1.2 hr
  obtain ⟨e, f, g, h, i⟩ := avoid_spec hb (makeOdd n k) a
  refine ⟨⟨e, h.trans (max_le (by omega) le_rfl), by omega, f⟩, ?_⟩
  simpa using dvd_add i d

/-- STATUS: For odd `n` with bit `w ≥ 1` set and every `0 < k < n`, the odd one of `n + k` and `2 n - k`
is neither of the two exceptional scalars. -/
theorem safe_makeOddHigh (hn : n % 2 = 1) (hw : 1 ≤ w) (h0 : 0 < k) (hk : k < n)
    (hr : 2 ^ w < n % 2 ^ (w + 1)) : Safe n w (2 * n) (makeOddHigh n k).1 := by
  obtain ⟨a, b, c, d, -⟩ := makeOddHigh_spec hn hk
  have := (badScalar_spec hn hw).2.2.1.2 hr
  exact ⟨a, c.le, by omega, by omega⟩

/-- STATUS: For odd `n` with bit `w ≥ 1` set, `w < c` and every `0 < k < n`, reflecting all values
within `2 ^ c` below `n` gives an odd number up to `n + 2 ^ c`, congruent to `±k`, that is neither of
the two exceptional scalars. -/
theorem safe_makeOddAway {c : ℕ} (hn : n % 2 = 1) (hw : 1 ≤ w) (h0 : 0 < k) (hk : k < n)
    (hr : 2 ^ w < n % 2 ^ (w + 1)) (hc : w < c) :
    let x := makeOddAway c n k
    Safe n w (n + 2 ^ c) x.1 ∧ (n : ℤ) ∣ sgn x.2 * x.1 - k := by
  obtain ⟨a, b, e, d⟩ := makeOdd_spec hn hk
  have hb := (badScalar_spec hn hw).2.2.1.2 hr
  have h1 : 2 ^ (w + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hc
  have h2 := Nat.mod_lt n (show 2 ^ (w + 1) > 0 by positivity)
  have h3 : n < badScalar n w + 2 ^ (w + 1) := by
    have := Nat.mod_le n (2 ^ (w + 1))
    unfold badScalar; omega
  intro x
  simp only [x, makeOddAway]
  split
  · refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ?_⟩
    obtain ⟨q, hq⟩ := d
    refine ⟨q - 2 * sgn (makeOdd n k).2, ?_⟩
    simp only [sgn_not]; rw [Nat.cast_sub (by omega)]; push_cast
    linear_combination hq
  · exact ⟨⟨a, by omega, by omega, by omega⟩, d⟩

/-- STATUS: If `2 ^ t + 2 ^ (w + 1) ≤ n < 2 ^ (t + 1)`, then for every `k < n` and `K` the one of `k`
and `n - k` that `makeShort` picks, `K ||| 1` is below `2 ^ t` and is neither of the two exceptional
scalars, whatever the low bits of `n` are. -/
theorem safe_makeShort {t : ℕ} (ht : 1 ≤ t) (hn : n < 2 ^ (t + 1)) (h : 2 ^ t + 2 ^ (w + 1) ≤ n)
    (hk : k < n) :
    Safe n w (2 ^ t) ((makeShort t n k).1 ||| 1) ∧ (makeShort t n k).1 ||| 1 < 2 ^ t := by
  obtain ⟨a, -, -⟩ := makeShort_spec hn hk
  have h2 := Nat.mod_lt n (show 2 ^ (w + 1) > 0 by positivity)
  have h3 : n < badScalar n w + 2 ^ (w + 1) := by
    have := Nat.mod_le n (2 ^ (w + 1))
    unfold badScalar; omega
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
  rw [or_one_eq]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- STATUS: The correction after multiplying by `K ||| 1`: for odd `K` nothing is to be done; for even
`K > 0` subtracting the point is not exceptional and gives `K`.  The subtraction is exceptional only for
`K ≤ 1` (for `K = 1` its result is not used, and `K = 0` belongs to `k = 0`). -/
theorem short_correction {K : ℕ} (hK : K + 2 < n) :
    (K % 2 = 1 → K ||| 1 = K) ∧ (K % 2 = 0 → ((K ||| 1 : ℕ) : ℤ) + -1 = K) ∧
      (AddOkZ n (K ||| 1 : ℕ) (-1) ↔ 2 ≤ K) := by
  rw [or_one_eq]
  refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
  · by_contra h2
    exact h.2.2.2 ⟨0, by omega⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)

end Choice

/-- STATUS: If the bound `B` is small enough (`B / 2 ^ w + 2 ^ (W + 1) < n`, `B + 2 ^ (w + 1) < 3 n`), no
window of a safe scalar is exceptional: the lowest one (bit 0, width `w`) and every window of width
`v ≤ W` at a bit `p ≥ w`. -/
theorem Safe.window {n w W B K p v : ℕ} (s : Safe n w B K) (hn : n % 2 = 1) (hw : 1 ≤ w) (hwW : w ≤ W)
    (h1 : B >>> w + 2 ^ (W + 1) < n) (h2 : B + 2 ^ (w + 1) < 3 * n) (hv : 1 ≤ v) (hvW : v ≤ W)
    (hp : p = 0 ∧ v = w ∨ w ≤ p) :
    NzMod n (oddPrefix K (p + v)) ∧ AddOkZ n (2 ^ v * oddPrefix K (p + v)) (oddDigit K p v) := by
  have m1 : 2 ^ (v + 1) ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases hp with ⟨rfl, rfl⟩ | hp
  · have m2 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
    have m3 : 0 < 2 ^ v := by positivity
    have k1 : 2 ^ v < n := by generalize B >>> v = X at *; omega
    have k2 : B >>> v + 1 < n := by generalize B >>> v = X at *; omega
    rw [Nat.zero_add]
    exact ⟨(window_last hn s.odd hw s.le k1 k2 h2).1,
      (window_last_ok_iff hn s.odd hw s.le k1 k2 h2).2 ⟨s.ne_n, s.ne_bad⟩⟩
  · refine window_small hv s.le (lt_of_le_of_lt (Nat.add_le_add ?_ m1) h1)
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) hp) (by positivity)

section Group
variable {G : Type*} [AddCommGroup G] {P : G} {n : ℕ}

theorem two_pow_nsmul_zsmul (j : ℕ) (a : ℤ) (P : G) : 2 ^ j • a • P = (2 ^ j * a) • P := by
  rw [mul_smul, ← natCast_zsmul]; push_cast; rfl

/-- STATUS: Loop theorem for windows of one width `w`, for odd `n`, `B / 2 ^ w + 2 ^ (w + 1) < n` and `B
+ 2 ^ (w + 1) < 3 n`. The states `st m, .., st 0` start at the top digit; if the body takes a state for
`A` to a state for `2 ^ w A + d P` whenever the doublings are of finite points and the addition is not
exceptional, then for an odd `K ≤ B` other than the two exceptional scalars the last state represents `K
P`. -/
theorem Safe.loop {S : Type*} {w B K : ℕ} (s : Safe n w B K) (hP : addOrderOf P = n) (hn : n % 2 = 1)
    (hw : 1 ≤ w) (h1 : B >>> w + 2 ^ (w + 1) < n) (h2 : B + 2 ^ (w + 1) < 3 * n)
    (Rep : ℕ → S → G → Prop) (st : ℕ → S) (m : ℕ)
    (body : ∀ i < m, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ w, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ w • A) (oddDigit K (w * i) w • P) →
      Rep i (st i) (2 ^ w • A + oddDigit K (w * i) w • P))
    (start : Rep m (st m) ((oddPrefix K (w * m) : ℤ) • P)) : Rep 0 (st 0) ((K : ℤ) • P) := by
  have hwin := fun i => s.window (p := w * i) hn hw le_rfl h1 h2 hw le_rfl (by
    cases i with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ i => exact .inr (by rw [Nat.mul_succ]; omega))
  have := window_loop Rep st (fun i => (oddPrefix K (w * i) : ℤ) • P)
    (fun i => oddDigit K (w * i) w • P) (fun _ => w) m
    (fun i _ => by rw [two_pow_nsmul_zsmul, ← add_smul, Nat.mul_succ, ← oddPrefix_step])
    (fun i _ j _ => by
      rw [two_pow_nsmul_zsmul, ← nzMod_iff hP, Nat.mul_succ]; exact (hwin i).1.two_pow_mul hn j)
    (fun i _ => by rw [two_pow_nsmul_zsmul, ← addOkZ_iff hP, Nat.mul_succ]; exact (hwin i).2)
    body start
  simpa [oddPrefix_zero s.odd] using this

/-- From the chosen representative back to the scalar. -/
theorem smul_of_choice (hP : addOrderOf P = n) {k : ℕ} {x : ℕ × Bool}
    (h : (n : ℤ) ∣ sgn x.2 * x.1 - k) : sgn x.2 • (x.1 : ℤ) • P = k • P := by
  rw [smul_smul, zsmul_congr hP h, natCast_zsmul]

/-- STATUS: For windows of any widths that meet the size condition `windowsFit`: an implementation of the
steps (`PointChain`) that starts at the top digit and follows the windows of a safe scalar `K` ends at
`K P`, up to the sign that its steps have turned. -/
theorem PointChain.mul_windows {S E : Type*} (c : PointChain G S E) (hP : addOrderOf P = n) (hn : n % 2 = 1)
    {w B K : ℕ} (s : Safe n w B K) (ws : List ℕ) (hfit : windowsFit n B (ws ++ [w]) = true)
    {es : List (Op E)} {τ : Bool} {s₀ : S} (hf : c.Follows P τ es (oddOps K (ws ++ [w])))
    (h0 : c.Rep s₀ ((sgn τ * oddPrefix K (ws ++ [w]).sum) • P)) :
    c.Rep (es.foldl c.step s₀) ((sgn ((oddOps K (ws ++ [w])).foldl c.turn τ) * K) • P) := by
  have := c.run hP _ es τ _ s₀ ((oddOps_ok_iff hn s.odd s.le w ws hfit).2 ⟨s.ne_n, s.ne_bad⟩) hf h0
  rwa [oddOps_val, oddPrefix_zero s.odd] at this

theorem PointChain.follows_append_add {S E : Type*} (c : PointChain G S E) (P : G) (d : ℤ) :
    ∀ (os : List (Op ℤ)) (es : List (Op E)) (τ : Bool), c.Follows P τ es (os ++ [.add d]) →
      ∃ es' e, es = es' ++ [.add e] ∧ c.Follows P τ es' os ∧
        c.RepE e ((sgn (os.foldl c.turn τ) * d) • P)
  | [], [], _, h => h.elim
  | [], [o], _, h => by
    cases o <;> first | exact h.elim | exact ⟨[], _, rfl, trivial, h.1⟩
  | [], o :: o' :: _, _, h => by
    cases o <;> first | exact h.elim | (cases o' <;> exact h.2.elim)
  | _ :: _, [], _, h => h.elim
  | o :: os, e :: es, τ, h => by
    cases o <;> cases e <;> try exact h.elim
    · obtain ⟨es', e, rfl, a, b⟩ := follows_append_add c P d os es _ h
      exact ⟨.dbl :: es', e, rfl, a, b⟩
    · obtain ⟨es', e, rfl, a, b⟩ := follows_append_add c P d os es _ h.2
      exact ⟨.add _ :: es', e, rfl, ⟨h.1, a⟩, b⟩
    · obtain ⟨es', e, rfl, a, b⟩ := follows_append_add c P d os es _ h.2
      exact ⟨.dblAdd _ :: es', e, rfl, ⟨h.1, a⟩, b⟩

/-- STATUS: For odd `n`, under the size condition `windowsFit`, and every odd `K` up to the bound, the
exceptional ones included, the program reaches its last addition with the finite accumulator `K P - d P`
and the entry `d P`, both with the current sign. (By `window_last`, a last step that is right for equal
operands too then serves all `K ≠ n`.) -/
theorem PointChain.before_last {S E : Type*} (c : PointChain G S E) (hP : addOrderOf P = n) (hn : n % 2 = 1)
    {w B K : ℕ} (hodd : K % 2 = 1) (hK : K ≤ B) (ws : List ℕ)
    (hfit : windowsFit n B (ws ++ [w]) = true) {es : List (Op E)} {τ : Bool} {s₀ : S}
    (hf : c.Follows P τ es (oddOps K (ws ++ [w])))
    (h0 : c.Rep s₀ ((sgn τ * oddPrefix K (ws ++ [w]).sum) • P)) :
    ∃ es' e τ', es = es' ++ [.add e] ∧
      c.Rep (es'.foldl c.step s₀) ((sgn τ' * (K - oddDigit K 0 w)) • P) ∧
      c.RepE e ((sgn τ' * oddDigit K 0 w) • P) ∧ (sgn τ' * (K - oddDigit K 0 w)) • P ≠ 0 ∧
      (τ' ^^ c.negAdd) = (oddOps K (ws ++ [w])).foldl c.turn τ := by
  obtain ⟨os, e1, e2, e3, e4⟩ := oddOps_init_ok hn hodd hK w ws hfit
  have e5 := oddPrefix_step K 0 w
  rw [oddPrefix_zero hodd, Nat.zero_add] at e5
  rw [e1] at hf ⊢
  obtain ⟨es', e, rfl, a, b⟩ := c.follows_append_add P _ os es τ hf
  have := c.run hP os es' τ _ s₀ e2 a h0
  rw [e3] at this
  refine ⟨es', e, os.foldl c.turn τ, rfl, ?_, b, ?_, by rw [List.foldl_append]; rfl⟩ <;>
    rw [← eq_sub_of_add_eq e5.symm]
  · exact this
  · exact (nzMod_iff hP _).1 ((e4.two_pow_mul hn w).sgn_mul _)

/-- STATUS: The scalar zero.  If the addition also gives the point at infinity for opposite finite points, then
for `K = n` (that is `k = 0`) the program ends at the point at infinity. -/
theorem PointChain.mul_windows_zero {S E : Type*} (c : PointChain G S E) (hP : addOrderOf P = n) (hn : n % 2 = 1)
    (hopp : ∀ {s e A}, c.Rep s A → c.RepE e (-A) → A ≠ 0 → c.Rep (c.add s e) 0)
    {w B : ℕ} (hB : n ≤ B) (ws : List ℕ) (hfit : windowsFit n B (ws ++ [w]) = true)
    {es : List (Op E)} {τ : Bool} {s₀ : S} (hf : c.Follows P τ es (oddOps n (ws ++ [w])))
    (h0 : c.Rep s₀ ((sgn τ * oddPrefix n (ws ++ [w]).sum) • P)) : c.Rep (es.foldl c.step s₀) 0 := by
  obtain ⟨os, e1, e2, e3, e4⟩ := oddOps_init_ok hn hn hB w ws hfit
  rw [e1] at hf
  obtain ⟨es', e, rfl, a, b⟩ := c.follows_append_add P _ os es τ hf
  have := c.run hP os es' τ _ s₀ e2 a h0
  rw [e3] at this
  rw [List.foldl_append]
  refine hopp this ?_ ((nzMod_iff hP _).1 ((e4.two_pow_mul hn w).sgn_mul _))
  rw [← neg_smul, ← zsmul_congr hP (a := sgn (os.foldl c.turn τ) * oddDigit n 0 w)]
  · exact b
  · have := oddPrefix_step n 0 w
    rw [oddPrefix_zero hn, Nat.zero_add] at this
    exact ⟨sgn (os.foldl c.turn τ), by rw [this]; ring⟩

theorem fusedFit_pos {n B : ℕ} : ∀ {ws : List ℕ}, fusedFit n B ws = true → ∀ w ∈ ws, 1 ≤ w
  | [], _ => by simp
  | [w], h => by simp [fusedFit] at h ⊢; omega
  | w :: w' :: ws, h => by
    simp only [fusedFit, Bool.and_eq_true, decide_eq_true_eq] at h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · omega
    · exact fusedFit_pos h.2 v hv

/-- STATUS: With steps `2 R + T` by way of `R + T`: under the size condition `fusedFit`, an implementation
of the steps (`PointChain`) that starts at the top digit and follows the windows of an odd `K ≠ n` up to
the bound ends at `K P`, up to the sign that its steps have turned. -/
theorem PointChain.mul_windows_fused {S E : Type*} (c : PointChain G S E) (hP : addOrderOf P = n)
    (hn : n % 2 = 1) {w B K : ℕ} (hodd : K % 2 = 1) (hK : K ≤ B) (hKn : K ≠ n) (ws : List ℕ)
    (hfit : fusedFit n B (ws ++ [w]) = true) {es : List (Op E)} {τ : Bool} {s₀ : S}
    (hf : c.Follows P τ es (oddOpsFused K (ws ++ [w])))
    (h0 : c.Rep s₀ ((sgn τ * oddPrefix K (ws ++ [w]).sum) • P)) :
    c.Rep (es.foldl c.step s₀) ((sgn ((oddOpsFused K (ws ++ [w])).foldl c.turn τ) * K) • P) := by
  have := c.run hP _ es τ _ s₀ ((oddOpsFused_ok_iff hn hodd hK w ws hfit).2 hKn) hf h0
  rwa [oddOpsFused_val _ _ (fusedFit_pos hfit), oddPrefix_zero hodd] at this

end Group

/-- STATUS: For odd `n > 2 ^ (w + 1)` the scalar for which the last addition is a doubling lies in `(n,
2 n)` if bit `w` of `n` is clear and in `(0, n)` if it is set, so that the other range does not contain
it. -/
theorem one_range_is_clean {n w : ℕ} (hn : n % 2 = 1) (hw : 1 ≤ w) (h : 2 ^ (w + 1) < n) :
    (n % 2 ^ (w + 1) < 2 ^ w ∧ n < badScalar n w ∧ badScalar n w < 2 * n) ∨
    (2 ^ w < n % 2 ^ (w + 1) ∧ 0 < badScalar n w ∧ badScalar n w < n) := by
  obtain ⟨a, b, c, d⟩ := badScalar_spec hn hw
  have : badScalar n w ≤ n + 2 ^ (w + 1) := Nat.sub_le _ _
  have e : badScalar n w ≠ 2 * n := by omega
  rcases Nat.lt_or_gt_of_ne b with h' | h'
  · exact .inr ⟨c.1 h', by omega, h'⟩
  · exact .inl ⟨d.1 h', h', by omega⟩

/-! ## The two curves -/

/-- STATUS: The exceptional scalar minus `n`, for the widths 2 to 11, on P-521 and on P-384. -/
theorem badScalar_table :
    (List.range' 2 10).map (fun w => (badScalar params521.n w : ℤ) - params521.n)
      = [6, -2, 14, 46, 110, 238, 494, 1006, -18, 2030] ∧
    (List.range' 2 10).map (fun w => (badScalar params384.n w : ℤ) - params384.n)
      = [2, 10, -6, -38, -102, 26, -230, 282, 1306, -742] := by decide +kernel

/-- STATUS: P-521: the exceptional scalar of the last addition is above `n` for the widths 4 to 9, and is
`n - 18` for width 10. -/
theorem badScalar_521 :
    (∀ w ∈ [4, 5, 6, 7, 8, 9], params521.n % 2 ^ (w + 1) < 2 ^ w ∧
      badScalar params521.n w = params521.n + 2 ^ (w + 1) - 18) ∧
    2 ^ 10 < params521.n % 2 ^ 11 ∧ badScalar params521.n 10 = params521.n - 18 := by decide +kernel

/-- STATUS: P-384: the exceptional scalar is `n - 6`, `n - 38`, `n - 102` for the widths 4, 5, 6, it is
`n - 230` for width 8, and above `n` for the widths 7, 9 and 10. -/
theorem badScalar_384 :
    (∀ w ∈ [4, 5, 6, 8], 2 ^ w < params384.n % 2 ^ (w + 1)) ∧
    (∀ w ∈ [7, 9, 10], params384.n % 2 ^ (w + 1) < 2 ^ w) ∧
    badScalar params384.n 4 = params384.n - 6 ∧ badScalar params384.n 5 = params384.n - 38 ∧
    badScalar params384.n 6 = params384.n - 102 ∧ badScalar params384.n 8 = params384.n - 230 := by
  decide +kernel

end NistP
