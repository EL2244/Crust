import NistP.Scalar.WindowChain

/-!
# Windows of signed odd digits: the exceptional scalars

`K` is odd, `n` is odd.  Before the digit `d` at bit `p` is added the accumulator is `2 ^ w A`, with `A` the
value of the digits above.  Only the last addition (`p = 0`) can be exceptional: the operands are
opposite for `K = n` and equal for one scalar, `badScalar n w`, which lies below `n` exactly if bit `w` of
`n` is set.  With the last doubling and the addition fused, that is with `2 R + T` made by way of `R + T`
(`DblAddOk`), there is no such scalar as long as `K` stays away from `2 n` (`fused_fails_near_2n`).

That only the last addition can be exceptional is in the proof of Proposition 1 of Bos, Costello, Longa and
Naehrig, "Selecting elliptic curves for cryptography" (ePrint 2014/130), and is Theorem 1 of Agievich,
"Constant-time conditions for left-to-right scalar multiplication" (ePrint 2026/1881); that a clear bit `w`
suffices is Example 2 there.  A comment in AWS-LC (`crypto/fipsmodule/ec/p384.c`) proves both directions.
-/
namespace NistP

section Step
variable {n B K p w : ℕ}

private theorem facts (K p : ℕ) (hw : 1 ≤ w) :
    ∃ A d S W : ℤ, A = oddPrefix K (p + w) ∧ d = oddDigit K p w ∧ S = oddPrefix K p ∧ W = 2 ^ w ∧
      S = W * A + d ∧ 1 ≤ A ∧ A ≤ W * A ∧ W ≤ W * A ∧ -W < d ∧ d < W ∧ d % 2 = 1 ∧ S % 2 = 1 ∧
      (2 : ℤ) ^ (w + 1) = 2 * W := by
  have hA : (1 : ℤ) ≤ oddPrefix K (p + w) := by exact_mod_cast oddPrefix_pos K (p + w)
  have hW : (1 : ℤ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  have hd := abs_lt.1 (oddDigit_abs_lt K p w)
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, oddPrefix_step K p w, hA, by nlinarith, by nlinarith,
    hd.1, hd.2, oddDigit_odd K p hw, by exact_mod_cast oddPrefix_odd K p, by ring⟩

/-- STATUS: A window whose numbers stay below `n` is not exceptional: the accumulator before the
doublings is finite and the addition is of points neither infinite, equal nor opposite. -/
theorem window_small (hw : 1 ≤ w) (hK : K ≤ B) (h : B >>> p + 2 ^ (w + 1) < n) :
    NzMod n (oddPrefix K (p + w)) ∧
      AddOkZ n (2 ^ w * oddPrefix K (p + w)) (oddDigit K p w) := by
  obtain ⟨A, d, S, W, hA, hd, hS, hW, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := facts K p hw
  have hle : S ≤ (B >>> p : ℕ) + 1 := by rw [hS]; exact_mod_cast oddPrefix_le_of_le hK p
  have hn : ((B >>> p : ℕ) : ℤ) + 2 ^ (w + 1) < n := by exact_mod_cast h
  rw [← hA, ← hd, ← hW]
  generalize W * A = X at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)

theorem badScalar_cast (n w : ℕ) :
    (badScalar n w : ℤ) = n + 2 ^ (w + 1) - 2 * (n % 2 ^ (w + 1) : ℕ) := by
  have h1 := Nat.mod_le n (2 ^ (w + 1))
  have h2 := Nat.mod_lt n (show 2 ^ (w + 1) > 0 by positivity)
  rw [badScalar, Nat.cast_sub (by omega)]; push_cast; ring

/-- `K - 2 d = n` for the lowest digit `d` of `K` has one solution. -/
theorem sub_two_digit_eq_iff (hn : n % 2 = 1) (hK : K % 2 = 1) :
    (K : ℤ) - 2 * oddDigit K 0 w = n ↔ K = badScalar n w := by
  rw [← Nat.cast_inj (R := ℤ), badScalar_cast, oddDigit, oddPrefix_zero hK]
  have hM : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  have hpos : 0 < 2 ^ (w + 1) := by positivity
  have hr : n % 2 ^ (w + 1) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ ⟨_, hM⟩]; exact hn
  have hs : K % 2 ^ (w + 1) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ ⟨_, hM⟩]; exact hK
  have hKm := Nat.mod_lt K hpos
  have hnm := Nat.mod_lt n hpos
  have hKd := Nat.div_add_mod K (2 ^ (w + 1))
  have hnd := Nat.div_add_mod n (2 ^ (w + 1))
  have hc : ((2 : ℤ) ^ (w + 1)) = ((2 ^ (w + 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [hc]
  constructor
  · intro h
    have : n = (2 ^ (w + 1) - K % 2 ^ (w + 1)) + 2 ^ (w + 1) * (K / 2 ^ (w + 1)) := by omega
    have : n % 2 ^ (w + 1) = 2 ^ (w + 1) - K % 2 ^ (w + 1) := by
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    have : K = (2 ^ (w + 1) - n % 2 ^ (w + 1)) + 2 ^ (w + 1) * (n / 2 ^ (w + 1)) := by omega
    have : K % 2 ^ (w + 1) = 2 ^ (w + 1) - n % 2 ^ (w + 1) := by
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- STATUS: The last window, for odd `n` and odd `K ≤ B` with `2 ^ w < n`, `B / 2 ^ w + 1 < n` and `B +
2 ^ (w + 1) < 3 n`: the accumulator before the doublings and the entry are finite; the operands of the
addition are opposite exactly for `K = n` and equal exactly for `K = badScalar n w`. -/
theorem window_last (hn : n % 2 = 1) (hodd : K % 2 = 1) (hw : 1 ≤ w) (hK : K ≤ B) (h1 : 2 ^ w < n)
    (h2 : B >>> w + 1 < n) (h3 : B + 2 ^ (w + 1) < 3 * n) :
    NzMod n (oddPrefix K w) ∧ NzMod n (oddDigit K 0 w) ∧
      ((n : ℤ) ∣ 2 ^ w * oddPrefix K w + oddDigit K 0 w ↔ K = n) ∧
      ((n : ℤ) ∣ 2 ^ w * oddPrefix K w - oddDigit K 0 w ↔ K = badScalar n w) := by
  obtain ⟨A, d, S, W, hA, hd, hS, hW, e, g1, g2, g3, g4, g5, g6, g7, g8⟩ := facts K 0 hw
  rw [Nat.zero_add] at hA
  rw [oddPrefix_zero hodd] at hS
  have hle : A ≤ (B >>> w : ℕ) + 1 := by rw [hA]; exact_mod_cast oddPrefix_le_of_le hK w
  have k1 : (2 : ℤ) ^ w < n := by exact_mod_cast h1
  have k2 : ((B >>> w : ℕ) : ℤ) + 1 < n := by exact_mod_cast h2
  have k3 : (B : ℤ) + 2 ^ (w + 1) < 3 * n := by exact_mod_cast h3
  rw [← sub_two_digit_eq_iff hn hodd, ← hA, ← hd, ← hW]
  generalize W * A = X at *
  refine ⟨nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega),
    nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega), ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := eq_of_odd_dvd (by omega) (by rw [abs_lt]; constructor <;> omega) h
    omega
  · exact ⟨1, by omega⟩
  · have := eq_of_odd_dvd (by omega) (by rw [abs_lt]; constructor <;> omega) h
    omega
  · exact ⟨1, by omega⟩

theorem window_last_ok_iff (hn : n % 2 = 1) (hodd : K % 2 = 1) (hw : 1 ≤ w) (hK : K ≤ B)
    (h1 : 2 ^ w < n) (h2 : B >>> w + 1 < n) (h3 : B + 2 ^ (w + 1) < 3 * n) :
    AddOkZ n (2 ^ w * oddPrefix K w) (oddDigit K 0 w) ↔ K ≠ n ∧ K ≠ badScalar n w := by
  obtain ⟨a, b, c, d⟩ := window_last hn hodd hw hK h1 h2 h3
  exact ⟨fun h => ⟨fun e => h.2.2.2 (c.2 e), fun e => h.2.2.1 (d.2 e)⟩,
    fun h => ⟨a.two_pow_mul hn w, b, fun e => h.2 (d.1 e), fun e => h.1 (c.1 e)⟩⟩

/-- STATUS: For odd `n` and `w ≥ 1` the number `badScalar n w` is odd and is not `n`; it is below `n`
exactly if bit `w` of `n` is set. -/
theorem badScalar_spec (hn : n % 2 = 1) (hw : 1 ≤ w) :
    badScalar n w % 2 = 1 ∧ badScalar n w ≠ n ∧
      (badScalar n w < n ↔ 2 ^ w < n % 2 ^ (w + 1)) ∧ (n < badScalar n w ↔ n % 2 ^ (w + 1) < 2 ^ w) := by
  have hM : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  have h1 := Nat.mod_le n (2 ^ (w + 1))
  have h2 := Nat.mod_lt n (show 2 ^ (w + 1) > 0 by positivity)
  have hr : n % 2 ^ (w + 1) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ ⟨_, hM⟩]; exact hn
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hv : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  unfold badScalar
  omega

/-- The addition `R + T` inside a fused step, `R = 2 ^ (w - 1) A`: `R` is even and about half the sum. -/
theorem fused_half (hw : 2 ≤ w) (hK : K ≤ B) (h : (B >>> p) / 2 + 2 ^ (w + 1) < n) :
    NzMod n (oddPrefix K (p + w)) ∧
      AddOkZ n (2 ^ (w - 1) * oddPrefix K (p + w)) (oddDigit K p w) := by
  obtain ⟨A, d, S, W, hA, hd, hS, hW, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    facts K p (show 1 ≤ w by omega)
  have hle : S ≤ (B >>> p : ℕ) + 1 := by rw [hS]; exact_mod_cast oddPrefix_le_of_le hK p
  have hn : (((B >>> p) / 2 : ℕ) : ℤ) + 2 ^ (w + 1) < n := by exact_mod_cast h
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hV : (1 : ℤ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have e1 : (2 : ℤ) ^ (v + 2 - 1) * A = 2 * (2 ^ v * A) := by
    rw [show v + 2 - 1 = v + 1 by omega]; ring
  have e2 : W * A = 4 * (2 ^ v * A) := by rw [hW]; ring
  have e3 : A ≤ 2 ^ v * A := by nlinarith
  rw [← hA, ← hd, e1]
  rw [e2] at e h2 h3
  generalize (2 : ℤ) ^ v * A = X at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)

theorem fused_sum (K p : ℕ) (hw : 1 ≤ w) :
    2 * ((2 : ℤ) ^ (w - 1) * oddPrefix K (p + w)) + oddDigit K p w = oddPrefix K p := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [oddPrefix_step K p (v + 1), Nat.add_sub_cancel]; ring

/-- STATUS: A window of width at least two whose last step is `2 R + T` by way of `R + T` is not
exceptional if its sum stays below `n - 2 ^ (w + 1)`. -/
theorem fused_small (hw : 2 ≤ w) (hK : K ≤ B) (h : B >>> p + 2 ^ (w + 1) < n) :
    NzMod n (oddPrefix K (p + w)) ∧
      DblAddOkZ n (2 ^ (w - 1) * oddPrefix K (p + w)) (oddDigit K p w) := by
  obtain ⟨a, b⟩ := fused_half (p := p) (n := n) hw hK
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self _ _) _) h)
  refine ⟨a, b, ?_⟩
  rw [fused_sum K p (by omega)]
  have h1 := oddPrefix_le_of_le hK p
  have h2 := oddPrefix_pos K p
  have h3 : 0 < 2 ^ (w + 1) := by positivity
  exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)

/-- STATUS: The last window with `2 R + T` by way of `R + T`, for width at least two and odd `K` below
`2 n - 2 ^ (w + 2)`: `R` and `T` are finite, neither equal nor opposite, and `2 R + T` is the point at
infinity exactly for `K = n`. -/
theorem fused_last (hodd : K % 2 = 1) (hw : 2 ≤ w) (hK : K ≤ B)
    (h : B >>> 1 + 2 ^ (w + 1) < n) (h3 : B < 3 * n) :
    NzMod n (oddPrefix K w) ∧ AddOkZ n (2 ^ (w - 1) * oddPrefix K w) (oddDigit K 0 w) ∧
      (DblAddOkZ n (2 ^ (w - 1) * oddPrefix K w) (oddDigit K 0 w) ↔ K ≠ n) := by
  obtain ⟨a, b⟩ := fused_half (p := 0) (n := n) hw hK (by simpa [Nat.shiftRight_eq_div_pow] using h)
  have e := fused_sum (w := w) K 0 (by omega)
  rw [Nat.zero_add] at a b e
  rw [oddPrefix_zero hodd] at e
  refine ⟨a, b, fun h e' => h.2 (by rw [e, e']), fun h => ⟨b, fun hd => h ?_⟩⟩
  rw [e] at hd
  have := eq_of_odd_dvd (by omega) (by rw [abs_lt]; constructor <;> omega) hd
  omega

end Step

/-! ## Whole chains, with windows of any widths -/

theorem oddOps_val (K : ℕ) (ws : List ℕ) :
    (oddOps K ws).foldl Op.val (oddPrefix K ws.sum) = oddPrefix K 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [oddOps, List.foldl_append, foldl_replicate_dbl, List.foldl_cons, Op.val, List.sum_cons,
      add_comm w, ← oddPrefix_step, ih]

theorem oddOpsFused_val (K : ℕ) (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w) :
    (oddOpsFused K ws).foldl Op.val (oddPrefix K ws.sum) = oddPrefix K 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [oddOpsFused, List.foldl_append, foldl_replicate_dbl, List.foldl_cons, Op.val, List.sum_cons,
      add_comm w, fused_sum K _ (h w (by simp)), ih fun v hv => h v (by simp [hv])]

/-- The digits of the chain are odd and fit a table for the widest window. -/
theorem mem_oddOps {K W : ℕ} {d : ℤ} : ∀ {ws : List ℕ}, (∀ w ∈ ws, 1 ≤ w ∧ w ≤ W) →
    .add d ∈ oddOps K ws ∨ .dblAdd d ∈ oddOps K ws → d % 2 = 1 ∧ |d| < 2 ^ W
  | [], _, h => by simp [oddOps] at h
  | w :: ws, hw, h => by
    have hw' := hw w (by simp)
    simp only [oddOps, List.mem_append, List.mem_replicate, List.mem_cons, reduceCtorEq, and_false,
      false_or, Op.add.injEq] at h
    rcases h with (rfl | h) | h
    · exact ⟨oddDigit_odd _ _ hw'.1,
        (oddDigit_abs_lt _ _ _).trans_le (pow_le_pow_right₀ (by norm_num) hw'.2)⟩
    · exact mem_oddOps (fun v hv => hw v (by simp [hv])) (.inl h)
    · exact mem_oddOps (fun v hv => hw v (by simp [hv])) (.inr h)

theorem not_mem_oddOps {K : ℕ} {d : ℤ} : ∀ {ws : List ℕ}, .dblAdd d ∉ oddOps K ws
  | [] => by simp [oddOps]
  | w :: ws => by simp [oddOps, not_mem_oddOps (ws := ws)]

/-- A chain without exceptions has none in any of its windows. -/
theorem oddOps_window {n K v : ℕ} (hv : 1 ≤ v) {post : List ℕ} : ∀ {pre : List ℕ},
    ChainOk n (oddPrefix K (pre ++ v :: post).sum) (oddOps K (pre ++ v :: post)) →
      NzMod n (oddPrefix K (post.sum + v)) ∧
        AddOkZ n (2 ^ v * oddPrefix K (post.sum + v)) (oddDigit K post.sum v)
  | [], h => by
    rw [List.nil_append, oddOps, chainOk_append, foldl_replicate_dbl, List.sum_cons, add_comm v] at h
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hv
    exact ⟨h.1.1, h.2.1⟩
  | u :: pre, h => by
    rw [List.cons_append, oddOps, chainOk_append, foldl_replicate_dbl, List.sum_cons, add_comm u,
      ChainOk, Op.val, ← oddPrefix_step] at h
    exact oddOps_window hv h.2.2

/-- STATUS: The complete list of exceptions of a window method with odd digits, for odd `n` and windows
of any widths that meet the size condition `windowsFit`: the chain for the odd scalar `K` has no
exceptional step exactly if `K` is neither `n` nor `badScalar n w`, `w` the width of the lowest window.
-/
theorem oddOps_ok_iff {n B K : ℕ} (hn : n % 2 = 1) (hodd : K % 2 = 1) (hK : K ≤ B) (w : ℕ) :
    ∀ ws : List ℕ, windowsFit n B (ws ++ [w]) = true →
      (ChainOk n (oddPrefix K (ws ++ [w]).sum) (oddOps K (ws ++ [w])) ↔ K ≠ n ∧ K ≠ badScalar n w)
  | [], h => by
    simp only [List.nil_append, windowsFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hw, h1⟩, h2⟩, h3⟩ := h
    rw [← window_last_ok_iff hn hodd hw hK h1 h2 h3]
    have := chainOk_replicate_dbl hn w (window_last hn hodd hw hK h1 h2 h3).1
    simp [oddOps, chainOk_append, this, foldl_replicate_dbl, ChainOk, Op.Ok]
  | v :: ws, h => by
    obtain ⟨w', ws', e⟩ : ∃ w' ws', ws ++ [w] = w' :: ws' := by cases ws <;> exact ⟨_, _, rfl⟩
    rw [List.cons_append, e] at h
    simp only [windowsFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, h1⟩, h2⟩ := h
    rw [← e] at h1 h2
    rw [← oddOps_ok_iff hn hodd hK w ws h2, List.cons_append]
    generalize ws ++ [w] = l at *
    obtain ⟨a, b⟩ := window_small hw hK h1
    have := chainOk_replicate_dbl hn v a
    rw [oddOps, chainOk_append, foldl_replicate_dbl, List.sum_cons, add_comm v, ChainOk, Op.val,
      ← oddPrefix_step]
    simp only [this, Op.Ok, b, true_and]

/-- STATUS: For odd `n`, under the size condition `windowsFit`, and for every odd `K` up to the bound
(`n` and `badScalar n w` included), no step before the last addition is exceptional, and the accumulator
is then `2 ^ w` times the value of the digits above the lowest. -/
theorem oddOps_init_ok {n B K : ℕ} (hn : n % 2 = 1) (hodd : K % 2 = 1) (hK : K ≤ B) (w : ℕ) :
    ∀ ws : List ℕ, windowsFit n B (ws ++ [w]) = true →
      ∃ os, oddOps K (ws ++ [w]) = os ++ [.add (oddDigit K 0 w)] ∧
        ChainOk n (oddPrefix K (ws ++ [w]).sum) os ∧
        os.foldl Op.val (oddPrefix K (ws ++ [w]).sum) = 2 ^ w * oddPrefix K w ∧
        NzMod n (oddPrefix K w)
  | [], h => by
    simp only [List.nil_append, windowsFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hw, h1⟩, h2⟩, h3⟩ := h
    have := chainOk_replicate_dbl hn w (window_last hn hodd hw hK h1 h2 h3).1
    exact ⟨List.replicate w .dbl, by simp [oddOps], by simpa using this,
      by simp [foldl_replicate_dbl], (window_last hn hodd hw hK h1 h2 h3).1⟩
  | v :: ws, h => by
    obtain ⟨w', ws', e⟩ : ∃ w' ws', ws ++ [w] = w' :: ws' := by cases ws <;> exact ⟨_, _, rfl⟩
    rw [List.cons_append, e] at h
    simp only [windowsFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, h1⟩, h2⟩ := h
    rw [← e] at h1 h2
    obtain ⟨os, e1, e2, e3, e4⟩ := oddOps_init_ok hn hodd hK w ws h2
    rw [List.cons_append]
    generalize ws ++ [w] = l at *
    obtain ⟨a, b⟩ := window_small hw hK h1
    have := chainOk_replicate_dbl hn v a
    refine ⟨List.replicate v .dbl ++ .add (oddDigit K l.sum v) :: os, by simp [oddOps, e1], ?_, ?_, e4⟩
    · rw [chainOk_append, foldl_replicate_dbl, List.sum_cons, add_comm v, ChainOk, Op.val,
        ← oddPrefix_step]
      exact ⟨this, b, e2⟩
    · rw [List.foldl_append, foldl_replicate_dbl, List.foldl_cons, Op.val, List.sum_cons, add_comm v,
        ← oddPrefix_step, e3]

/-- STATUS: The complete list of exceptions if each window ends with `2 R + T` by way of `R + T`, for
odd `n` and under the size condition `fusedFit` (which asks for widths of at least two): the chain for
the odd scalar `K` has no exceptional step exactly if `K ≠ n`. -/
theorem oddOpsFused_ok_iff {n B K : ℕ} (hn : n % 2 = 1) (hodd : K % 2 = 1) (hK : K ≤ B) (w : ℕ) :
    ∀ ws : List ℕ, fusedFit n B (ws ++ [w]) = true →
      (ChainOk n (oddPrefix K (ws ++ [w]).sum) (oddOpsFused K (ws ++ [w])) ↔ K ≠ n)
  | [], h => by
    simp only [List.nil_append, fusedFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, h1⟩, h3⟩ := h
    obtain ⟨a, -, c⟩ := fused_last hodd hw hK h1 h3
    rw [← c]
    have := chainOk_replicate_dbl hn (w - 1) a
    simp [oddOpsFused, chainOk_append, this, foldl_replicate_dbl, ChainOk, Op.Ok]
  | v :: ws, h => by
    obtain ⟨w', ws', e⟩ : ∃ w' ws', ws ++ [w] = w' :: ws' := by cases ws <;> exact ⟨_, _, rfl⟩
    rw [List.cons_append, e] at h
    simp only [fusedFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, h1⟩, h2⟩ := h
    rw [← e] at h1 h2
    rw [← oddOpsFused_ok_iff hn hodd hK w ws h2, List.cons_append]
    generalize ws ++ [w] = l at *
    obtain ⟨a, b⟩ := fused_small hw hK h1
    have := chainOk_replicate_dbl hn (v - 1) a
    rw [oddOpsFused, chainOk_append, foldl_replicate_dbl, List.sum_cons, add_comm v, ChainOk, Op.val,
      fused_sum K _ (by omega)]
    simp only [this, Op.Ok, b, true_and]

end NistP
