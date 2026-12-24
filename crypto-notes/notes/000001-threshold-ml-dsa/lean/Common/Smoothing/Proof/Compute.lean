import Common.Smoothing.Proof.Sound
/-! # The certificate, computed

`certified v1 v2 k` builds the rows for two variances and checks them, so one evaluation proves a bound `2^-k` on the mean
of the error term. Only the check matters for soundness. -/
namespace Common.Smoothing

/-- Evaluates `x` before it is used. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := match x with | 0 => k 0 | n + 1 => k (n + 1)
theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl

/-- The largest `r + t` with `t < 2^bits` and `(r + t)^e ≤ X`, bit by bit. -/
def rootBelow (e X : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | b + 1, r => force (if (r + 2 ^ b) ^ e ≤ X then r + 2 ^ b else r) (rootBelow e X b)
/-- The largest `e + t` with `t < 2^bits` and `2^(e + t) ≤ x`. -/
def logBelow (x : ℕ) : ℕ → ℕ → ℕ
  | 0, e => e
  | b + 1, e => force (if 2 ^ (e + 2 ^ b) ≤ x then e + 2 ^ b else e) (logBelow x b)
/-- The excess of a bound over 1, in units of `2^-1300`, rounded up. -/
def units (x : ℚ) : ℕ := ((x - 1) * 2 ^ 1300).ceil.toNat
/-- Reverses a list and passes it on. -/
def turn : List Row → List Row → (List Row → Bool) → Bool
  | [], acc, k => k acc
  | r :: l, acc, k => turn l (r :: acc) k
/-- Builds the rows from `d` on, each with the best of the three bounds, and passes them to `k`. -/
def build (U P : ℚ) : ℕ → ℕ → Row → List Row → (List Row → Bool) → Bool
  | 0, _, _, acc, k => turn acc [] k
  | fuel + 1, d, prev, acc, k =>
    force (min (3600 * U).floor.toNat (rootBelow 256 (q ^ (2 * (256 - d))) 46 0)) fun r2 =>
    force (r2 * 256 / U).floor.toNat fun tn =>
    force (if tn < 65536 then 0 else (Row.f ⟨1, 0, 0, r2, tn, 0⟩ U).floor.toNat) fun n =>
    force (units (P ^ d * Wq)) fun x0 =>
    force (if tn < 65536 then x0 else
      let K := Row.K ⟨1, 0, 0, r2, tn, n⟩ U; if K < 1 then units (1 / (1 - K)) else x0) fun x1 =>
    force (if d = 0 then x0 else units (q * prev.val)) fun x2 =>
    force (min x0 (min x1 x2)) fun x =>
    force (if x = x0 then 0 else if x = x1 then 1 else 2) fun tag =>
    force (logBelow x 13 0 - 60) fun ep => force (x / 2 ^ ep + 1) fun m => force (d + 1) fun d' =>
    build U P fuel d' ⟨tag, m, ep, r2, tn, n⟩ (⟨tag, m, ep, r2, tn, n⟩ :: acc) k
/-- The rows for the variance `v`, with the bound `U` on the dual variance and `P` on `√(2π U)`, checked and passed on. -/
def rowsFor (v : ℚ) (k : List Row → Bool) : Bool :=
  force (max 10000 (70231389093889000 / (4 * (3141592 / 1000000) ^ 2 * v)).ceil.toNat) fun u =>
  force (rootBelow 2 (2 * 3141593000 * u) 40 0 + 1) fun p =>
  decide (70231389093889 ≤ (u / 1000 : ℚ) * (4 * (3141592 / 1000000) ^ 2 * v)) &&
    build (u / 1000) (p / 1000000 * (1 + 1 / 1000000000)) 257 0 default [] fun L =>
      blockOK (u / 1000) (p / 1000000) L && k L
/-- The test that the mean of the error term at the variances `v1` and `v2` is at most `2^-k`. -/
def certified (v1 v2 : ℚ) (k : ℕ) : Bool :=
  rowsFor v1 fun L1 => rowsFor v2 fun L2 => decide (total L1 L2 ≤ 1 / 2 ^ k)

theorem turn_sound : ∀ {l acc k}, turn l acc k = true → ∃ L, k L = true
  | [], _, _, h => ⟨_, h⟩
  | _ :: l, _, _, h => turn_sound (l := l) h
theorem build_sound {U P : ℚ} : ∀ {fuel d prev acc k}, build U P fuel d prev acc k = true → ∃ L, k L = true
  | 0, _, _, _, _, h => turn_sound h
  | fuel + 1, _, _, _, _, h => by
    simp only [build, force_eq] at h
    exact build_sound (fuel := fuel) h
theorem rowsFor_sound {v : ℚ} {k : List Row → Bool} (hv : 0 < v) (h : rowsFor v k = true) :
    ∃ (U P : ℚ) (L : List Row), dualVar v ≤ U ∧ blockOK U P L = true ∧ k L = true := by
  simp only [rowsFor, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨L, hL⟩ := build_sound h.2
  rw [Bool.and_eq_true] at hL
  have key : ∀ U : ℚ, 70231389093889 ≤ U * (4 * (3141592 / 1000000) ^ 2 * v) →
      (70231389093889 : ℝ) ≤ U * (4 * 3.141592 ^ 2 * v) := fun U h => by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    rwa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num]
  exact ⟨_, _, L, dualVar_le (by exact_mod_cast hv) (by positivity) (key _ h.1), hL⟩

theorem certified_sound {v1 v2 : ℚ} {k : ℕ} (h1 : 0 < v1) (h2 : 0 < v2) (h : certified v1 v2 k = true) :
    avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ k := by
  obtain ⟨U1, P1, L1, a1, b1, h⟩ := rowsFor_sound h1 h
  obtain ⟨U2, P2, L2, a2, b2, h⟩ := rowsFor_sound h2 h
  exact finish (by exact_mod_cast h1) (by exact_mod_cast h2) a1 a2 b1 b2 (of_decide_eq_true h)

end Common.Smoothing
