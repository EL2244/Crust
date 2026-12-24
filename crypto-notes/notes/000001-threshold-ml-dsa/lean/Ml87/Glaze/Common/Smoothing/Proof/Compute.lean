import Ml87.Glaze.Common.Smoothing.Proof.Sound
-- A copy of `Common.Smoothing.Proof.Compute`, cut to what is used here, with no constant changed.
/-! # The certificate, computed -/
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
theorem turn_sound : ∀ {l acc k}, turn l acc k = true → ∃ L, k L = true
  | [], _, _, h => ⟨_, h⟩
  | _ :: l, _, _, h => turn_sound (l := l) h
theorem build_sound {U P : ℚ} : ∀ {fuel d prev acc k}, build U P fuel d prev acc k = true → ∃ L, k L = true
  | 0, _, _, _, _, h => turn_sound h
  | fuel + 1, _, _, _, _, h => by
    simp only [build, force_eq] at h
    exact build_sound (fuel := fuel) h
end Common.Smoothing
