import Mathlib
/-! The chains of table.rs, and the last position of an item in a list. -/
namespace Sylvanite.Tok

/-- One more than the last index below `n` whose bucket `f` is `b`, or 0. -/
def link (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if f n = b then n + 1 else link f b n

theorem link_le (f : ℕ → ℕ) (b n : ℕ) : link f b n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => unfold link; split <;> omega

theorem link_congr {f g : ℕ → ℕ} (b : ℕ) {n : ℕ} (h : ∀ i < n, f i = g i) : link f b n = link g b n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold link; rw [h n (by omega), ih fun i hi => h i (by omega)]

theorem link_bucket {f : ℕ → ℕ} {b n : ℕ} (h : link f b n ≠ 0) : f (link f b n - 1) = b := by
  induction n with
  | zero => exact absurd rfl h
  | succ n ih =>
    unfold link at h ⊢
    split
    · simpa
    · rename_i g; rw [if_neg g] at h; exact ih h

theorem link_skip {f : ℕ → ℕ} {b n i : ℕ} (h : link f b n ≤ i) (hi : i < n) : f i ≠ b := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold link at h
    split at h
    · omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | rfl
      · exact ih h g
      · assumption

/-- The optional index is the last at which `l` holds `x`, or none when `x` is not in `l`. -/
def IsLast {α : Type} (l : List α) (x : α) : Option ℕ → Prop
  | none => x ∉ l
  | some i => l[i]? = some x ∧ ∀ j > i, l[j]? ≠ some x

theorem IsLast.mem_iff {α : Type} {l : List α} {x : α} {r : Option ℕ} (h : IsLast l x r) : r.isSome ↔ x ∈ l := by
  cases r with
  | none => simpa [IsLast] using h
  | some i => simpa using List.mem_of_getElem? h.1

end Sylvanite.Tok
