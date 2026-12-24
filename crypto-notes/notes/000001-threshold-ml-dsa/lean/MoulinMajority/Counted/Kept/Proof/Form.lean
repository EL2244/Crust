import Cost.Proof.Table
import Quantum.Proof.BaseServe
import MoulinMajority.Counted.Kept.Forgery
open Cost MoulinMajority.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit
open Cost.Data (code)
open Cost.Kept (Table value)

abbrev answers (a : Code) : Reduction := ⟨.id, a, .id, .id⟩
def callsOf (G : Setup) (j : ℕ) : Set (Val × ℕ × ℕ × ℕ) := {u | ∃ z : Call G, z.kind = j ∧ u = (code z, strings z)}
def Serves (G : Setup) (E : Library) (c : ℕ → ℕ) (b : ℕ) (below : Bool) (j : ℕ) (C : Chain) (a : Code) (φ : Shape) (v : Val) : Prop :=
  ∀ a' ≥ b, ∀ g,
    if j = 1 then Picked below a' g E C (fun _ => True) (answers a) φ (callsOf G j) (fun d => ends c a' g j 257 257 (Kept.perms d)) v
    else Chained below a' g E C (fun _ => True) (answers a) φ (callsOf G j) (takes c g j) (fun k ℓ d => ends c a' g j k ℓ (perms j d)) v
def Chain.size (C : Chain) : ℕ := C.step.size + C.fin.size + C.tab.size
def Row (c : ℕ → ℕ) (j : ℕ) (t e : List ℕ) : Prop :=
  (∀ i : Fin 2, c (128 + 2 * j + i) = t.getD i 0) ∧ ∀ i : Fin 15, c (144 + 16 * j + i) = e.getD i 0
section
variable {c : ℕ → ℕ} {j t₀ t₁ e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ : ℕ} {t e : List ℕ}
theorem Row.takes (h : Row c j [t₀, t₁] e) (g : ℕ) : Kept.takes c g j = t₀ + t₁ * (g + 1600) := by
  have h0 : c (128 + 2 * j) = t₀ := h.1 0
  have h1 : c (129 + 2 * j) = t₁ := (congrArg c (by simp; omega)).trans (h.1 1)
  rw [Kept.takes, h0, h1]
theorem Row.ends (h : Row c j t [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄]) (a g k ℓ p : ℕ) :
    Kept.ends c a g j k ℓ p = e₀ + e₁ * k + e₂ * ℓ.size + (e₃ + e₄ * a) * a +
      (if 2 < j ∧ 9 < p then 2 else 1) * (e₅ * g + e₆ * g * ((k + e₇) / 1088)) +
      (if k ≤ e₈ then (e₉ + e₁₀ * a) * a + e₁₁ * g else 0) + (e₁₂ + e₁₃ * a + e₁₄ * g) * (p - 1) := by
  have at' (i : Fin 15) (k : ℕ) (e : k = i := by rfl) : c (144 + 16 * j + k) = _ := (congrArg c (by omega)).trans (h.2 i)
  unfold Kept.ends; dsimp only
  simp only [at' 0 0, at' 1 1, at' 2 2, at' 3 3, at' 4 4, at' 5 5, at' 6 6, at' 7 7, at' 8 8, at' 9 9, at' 10 10, at' 11 11, at' 12 12,
    at' 13 13, at' 14 14]
  rfl
end

variable {x y z Λ n : ℕ}
theorem low_top (x : ℕ) : x % 2 ^ (1088 * blocks x) + 2 ^ (1088 * blocks x) * top x = x := Nat.mod_add_div ..
theorem size_top (x : ℕ) : (top x).size + 1088 * blocks x = x.size := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · simp [top, blocks]
  have s := Nat.size_pos.2 h
  have l : 1088 * blocks x ≤ x.size - 1 := Nat.mul_div_le ..
  have p : 0 < 2 ^ (1088 * blocks x) := by positivity
  have a : (top x).size ≤ x.size - 1088 * blocks x := Nat.size_le.2 ((Nat.div_lt_iff_lt_mul p).2 (by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact Nat.lt_size_self x))
  have b : x.size - 1 - 1088 * blocks x < (top x).size := Nat.lt_size.2 ((Nat.le_div_iff_mul_le p).2 (by
    rw [← pow_add, Nat.sub_add_cancel l]; exact Nat.lt_size.1 (by omega)))
  omega
theorem top_le (x : ℕ) : (top x).size ≤ 1088 := by have := size_top x; unfold blocks at this; omega
theorem top_pos (h : x ≠ 0) : 1 ≤ (top x).size := by
  have := size_top x; have := Nat.size_pos.2 (Nat.pos_of_ne_zero h); unfold blocks at *; omega
theorem top_ne (h : x ≠ 0) : top x ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.size_pos.1 (top_pos h))
theorem top_short (h : blocks x = 0) : top x = x := by simp [top, h]
theorem headed_top (x : ℕ) : headed x (top x) = some (num x) := by simp only [headed, low_top, if_true]
theorem headed_short {u : ℕ} (h : u.size ≤ 1088) : headed 0 u = some (num u) := by
  have : blocks u = 0 := by unfold blocks; omega
  simp [headed, show blocks 0 = 0 from rfl, this, Nat.mod_one]
theorem stacked_num (h : z ≠ 0) : stacked Λ n (num z) = some (num (Λ + 2 ^ (1088 * n) * z)) := by rw [stacked, if_neg h]
end MoulinMajority.Counted.Kept
