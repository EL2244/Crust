import NistP.Cert.Inv.Ends
import NistP.Inversion.InverseWord
/-! # Numbers in limbs of 60 bits, the last one signed -/
namespace NistP.Small.Aeneas.Inverse
open NistP.Inversion
open NistP.Cert.Inv (num num_congr num_shift num_bounds)

def Has (n : ℕ) (v : ℕ → ℤ) (z : ℤ) : Prop := (∀ i < n - 1, 0 ≤ v i ∧ v i < 2 ^ 60) ∧ num 60 v 0 n = z
instance (n v z) : Decidable (Has n v z) := by unfold Has; infer_instance

variable {n : ℕ} {v w : ℕ → ℤ} {z : ℤ}

theorem Has.congr (h : Has n v z) (e : ∀ i < n, w i = v i) : Has n w z :=
  ⟨fun i hi => e i (by omega) ▸ h.1 i hi, h.2 ▸ num_congr fun i hi => by simpa using e i hi⟩

theorem Has.low (h : Has (n + 1) v z) : (2 : ℤ) ^ 60 ∣ v 0 - z := ⟨-num 60 v 1 n, by rw [← h.2, num_shift]; ring⟩

theorem Has.split (h : Has (n + 1) v z) : ∃ l, 0 ≤ l ∧ l < 2 ^ (60 * n) ∧ z = l + v n * 2 ^ (60 * n) :=
  have b := num_bounds (b := 60) (s := 0) (n := n) (v := v) (by simpa using h.1)
  ⟨_, b.1, b.2, by rw [← h.2, num, Nat.zero_add]⟩

theorem Has.small (h : Has (n + 1) v z) (k : ℕ) (hk : 60 ≤ k) (b : |z| ≤ 2 ^ (60 * n) * 2 ^ k) : ∀ i < n + 1, |v i| ≤ 2 ^ k + 1 := fun i hi => by
  have : (2 : ℤ) ^ 60 ≤ 2 ^ k := pow_le_pow_right₀ (by omega) hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
  · have := h.1 i c; rw [abs_le]; omega
  · obtain ⟨l, a, c, rfl⟩ := h.split
    have hp : (0 : ℤ) < 2 ^ (60 * i) := by positivity
    rw [abs_le] at b ⊢
    constructor <;> by_contra d <;> nlinarith

theorem Has.unsigned (h : Has (n + 1) v z) (h0 : 0 ≤ z) (h1 : z < 2 ^ (60 * n) * 2 ^ 60) : ∀ i < n + 1, 0 ≤ v i ∧ v i < 2 ^ 60 := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
  · exact h.1 i c
  · obtain ⟨l, a, c, rfl⟩ := h.split
    have hp : (0 : ℤ) < 2 ^ (60 * i) := by positivity
    constructor <;> by_contra d <;> nlinarith

theorem Has.unique : ∀ {n v w z}, Has n v z → Has n w z → ∀ i < n, v i = w i
  | 1, v, w, _, a, b, 0, _ => by simpa [num] using a.2.trans b.2.symm
  | n + 2, v, w, _, a, b, i, hi => by
    have e := a.2.trans b.2.symm
    have := a.1 0 (by omega); have := b.1 0 (by omega)
    rw [num_shift 60 v, num_shift 60 w] at e
    have s (v : ℕ → ℤ) : num 60 v (0 + 1) (n + 1) = num 60 (fun i => v (i + 1)) 0 (n + 1) := num_congr fun i _ => by congr 1; omega
    cases i with
    | zero => omega
    | succ i =>
      exact Has.unique (n := n + 1) (v := fun i => v (i + 1)) (w := fun i => w (i + 1)) ⟨fun i hi => a.1 (i + 1) (by omega), rfl⟩
        ⟨fun i hi => b.1 (i + 1) (by omega), by rw [← s, ← s]; omega⟩ i (by omega)

theorem has_limbs (x : ℕ) : ∀ n, Has n (fun i => (x / 2 ^ (60 * i) % 2 ^ 60 : ℕ)) (x % 2 ^ (60 * n) : ℕ)
  | 0 => ⟨by simp, by simp [num, Nat.mod_one]⟩
  | n + 1 => ⟨fun _ _ => by dsimp only; omega, by rw [num, (has_limbs x n).2, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]; push_cast; simp [mul_comm]⟩

/-- The first i terms of a row of update: what was dropped, the limbs written, and the carry. -/
def Row (t : ℕ → ℤ) (i : ℕ) (v : ℕ → ℤ) (c : ℤ) : Prop :=
  (∀ l < i - 1, 0 ≤ v l ∧ v l < 2 ^ 60) ∧ if i = 0 then c = 0 else num 60 t 0 i = t 0 % 2 ^ 60 + 2 ^ 60 * (num 60 v 0 (i - 1) + c * 2 ^ (60 * (i - 1)))

theorem Row.step {t : ℕ → ℤ} {i c} (h : Row t i v c) (e : ∀ l < i - 1, w l = v l) (e' : 0 < i → w (i - 1) = (t i + c) % 2 ^ 60) :
    Row t (i + 1) w ((t i + c) / 2 ^ 60) := by
  cases i with
  | zero => have := h.2; simp only [if_true] at this; exact ⟨by simp, by simp [num, this]; omega⟩
  | succ i =>
    have k := h.2; have e' := e' (by omega)
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false] at *
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with c | rfl
      · exact e l c ▸ h.1 l c
      · omega
    · have := Int.mul_ediv_add_emod (t (i + 1) + c) (2 ^ 60)
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [num, k, num, num_congr (v := w) (v' := v) (s := 0) (s' := 0) (by simpa using e), Nat.zero_add, Nat.zero_add, e', Nat.mul_succ, pow_add]
      linear_combination (-2 ^ (60 * i) * 2 ^ 60) * this

theorem Row.has {t : ℕ → ℤ} {c} (h : Row t (n + 1) v c) (e : ∀ l < n, w l = v l) (e' : w n = c) :
    ∃ z, Has (n + 1) w z ∧ 2 ^ 60 * z + t 0 % 2 ^ 60 = num 60 t 0 (n + 1) := by
  have k := h.2
  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false] at k
  refine ⟨_, ⟨fun l hl => e l hl ▸ h.1 l hl, rfl⟩, ?_⟩
  rw [k, num, num_congr (v := w) (v' := v) (s := 0) (s' := 0) (by simpa using e), Nat.zero_add, e']; ring

theorem num_row (a b m : ℕ → ℤ) (u v j : ℤ) : ∀ n, num 60 (fun l => u * a l + v * b l + j * m l) 0 n = u * num 60 a 0 n + v * num 60 b 0 n + j * num 60 m 0 n
  | 0 => by simp [num]
  | n + 1 => by simp only [num, num_row a b m u v j n]; ring

end NistP.Small.Aeneas.Inverse
