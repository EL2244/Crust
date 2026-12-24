/- Chi_V for arbitrary tables and words: its size bounds. -/
import IntegerNoise
set_option linter.deprecated false
namespace DiversifiedKem
open Finset

/-- the number of i < n with x ≥ T[i] -/
def cnt (n : ℕ) (T : ℕ → ℕ) (x : ℕ) : ℕ := ((range n).filter (fun i => T i ≤ x)).card
/-- escapes (m_a = n1) are ranked from 0 by a mod 16, then by a -/
def rank (l n1 : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((range l).filter (fun a => m a = n1 ∧ (a % 16 < i % 16 ∨ (a % 16 = i % 16 ∧ a < i)))).card
def mag (l n1 n2 : ℕ) (C1 C2 x Y : ℕ → ℕ) (i : ℕ) : ℕ :=
  let m := fun a => cnt n1 C1 (x a / 2)
  if m i = n1 then (if rank l n1 m i < 16 then cnt n2 C2 (Y (rank l n1 m i)) else 0) else m i
/-- value i is m_i, negated if x_i is odd -/
def chi (l n1 n2 : ℕ) (C1 C2 x Y : ℕ → ℕ) (i : ℕ) : ℤ :=
  sg (decide (x i % 2 = 1)) (mag l n1 n2 C1 C2 x Y i)

theorem cnt_le (n : ℕ) (T : ℕ → ℕ) (x : ℕ) : cnt n T x ≤ n :=
  (card_filter_le _ _).trans (card_range n).le
theorem rank_lt (l n1 : ℕ) (m : ℕ → ℕ) (a b : ℕ) (ha : a < l) (ea : m a = n1)
    (h : a % 16 < b % 16 ∨ (a % 16 = b % 16 ∧ a < b)) : rank l n1 m a < rank l n1 m b := by
  refine card_lt_card ⟨fun c hc => ?_, fun hs => ?_⟩
  · rw [mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.1, by have := hc.2.2; omega⟩
  · have := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_range.mpr ha, ea, h⟩))).2.2
    omega
theorem escapes_le (l n1 : ℕ) (m : ℕ → ℕ) :
    ((range l).filter (fun i => m i = n1 ∧ rank l n1 m i < 16)).card ≤ 16 := by
  rw [← card_range 16]
  refine card_le_card_of_injOn (rank l n1 m) (fun i hi => ?_) (fun a ha b hb e => ?_)
  · have := (mem_filter.mp (mem_coe.mp hi)).2.2
    simpa using this
  · have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have h1 := rank_lt l n1 m a b (mem_range.mp ha'.1) ha'.2.1
    have h2 := rank_lt l n1 m b a (mem_range.mp hb'.1) hb'.2.1
    omega
theorem mag_sum (l n1 n2 : ℕ) (C1 C2 x Y : ℕ → ℕ) :
    ∑ i ∈ range l, mag l n1 n2 C1 C2 x Y i ≤ l * (n1 - 1) + 16 * n2 := by
  have h : ∀ i ∈ range l, mag l n1 n2 C1 C2 x Y i ≤ (n1 - 1) +
      if cnt n1 C1 (x i / 2) = n1 ∧ rank l n1 (fun a => cnt n1 C1 (x a / 2)) i < 16 then n2 else 0 := by
    intro i _
    have := cnt_le n1 C1 (x i / 2)
    have := cnt_le n2 C2 (Y (rank l n1 (fun a => cnt n1 C1 (x a / 2)) i))
    simp only [mag]
    split_ifs <;> omega
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_const, card_range, ← sum_filter, sum_const, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (escapes_le l n1 _)) _
theorem sum_four (f : ℕ → ℤ) : ∀ n, ∑ i ∈ range n, (f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3))
    = ∑ m ∈ range (4 * n), f m
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, sum_four f n, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    simp only [sum_range_succ]; ring

/-- Chi_16(1024; w) read as a vector: value 4i + j is coefficient i of entry j -/
def nar (C1 C2 x Y : ℕ → ℕ) : Fin 4 → P := fun j i => chi 1024 32 68 C1 C2 x Y (4 * i + j)
theorem nar_max (C1 C2 x Y : ℕ → ℕ) (j i) : |nar C1 C2 x Y j i| ≤ 68 := by
  have := cnt_le 32 C1 (x (4 * i + j) / 2)
  have := cnt_le 68 C2 (Y (rank 1024 32 (fun a => cnt 32 C1 (x a / 2)) (4 * i + j)))
  simp only [nar, chi, sg_abs, Nat.abs_cast, mag]
  split_ifs <;> omega
theorem nar_l1 (C1 C2 x Y : ℕ → ℕ) : ∑ j, l1 (nar C1 C2 x Y j) ≤ 1024 * 31 + 16 * 72 := by
  have h := mag_sum 1024 32 68 C1 C2 x Y
  have e := sum_four (fun m => (mag 1024 32 68 C1 C2 x Y m : ℤ)) 256
  rw [← Nat.cast_sum, sum_range] at e
  simp only [l1, nar, chi, sg_abs, Nat.abs_cast]
  generalize mag 1024 32 68 C1 C2 x Y = f at h e ⊢
  rw [sum_comm]
  simp only [Fin.sum_univ_four]
  refine le_trans (le_of_eq e) ?_
  exact_mod_cast h.trans (by norm_num)

#print axioms nar_max
#print axioms nar_l1
end DiversifiedKem
