import Refine.MoulinHelped.Core.Proof.Gauss.ScanBase
open MoulinHelped
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

theorem less_succ (x c p : ℕ) : x % 16 ^ (p + 1) < c % 16 ^ (p + 1) ↔
    dig x p < dig c p ∨ dig x p < dig c p + 1 ∧ x % 16 ^ p < c % 16 ^ p := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
  have hx := Nat.mod_lt x (show 0 < 16 ^ p by positivity)
  have hc := Nat.mod_lt c (show 0 < 16 ^ p by positivity)
  unfold dig
  generalize x % 16 ^ p = a at *; generalize c % 16 ^ p = b at *
  generalize x / 16 ^ p % 16 = u; generalize c / 16 ^ p % 16 = v; generalize 16 ^ p = B at *
  rcases lt_trichotomy u v with h | h | h
  · have : B * (u + 1) ≤ B * v := Nat.mul_le_mul_left _ h
    rw [Nat.mul_add] at this; omega
  · subst h; omega
  · have : B * (v + 1) ≤ B * u := Nat.mul_le_mul_left _ h
    rw [Nat.mul_add] at this; omega
theorem ended_succ (x p : ℕ) : x < 16 ^ p ↔ x < 16 ^ (p + 1) ∧ dig x p < 1 := by
  have h : 0 < 16 ^ p := by positivity
  have a : x < 16 ^ p ↔ x / 16 ^ p < 1 := by rw [Nat.div_lt_iff_lt_mul h, one_mul]
  have b : x < 16 ^ (p + 1) ↔ x / 16 ^ p < 16 := by rw [Nat.div_lt_iff_lt_mul h, pow_succ, mul_comm]
  rw [a, b, dig]; generalize x / 16 ^ p = y; omega
theorem dig_lt (x p : ℕ) : dig x p < 16 := Nat.mod_lt _ (by decide)

theorem tab_next : ∀ k < 155, Run.gaTab (k + 2) ≤ Run.gaTab (k + 1) := by decide +kernel
theorem tab_length : Run.gaList.length = 155 := by decide +kernel
theorem tab_past {k : ℕ} (h : 155 < k) : Run.gaTab k = 0 := List.getD_eq_default _ _ (by rw [tab_length]; omega)
theorem tab_falls {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : Run.gaTab b ≤ Run.gaTab a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    by_cases c : n ≤ 155
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact (tab_next k (by omega)).trans ih
    · rw [tab_past (by omega)]; exact Nat.zero_le _
theorem wide_falls : Falls Run.gaTab 20 := ⟨le_rfl, fun _ h => tab_past (by omega), tab_falls⟩
theorem Falls.le_size {tab E} (f : Falls tab E) {k : ℕ} (hk : 1 ≤ k) (x : ℕ) : x < 2 * tab k ↔ k ≤ sizeOn tab x := by
  rw [show x < 2 * tab k ↔ x / 2 < tab k by omega]
  constructor
  · intro h
    have h155 : k ≤ 155 := by by_contra c; rw [f.past _ (by omega)] at h; omega
    refine le_trans (by simp) (Finset.card_le_card (s := Finset.Icc 1 k) fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi.1, by omega⟩, h.trans_le (f.falls hi.1 hi.2)⟩
  · intro h
    by_contra c
    have : sizeOn tab x ≤ (Finset.Icc 1 (k - 1)).card := Finset.card_le_card fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_Icc] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      by_contra d
      exact c (h2.trans_le (f.falls hk (by omega)))
    simp at this; omega
theorem Falls.size_le {tab E} (f : Falls tab E) (x : ℕ) : sizeOn tab x ≤ 8 * E := by
  by_contra c
  have := (f.le_size (k := 8 * E + 1) (by omega) x).2 (by omega)
  rw [f.past _ (by omega)] at this
  omega
theorem below_entry {x c L : ℕ} (hc : c < 16 ^ L) : (x % 16 ^ L < c % 16 ^ L ∧ x < 16 ^ L) ↔ x < c := by
  rw [Nat.mod_eq_of_lt hc]
  constructor
  · rintro ⟨a, b⟩; rwa [Nat.mod_eq_of_lt b] at a
  · intro h; rw [Nat.mod_eq_of_lt (h.trans hc)]; exact ⟨h, h.trans hc⟩

def flip (e b : ℕ) (l : ℕ → Bool) : Bool :=
  let fourth := l 3 ^^ l 7; let second := (l 1 ^^ l 5) ^^ fourth
  if b = 0 then ((l 0 ^^ l 2) ^^ (l 4 ^^ l 6)) ^^ second else if b = 1 then second else if b = 2 then fourth
  else decide (8 * (e + 1) % 2 ^ b = 0) && l 7
theorem parity : ∀ n ≤ 155, ∀ e < 20, ∀ b < 8, (min n (8 * (e + 1))).testBit b =
    ((min n (8 * e)).testBit b ^^ flip e b fun i => decide (8 * e + i + 1 ≤ n)) := by decide +kernel
theorem mask_keeps : ∀ v < 16, ∀ p < 32, (128 * v + placeAt p) &&& 2044 = 128 * v + placeAt p := by decide +kernel
theorem mask_low (y : ℕ) {m : ℕ} (hm : 16 ≤ m) : (y % 2 ^ m) &&& 2044 = (y % 2 ^ 16) &&& 2044 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases h : i < 16
  · simp [h, show i < m by omega]
  · have : Nat.testBit 2044 i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2044 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]
theorem placeAt_lt {p : ℕ} (h : p < 32) : placeAt p + 3 < 128 := by unfold placeAt; omega
end Refine.Helped.Scan
