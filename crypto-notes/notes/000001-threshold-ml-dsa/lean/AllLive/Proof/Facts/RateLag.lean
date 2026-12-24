import AllLive.Proof.Facts.RateForm
/-! # The coefficients of `c c*` as quadratic forms, and the signs of their terms -/
noncomputable section
namespace AllLive.Proof.Rate
open Classical Common Function
open Finset hiding image
open Rime (times conj)
/-- The sign of `c a * c (a + d)` in coefficient `d`. -/
def sg (d a : Pl) : ℤ := if a.val + d.val < 256 then 1 else -1
def σd (d a b : Pl) : ℤ := if b = a + d then sg d a else 0
def lags : Finset Pl := {d | 1 ≤ d.val ∧ d.val ≤ 127}
theorem mem_lags {d : Pl} : d ∈ lags ↔ 1 ≤ d.val ∧ d.val ≤ 127 := by simp [lags]
theorem card_lags : #lags = 127 := by unfold lags; decide +kernel
theorem Q_σd (d : Pl) (c : Ch) : Q (σd d) c = ∑ a, sg d a * (c a * c (a + d)) := by
  simp only [Q, σd, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, mul_assoc]
theorem val_neg (a : Pl) : (-a).val = (256 - a.val) % 256 := Fin.val_neg' a
theorem times_conj (c : Ch) (d : Pl) : times c (conj c) d = Q (σd d) c := by
  rw [Q_σd, times, ← Equiv.sum_comp (Equiv.neg Pl)]
  refine sum_congr rfl fun a _ => ?_
  simp only [Equiv.neg_apply, conj, sub_neg_eq_add, neg_neg, neg_eq_zero, sg, add_comm d a, Fin.le_def, val_neg]
  by_cases h : a = 0
  · subst h; have := d.2; simp [this, mul_comm]
  · have : a.val ≠ 0 := fun e => h (Fin.ext e)
    have := a.2
    rw [if_neg h]; split_ifs <;> first | ring1 | omega
theorem σd_self {d : Pl} (h : d ∈ lags) (a : Pl) : σd d a a = 0 := by
  rw [mem_lags] at h
  refine if_neg fun e => ?_
  have := a.2; rw [Fin.ext_iff, Fin.val_add] at e; omega
theorem sg_sq (d a : Pl) : sg d a * sg d a = 1 := by unfold sg; split_ifs <;> rfl
def gap (a b : Pl) : ℕ := max a.val b.val - min a.val b.val
def lag (a b : Pl) : ℕ := min (gap a b) (256 - gap a b)
def sn (a b : Pl) : ℤ := if gap a b ≤ 128 then 1 else -1
theorem β_σd {d : Pl} (h : d ∈ lags) (a b : Pl) : β (σd d) a b = if lag a b = d.val then sn a b else 0 := by
  rw [mem_lags] at h; have := a.2; have := b.2
  simp only [β, σd, sg, sn, lag, gap, Fin.ext_iff, Fin.val_add]
  split_ifs <;> first | rfl | omega
/-- The sum over the lags of the products of two coefficients. -/
def μ (a b a' b' : Pl) : ℤ := ∑ d ∈ lags, β (σd d) a b * β (σd d) a' b'
theorem μ_eq (a b a' b' : Pl) :
    μ a b a' b' = if lag a b = lag a' b' ∧ 1 ≤ lag a b ∧ lag a b ≤ 127 then sn a b * sn a' b' else 0 := by
  rw [μ, sum_congr rfl fun d hd => by rw [β_σd hd, β_σd hd]]
  split_ifs with h
  · rw [sum_eq_single (⟨lag a b, by omega⟩ : Pl)]
    · simp [h.1]
    · intro d _ hd; rw [if_neg fun e => hd (Fin.ext e.symm), zero_mul]
    · intro hd; exact (hd (mem_lags.2 h.2)).elim
  · refine sum_eq_zero fun d hd => ?_
    rw [mem_lags] at hd
    split_ifs <;> first | omega | simp
theorem add_cases (a b : Pl) : (a + b).val = a.val + b.val ∧ a.val + b.val < 256 ∨ (a + b).val + 256 = a.val + b.val := by
  have := a.2; have := b.2; rw [Fin.val_add]; omega
theorem gap_cases (a b : Pl) : gap a b + a.val = b.val ∨ gap a b + b.val = a.val := by unfold gap; omega
variable {d : Pl} (hd : d ∈ lags) (a x : Pl)
include hd
theorem sign_one : sg d a * sg d (a + x) * μ a (a + d) (a + x) (a + x + d) = 1 := by
  rw [mem_lags] at hd; have := a.2; have := (a + x).2
  have e1 := add_cases a d; have e3 := add_cases (a + x) d
  have g1 := gap_cases a (a + d); have g2 := gap_cases (a + x) (a + x + d)
  by_cases k1 : gap a (a + d) ≤ 128 <;> by_cases k2 : gap (a + x) (a + x + d) ≤ 128 <;>
    simp only [μ_eq, sg, sn, lag, k1, k2, if_true, if_false] <;> split_ifs <;> omega
set_option maxHeartbeats 1600000 in
theorem sign_two (h : x ≠ 0) : sg d a * sg d (a + x) * μ a (a + x) (a + d) (a + x + d) = if x = 128 then 0 else 1 := by
  rw [mem_lags] at hd; have := a.2; have := x.2
  have h8 : (128 : Pl).val = 128 := rfl
  have h0 : x.val ≠ 0 := fun e => h (Fin.ext e)
  have e1 := add_cases a d; have e2 := add_cases a x; have e3 := add_cases (a + x) d
  have g1 := gap_cases a (a + x); have g2 := gap_cases (a + d) (a + x + d)
  by_cases k1 : gap a (a + x) ≤ 128 <;> by_cases k2 : gap (a + d) (a + x + d) ≤ 128 <;>
    simp only [μ_eq, sg, sn, lag, Fin.ext_iff, h8, k1, k2, if_true, if_false] <;> split_ifs <;> omega
set_option maxHeartbeats 800000 in
theorem sign_three (h : x ≠ 0) : sg d a * sg d (a + x) * μ a (a + x + d) (a + d) (a + x) = if x = 128 then -1 else 0 := by
  rw [mem_lags] at hd; have := a.2; have := x.2
  have h8 : (128 : Pl).val = 128 := rfl
  have h0 : x.val ≠ 0 := fun e => h (Fin.ext e)
  have e1 := add_cases a d; have e2 := add_cases a x; have e3 := add_cases (a + x) d
  have g1 := gap_cases a (a + x + d); have g2 := gap_cases (a + d) (a + x)
  by_cases k1 : gap a (a + x + d) ≤ 128 <;> by_cases k2 : gap (a + d) (a + x) ≤ 128 <;>
    simp only [μ_eq, sg, sn, lag, Fin.ext_iff, h8, k1, k2, if_true, if_false] <;> split_ifs <;> omega
set_option maxHeartbeats 1600000 in
theorem sign_mid (m : Pl) : sg d a * sg d (a + d) * μ a m (a + d + d) m =
    (if m = a + d then 1 else 0) - if m = a + d + 128 then 1 else 0 := by
  rw [mem_lags] at hd; have := a.2; have := m.2
  have h8 : (128 : Pl).val = 128 := rfl
  have e1 := add_cases a d; have e2 := add_cases (a + d) d; have e3 := add_cases (a + d) 128
  have g1 := gap_cases a m; have g2 := gap_cases (a + d + d) m
  have := (a + d + 128).2
  by_cases k1 : gap a m ≤ 128 <;> by_cases k2 : gap (a + d + d) m ≤ 128 <;>
    simp only [μ_eq, sg, sn, lag, Fin.ext_iff, k1, k2, if_true, if_false] <;> split_ifs <;> omega
end AllLive.Proof.Rate
