import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Proof.Packed.Base
/-! # Counting the values that a party takes from a reply

The code counts, for each class of dealings, the values whose dealing falls in that class, where a dealing holds unit
values and dealing u lies in class u mod m. -/
namespace Refine.Moulin.Packed
open Finset

theorem div_form {m q s : ℕ} (hs : s < m) : (m * q + s) / m = q := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero]

/-- One more u adds one to the count of its class. -/
theorem step_class (w m c : ℕ) (hc : c < m) :
    (w + 1 + m - 1 - c) / m = (w + m - 1 - c) / m + if w % m = c then 1 else 0 := by
  have hw := Nat.div_add_mod w m
  have hr := Nat.mod_lt w (show 0 < m by omega)
  generalize w / m = q at hw
  generalize w % m = r at hw hr
  subst hw
  split_ifs with h
  · rw [show m * q + r + 1 + m - 1 - c = m * (q + 1) + 0 by rw [Nat.mul_add]; omega,
      show m * q + r + m - 1 - c = m * q + (m - 1) by omega, div_form (by omega), div_form (by omega)]
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · rw [show m * q + r + 1 + m - 1 - c = m * q + (m - (c - r)) by omega,
        show m * q + r + m - 1 - c = m * q + (m - 1 - (c - r)) by omega, div_form (by omega), div_form (by omega)]
      simp
    · rw [show m * q + r + 1 + m - 1 - c = m * (q + 1) + (r - c) by rw [Nat.mul_add]; omega,
        show m * q + r + m - 1 - c = m * (q + 1) + (r - c - 1) by rw [Nat.mul_add]; omega, div_form (by omega), div_form (by omega)]

/-- The count of u below w with u mod m = c, for c < m. -/
theorem count_class (w m c : ℕ) (hc : c < m) :
    (List.range w).countP (fun u => decide (u % m = c)) = (w + m - 1 - c) / m := by
  induction w with
  | zero => rw [Nat.div_eq_of_lt (show 0 + m - 1 - c < m by omega)]; simp
  | succ w ih =>
    rw [List.range_succ, List.countP_append, ih, step_class w m c hc, List.countP_singleton]
    simp

/-- The count of g below all whose dealing g / unit lies in class c. -/
theorem count_dealings (all unit m c : ℕ) (hu : 0 < unit) (hc : c < m) :
    (List.range all).countP (fun g => decide (g / unit % m = c)) =
      unit * ((all / unit + m - 1 - c) / m) + (if all / unit % m = c then all % unit else 0) := by
  /- A run of r values g from unit * q on, all in dealing q. -/
  have block : ∀ q r, r ≤ unit → ((List.range r).map (unit * q + ·)).countP (fun g => decide (g / unit % m = c)) =
      if q % m = c then r else 0 := by
    intro q r hr
    rw [List.countP_map]
    have e : ∀ g ∈ List.range r, ((fun g => decide (g / unit % m = c)) ∘ (unit * q + ·)) g = decide (q % m = c) := by
      intro g hg
      simp only [Function.comp, List.mem_range] at hg ⊢
      by_cases h : g < unit
      · rw [div_form h]
      · omega
    rw [List.countP_congr (fun g hg => by rw [e g hg])]
    split_ifs with h <;> simp [h]
  have key : ∀ q r, r < unit → (List.range (unit * q + r)).countP (fun g => decide (g / unit % m = c)) =
      unit * ((q + m - 1 - c) / m) + (if q % m = c then r else 0) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      have := block 0 r hr.le
      simp only [Nat.mul_zero, Nat.zero_add, List.map_id'] at this
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [this, Nat.div_eq_of_lt (show m - 1 - c < m by omega), Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      intro r hr
      rw [show unit * (q + 1) + r = (unit * q + unit) + r by ring, List.range_add, List.range_add, List.countP_append,
        List.countP_append]
      have h1 := ih 0 hu
      rw [Nat.add_zero] at h1
      rw [h1, block q unit le_rfl, show unit * q + unit = unit * (q + 1) by ring, block (q + 1) r hr.le,
        step_class q m c hc]
      try (split_ifs <;> ring)
  have := key (all / unit) (all % unit) (Nat.mod_lt _ hu)
  rwa [Nat.div_add_mod] at this

/-- The count of g below all whose dealing g / unit lies in a class that p tests true, by classes. -/
theorem count_by_class (all unit m : ℕ) (hu : 0 < unit) (hm : 0 < m) (p : ℕ → Prop) [DecidablePred p] :
    (List.range all).countP (fun g => decide (p (g / unit % m))) =
      ∑ c ∈ range m, if p c then unit * ((all / unit + m - 1 - c) / m) + (if all / unit % m = c then all % unit else 0) else 0 := by
  rw [← Finset.sum_congr rfl fun c hc => by
    rw [← count_dealings all unit m c hu (Finset.mem_range.1 hc)]]
  induction all with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_append, List.countP_singleton]
    have split : ∀ x, (if p x then List.countP (fun g => decide (g / unit % m = x)) (List.range a) +
        (if decide (a / unit % m = x) = true then 1 else 0) else 0) =
        (if p x then List.countP (fun g => decide (g / unit % m = x)) (List.range a) else 0) +
        (if p x ∧ a / unit % m = x then 1 else 0) := by
      intro x; by_cases hx : p x <;> by_cases hy : a / unit % m = x <;> simp [hx, hy]
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (a / unit % m)]
    · by_cases hx : p (a / unit % m) <;> simp [hx]
    · intro b _ hb; rw [if_neg]; exact fun h => hb h.2.symm
    · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hm)) h
end Refine.Moulin.Packed
