import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Carries
import Graupel.Keygen.Whole.Witness.RelayCheck
/-! # The move of the rows on its way through the pads: what is left to move -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Carry
open Classical Finset Function Common
open Graupel.Keygen.Whole (Padded View honest lead)
open Graupel.Adaptive.Keygen.Plays (mem_honest)
open Back.Gather.Carry (signed signed_add signed_zero lead_spec honest_insert Flow next)
variable {N : ℕ} {h : Party} {o : Padded}

/-- A fall of a party that is not honest moves nothing. -/
theorem flow_before (zero : o.2.2.2 = 0) {μ m : Party × Party → Padded} {C : Finset Party} {i : Party}
    (f : Flow N h o μ (insert i C) (next N o i C m)) : Flow N h o μ C m := by
  by_cases hi : i ∈ honest N C
  · exact f.before zero hi
  have safe := (honest_insert.1 f.safe).1
  have same : honest N (insert i C) = honest N C := Finset.ext fun a =>
    honest_insert.trans ⟨And.left, fun m => ⟨m, fun e => hi (e ▸ m)⟩⟩
  rw [next, if_neg fun e : i = lead N C => hi (e ▸ (lead_spec safe).1)] at f
  exact ⟨safe, fun p hp => f.shown p (hp.imp mem_insert_of_mem mem_insert_of_mem), f.check, fun a ha => by
    rw [f.sums a (same ▸ ha), Back.carrier, Back.carrier, lead, lead, same]⟩

/-! ## Counts -/
abbrev Counts := Party × Party → ℕ
variable (N) in
/-- The signed sum of ν - m over the pairs of party a. -/
def tally (ν m : Counts) (a : Party) : ℤ :=
  ∑ j, if j.val < N ∧ j ≠ a then (if a < j then (ν (min a j, max a j) - m (min a j, max a j) : ℤ)
    else -(ν (min a j, max a j) - m (min a j, max a j) : ℤ)) else 0
theorem signed_tally (ν m : Counts) (y : Padded) (a : Party) : signed N (fun p => ((ν p : ℤ) - m p) • y) a = tally N ν m a • y := by
  unfold signed tally
  rw [sum_smul]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  exacts [rfl, (neg_smul ..).symm, (zero_smul ..).symm]
variable (N) in
/-- The counts after the fall of i. -/
def step (i : Party) (C : Finset Party) (m : Counts) : Counts :=
  if i = lead N C then update m (i, lead N (insert i C)) (m (i, lead N (insert i C)) + 1) else m
variable (N h) in
/-- How often party a holds the move in the run that carries it, less how often in the cell of h. -/
def extra (C : Finset Party) (a : Party) : ℤ := (if a = lead N C then 1 else 0) - if a = h then 1 else 0
variable (N h) in
structure Stream (ν : Counts) (C : Finset Party) (m : Counts) : Prop where
  safe : h ∈ honest N C
  shown : ∀ p : Party × Party, p.1 ∈ C ∨ p.2 ∈ C → ν p = m p
  sums : ∀ a ∈ honest N C, tally N ν m a = extra N h C a
theorem tally_zero {ν m : Counts} {a : Party} (e : ∀ j, ν (min a j, max a j) = m (min a j, max a j)) : tally N ν m a = 0 :=
  sum_eq_zero fun j _ => by rw [e, sub_self, neg_zero, ite_self, ite_self]
theorem tally_step {ν m : Counts} {i j : Party} (lt : i < j) (hi : i.val < N) (hj : j.val < N) (a : Party) :
    tally N ν m a = tally N ν (update m (i, j) (m (i, j) + 1)) a + if a = i then 1 else if a = j then -1 else 0 := by
  have off {k : Party} (e : ¬ (a = i ∧ k = j ∨ a = j ∧ k = i)) : update m (i, j) (m (i, j) + 1) (min a k, max a k) = m (min a k, max a k) := by
    refine update_of_ne (fun u => e ?_) ..
    obtain ⟨u, u'⟩ := Prod.mk.inj u
    rcases le_total a k with l | l
    · rw [min_eq_left l] at u; rw [max_eq_right l] at u'; exact .inl ⟨u, u'⟩
    · rw [min_eq_right l] at u; rw [max_eq_left l] at u'; exact .inr ⟨u', u⟩
  rw [← sub_eq_iff_eq_add', tally, tally, ← sum_sub_distrib]
  split_ifs with e e'
  · subst e
    rw [sum_eq_single j (fun k _ n => by rw [off (by simp [n, lt.ne]), sub_self]) (by simp)]
    simp only [hj, lt.ne', ne_eq, not_false_eq_true, and_self, if_true, lt, min_eq_left lt.le, max_eq_right lt.le, update_self]
    push_cast; ring
  · subst e'
    rw [sum_eq_single i (fun k _ n => by rw [off (by simp [n, e]), sub_self]) (by simp)]
    simp only [hi, lt.ne, ne_eq, not_false_eq_true, and_self, if_true, lt.not_gt, if_false, min_eq_right lt.le, max_eq_left lt.le, update_self]
    push_cast; ring
  · exact sum_eq_zero fun k _ => by rw [off (by simp [e, e']), sub_self]
theorem lead_same {C : Finset Party} {i a : Party} (m : a ∈ honest N (insert i C)) (e : i ≠ lead N C) : lead N (insert i C) = lead N C := by
  have m₀ := (honest_insert.1 m).1
  exact le_antisymm (lead_spec (honest_insert.2 ⟨(lead_spec m₀).1, e.symm⟩)).2 (lead_spec (honest_insert.1 (lead_spec m).1).1).2
/-- What is left after a fall gives what was left before it. -/
theorem Stream.before {ν m : Counts} {C : Finset Party} {i : Party} (f : Stream N h ν (insert i C) (step N i C m)) : Stream N h ν C m := by
  obtain ⟨safe, ne⟩ := honest_insert.1 f.safe
  obtain ⟨l₀, l₁⟩ := honest_insert.1 (lead_spec f.safe).1
  have row (j) : ν (min i j, max i j) = step N i C m (min i j, max i j) := f.shown _ (by
    rcases le_total i j with e | e
    · exact .inl (by rw [min_eq_left e]; exact mem_insert_self ..)
    · exact .inr (by rw [max_eq_left e]; exact mem_insert_self ..))
  by_cases e : i = lead N C
  · have hi : i ∈ honest N C := e ▸ (lead_spec safe).1
    have lt : i < lead N (insert i C) := lt_of_le_of_ne (e ▸ (lead_spec l₀).2) l₁.symm
    rw [step, if_pos e] at f row
    refine ⟨safe, fun p hp => ?_, fun a ha => ?_⟩
    · rw [f.shown p (hp.imp mem_insert_of_mem mem_insert_of_mem), update_of_ne]
      rintro rfl
      exact hp.elim (mem_honest.1 hi).2 (mem_honest.1 l₀).2
    · rw [tally_step lt (mem_honest.1 hi).1 (mem_honest.1 l₀).1, extra, ← e]
      by_cases u : a = i
      · rw [if_pos u, u, tally_zero row, if_pos rfl, if_neg ne.symm]; rfl
      · rw [f.sums a (honest_insert.2 ⟨ha, u⟩), extra, if_neg u, if_neg u]
        split_ifs <;> rfl
  · have same := lead_same f.safe e
    rw [step, if_neg e] at f row
    refine ⟨safe, fun p hp => f.shown p (hp.imp mem_insert_of_mem mem_insert_of_mem), fun a ha => ?_⟩
    by_cases u : a = i
    · rw [u, tally_zero row, extra, if_neg e, if_neg ne.symm]; rfl
    · rw [f.sums a (honest_insert.2 ⟨ha, u⟩), extra, extra, same]
theorem Stream.done {m : Counts} {C : Finset Party} (safe : h ∈ honest N C) (e : lead N C = h) : Stream N h m C m :=
  ⟨safe, fun _ _ => rfl, fun a _ => by rw [tally_zero fun _ => rfl, extra, e, sub_self]⟩

/-! ## Shares are additive -/
theorem share_move (v : View) (y Δ : Keygen.Whole.Held) (n a ι) (e : ℤ) : v.share (y + e • Δ) n a ι = v.share y n a ι + e • v.share Δ 0 0 ι := by
  have add := Keygen.Whole.Relay.Path.share_add v ι
  have one := add y (e • Δ) n 0 a 0
  rw [add_zero, add_zero] at one
  exact one.trans (congrArg _ (map_zsmul (AddMonoidHom.mk' (fun y => v.share y 0 0 ι) fun y y' => by
    simpa only [add_zero] using add y y' 0 0 0 0) e Δ))
theorem check_move (v : View) (y Δ : Keygen.Whole.Held) (e : ℤ) : v.check (y + e • Δ) = v.check y + e • v.check Δ :=
  (Keygen.Whole.Relay.Path.check_add ..).trans (congrArg _ (map_zsmul (Keygen.Whole.Relay.Path.checkHom v) e Δ))
end Graupel.Adaptive.Keygen.NetBack.Carry
