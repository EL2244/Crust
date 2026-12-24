import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Plan
import Graupel.Adaptive.Keygen.Proof.Plays.Base
/-! # The offset on its way through the pads: what is left to move -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather.Carry
open Classical Finset Function Common
open Graupel.Keygen.Whole (Padded honest lead)
open Graupel.Adaptive.Keygen.Plays (mem_honest)
variable (N : ℕ) (h : Party) (o : Padded)

abbrev Moved := Party × Party → Padded
/-- The signed sum of the values f over the pairs of party a. -/
def signed (f : Moved) (a : Party) : Padded :=
  ∑ j, if j.val < N ∧ j ≠ a then (if a < j then f (min a j, max a j) else -f (min a j, max a j)) else 0
/-- The moved values after the fall of i. -/
def next (i : Party) (C : Finset Party) (m : Moved) : Moved :=
  if i = lead N C then update m (i, lead N (insert i C)) (m (i, lead N (insert i C)) + o) else m
/-- The values μ - m are what is left to move from the least honest party to h. -/
structure Flow (μ : Moved) (C : Finset Party) (m : Moved) : Prop where
  safe : h ∈ honest N C
  shown : ∀ p : Party × Party, p.1 ∈ C ∨ p.2 ∈ C → μ p = m p
  check : ∀ p, (μ p).2.2.2 = (m p).2.2.2
  sums : ∀ a ∈ honest N C, signed N (μ - m) a + (if a = h then o else 0) = carrier N o C a
variable {N h o}
theorem signed_add (f g : Moved) (a : Party) : signed N (f + g) a = signed N f a + signed N g a := by
  unfold signed
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  exacts [rfl, neg_add .., (add_zero _).symm]
theorem signed_zero {f : Moved} {a : Party} (e : ∀ j, f (min a j, max a j) = 0) : signed N f a = 0 :=
  sum_eq_zero fun j _ => by rw [e, neg_zero, ite_self, ite_self]
theorem signed_check {f : Moved} (e : ∀ p, (f p).2.2.2 = 0) (a : Party) : (signed N f a).2.2.2 = 0 := by
  unfold signed
  simp only [Prod.snd_sum]
  refine sum_eq_zero fun j _ => ?_
  split_ifs
  exacts [e _, neg_eq_zero.2 (e _), rfl]
/-- The value o on one pair counts for the smaller party and against the larger one. -/
theorem signed_single {i j : Party} (lt : i < j) (hi : i.val < N) (hj : j.val < N) (a : Party) :
    signed N (Pi.single (i, j) o) a = if a = i then o else if a = j then -o else 0 := by
  have off {k : Party} (e : ¬ (a = i ∧ k = j ∨ a = j ∧ k = i)) : (Pi.single (i, j) o : Moved) (min a k, max a k) = 0 := by
    refine Pi.single_eq_of_ne (fun u => e ?_) _
    obtain ⟨u, u'⟩ := Prod.mk.inj u
    rcases le_total a k with l | l
    · rw [min_eq_left l] at u; rw [max_eq_right l] at u'; exact .inl ⟨u, u'⟩
    · rw [min_eq_right l] at u; rw [max_eq_left l] at u'; exact .inr ⟨u', u⟩
  unfold signed
  split_ifs with e e'
  · subst e
    rw [sum_eq_single j (fun k _ n => by rw [off (by simp [n, lt.ne]), neg_zero, ite_self, ite_self]) (by simp),
      if_pos ⟨hj, lt.ne'⟩, if_pos lt, min_eq_left lt.le, max_eq_right lt.le, Pi.single_eq_same]
  · subst e'
    rw [sum_eq_single i (fun k _ n => by rw [off (by simp [n, e]), neg_zero, ite_self, ite_self]) (by simp),
      if_pos ⟨hi, lt.ne⟩, if_neg lt.not_gt, min_eq_right lt.le, max_eq_left lt.le, Pi.single_eq_same]
  · exact sum_eq_zero fun k _ => by rw [off (by simp [e, e']), neg_zero, ite_self, ite_self]
theorem lead_spec {C : Finset Party} {a : Party} (m : a ∈ honest N C) : lead N C ∈ honest N C ∧ lead N C ≤ a := by
  rw [lead, dif_pos ⟨a, m⟩]; exact ⟨min'_mem .., min'_le _ _ m⟩
theorem honest_insert {C : Finset Party} {i a : Party} : a ∈ honest N (insert i C) ↔ a ∈ honest N C ∧ a ≠ i := by
  simp only [mem_honest, mem_insert, not_or]; tauto
/-- What is left after a fall gives what was left before it. -/
theorem Flow.before (zero : o.2.2.2 = 0) {μ m : Moved} {C : Finset Party} {i : Party} (hi : i ∈ honest N C)
    (f : Flow N h o μ (insert i C) (next N o i C m)) : Flow N h o μ C m := by
  obtain ⟨safe, ne⟩ := honest_insert.1 f.safe
  obtain ⟨l, -⟩ := lead_spec f.safe
  obtain ⟨l₀, l₁⟩ := honest_insert.1 l
  have row (j) : (μ - next N o i C m) (min i j, max i j) = 0 := sub_eq_zero.2 (f.shown _ (by
    rcases le_total i j with e | e
    · exact .inl (by rw [min_eq_left e]; exact mem_insert_self ..)
    · exact .inr (by rw [max_eq_left e]; exact mem_insert_self ..)))
  by_cases e : i = lead N C
  · have lt : i < lead N (insert i C) := lt_of_le_of_ne (e ▸ (lead_spec l₀).2) l₁.symm
    have step : next N o i C m = m + Pi.single (i, lead N (insert i C)) o := by
      rw [next, if_pos e]; funext p
      by_cases u : p = (i, lead N (insert i C))
      · rw [u, update_self, Pi.add_apply, Pi.single_eq_same]
      · rw [update_of_ne u, Pi.add_apply, Pi.single_eq_of_ne u, add_zero]
    have split : μ - m = (μ - next N o i C m) + Pi.single (i, lead N (insert i C)) o := by rw [step]; abel
    refine ⟨safe, fun p hp => ?_, fun p => ?_, fun a ha => ?_⟩
    · rw [f.shown p (hp.imp mem_insert_of_mem mem_insert_of_mem), step, Pi.add_apply, Pi.single_eq_of_ne, add_zero]
      rintro rfl
      exact hp.elim (mem_honest.1 hi).2 (mem_honest.1 l₀).2
    · rw [f.check, step, Pi.add_apply, Pi.single_apply]
      split_ifs
      · exact (congrArg (_ + ·) zero).trans (add_zero _)
      · rw [add_zero]
    · rw [split, signed_add, signed_single lt (mem_honest.1 hi).1 (mem_honest.1 l₀).1, carrier, ← e]
      by_cases u : a = i
      · rw [if_pos u, u, signed_zero row, if_neg ne.symm, zero_add, add_zero, if_pos rfl]
      · have := f.sums a (honest_insert.2 ⟨ha, u⟩)
        rw [if_neg u, if_neg u, add_right_comm, this, carrier]
        split_ifs
        exacts [add_neg_cancel _, add_zero _]
  · have same : lead N (insert i C) = lead N C := le_antisymm
      (lead_spec (honest_insert.2 ⟨(lead_spec hi).1, Ne.symm e⟩)).2 (lead_spec l₀).2
    rw [next, if_neg e] at f row
    refine ⟨safe, fun p hp => f.shown p (hp.imp mem_insert_of_mem mem_insert_of_mem), f.check, fun a ha => ?_⟩
    by_cases u : a = i
    · rw [u, signed_zero row, if_neg ne.symm, carrier, if_neg e, add_zero]
    · rw [f.sums a (honest_insert.2 ⟨ha, u⟩), carrier, carrier, same]
/-- At the end nothing is left. -/
theorem Flow.done {m : Moved} {C : Finset Party} (safe : h ∈ honest N C) (e : lead N C = h) : Flow N h o m C m :=
  ⟨safe, fun _ _ => rfl, fun _ => rfl, fun a _ => by rw [sub_self, signed_zero fun _ => rfl, zero_add, carrier, e]⟩
end Graupel.Adaptive.Keygen.Back.Gather.Carry
