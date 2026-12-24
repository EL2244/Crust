import Refine.ChainRelay.Spec.Draw
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
/-! The draw of a set of peers, from the clauses on price, credit and turns. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf}

theorem bill_peer {t : Turn} {b : Bill} (h : b ∈ t.bill C) : b.peer = t.ask.peer := by
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

theorem one_peer (x p : ℕ) (g : Turn → ℕ) : ∀ l : List Turn,
    (∀ t ∈ l, t.ask.peer = p → x * g t ≤ (((t.bill C).filter (·.paid)).map (·.amount)).getD 0) →
    x * ((l.filter (·.ask.peer = p)).map g).sum ≤
      (((l.filterMap (·.bill C)).filter fun b => b.peer = p ∧ b.paid).map (·.amount)).sum
  | [], _ => by simp
  | t :: l, h => by
    have ih := one_peer x p g l fun u hu => h u (by simp [hu])
    have ht := h t (by simp)
    rw [List.filter_cons, List.filterMap_cons]
    cases e : t.bill C with
    | none =>
      split
      · rename_i c
        have := ht (of_decide_eq_true c)
        simp only [e, Option.filter_none, Option.map_none, Option.getD_none] at this
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
      · exact ih
    | some b =>
      have hb : b.peer = t.ask.peer := bill_peer e
      simp only [List.filter_cons, hb]
      by_cases c : t.ask.peer = p
      · have := ht c
        cases paid : b.paid <;> simp [e, paid, Option.filter] at this <;>
          simp only [c, decide_true, if_true, true_and, List.map_cons, List.sum_cons, Nat.mul_add, Bool.false_eq_true,
            decide_false, if_false]
        · rcases this with h0 | h0 <;> simp only [h0, Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at ih ⊢ <;> omega
        · omega
      · simpa [c] using ih

theorem by_peer (S : Finset ℕ) (g : Turn → ℕ) : ∀ l : List Turn,
    ((l.filter (·.ask.peer ∈ S)).map g).sum = ∑ p ∈ S, ((l.filter (·.ask.peer = p)).map g).sum
  | [] => by simp
  | t :: l => by
    have e : ∀ p, (((t :: l).filter (·.ask.peer = p)).map g).sum =
        (if t.ask.peer = p then g t else 0) + ((l.filter (·.ask.peer = p)).map g).sum := fun p => by
      by_cases c : t.ask.peer = p <;> simp [List.filter_cons, c]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, ← by_peer S g l]
    by_cases c : t.ask.peer ∈ S <;> simp [List.filter_cons, c]

theorem sum_dear (S : Finset ℕ) (x : ℕ) : ∀ l : List Turn,
    ((l.filter fun t => t.ask.peer ∈ S ∧ t.dear C x).map (·.parts C)).sum =
      ((l.filter (·.ask.peer ∈ S)).map fun t => if t.dear C x then t.parts C else 0).sum
  | [] => rfl
  | t :: l => by
    have ih := sum_dear S x l
    by_cases c : t.ask.peer ∈ S <;> cases e : t.dear C x <;> simp_all [List.filter_cons]

theorem no_bill {t : Turn} (h : t.bill C = none) : t.parts C = 0 := by
  unfold Turn.parts; rw [h]; split <;> simp_all

theorem mixed {events : List Event} {out : List Action} (priced : Priced C events out) (floored : Floored C events)
    (ordered : Ordered C events) : Mixed C events out := by
  intro share len x S hs hl card
  have bills_eq : bills C events = (turns C events).filterMap (·.bill C) := by
    rw [ordered.1, turns, List.filterMap_flatMap]
  have each : ∀ p ∈ S, x * (((turns C events).filter (·.ask.peer = p)).map
      fun t => if t.dear C x then t.parts C else 0).sum ≤
      (C.n - 1 - C.faults) * len + share * len * out.countP (·.announces []) := fun p hp => by
    refine (one_peer x p _ _ fun t ht e => ?_).trans (bills_eq ▸ priced.2.2.2 share len p hs hl)
    split
    case isFalse => simp
    rename_i dear
    cases hb : t.bill C with
    | none => simp [no_bill hb]
    | some b =>
      obtain ⟨low, fresh⟩ : x ≤ b.price ∧ b.repeated = false := by simpa [Turn.dear, hb] using dear
      have paid : b.paid = true := by
        rcases (priced.2.1 b (bills_eq ▸ List.mem_filterMap.2 ⟨t, ht, hb⟩)).2.1 with h | h | h
        · exact h
        · simp [hs] at h
        · simp [fresh] at h
      cases hk : keptFor t.state t.ask with
      | none => unfold Turn.parts; rw [hk]; simp
      | some k =>
        obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ht
        obtain ⟨bytes, -, amount, length⟩ := (floored i t hi k hk).2 b hb
        have : t.parts C = bytes := by unfold Turn.parts; rw [hk, hb]; simp only; omega
        simp only [this, Option.filter, paid, if_true, Option.map_some, Option.getD_some, amount]
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ low
  rw [sum_dear, by_peer]
  rcases Nat.eq_zero_or_pos x with rfl | pos
  · rw [Finset.card_eq_zero.1 (Nat.le_zero.1 card)]; simp
  · refine Nat.le_of_mul_le_mul_left ?_ pos
    rw [Finset.mul_sum]
    exact (Finset.sum_le_card_nsmul _ _ _ each).trans (Nat.mul_le_mul_right _ card)

theorem drawn {events : List Event} {out : List Action} (priced : Priced C events out) (floored : Floored C events)
    (ordered : Ordered C events) : Drawn C events out := by
  intro share len x S hs hl card calm
  refine le_of_eq_of_le ?_ (mixed priced floored ordered share len x S hs hl card)
  rw [sum_dear]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
  cases hb : t.bill C with
  | none => simp [no_bill hb]
  | some b => simp [Turn.dear, hb, calm t ht (of_decide_eq_true hp) b hb]

end Refine.ChainRelay.Spec
