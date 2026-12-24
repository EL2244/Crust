import MoulinMajority.Sealed.Adaptive.Late.Proof.Plan
import MoulinMajority.Adaptive.Proof.TopSum
/-! # The simulators that are told the final set, summed over all sets, with late names -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {τ : Type}

theorem late_orderly {h : Falling G (Stand G × τ)} (keep : ∀ x z, z.1.Orderly → ∀ r ∈ (h x z).support, r.2.1.Orderly) (x z)
    (hz : z.1.Orderly) : ∀ r ∈ (lateOf h x z).support, r.2.1.Orderly :=
  keep x _ (orderly_same hz (by cases x <;> rfl))
variable (g : Oracles)
variable (A : Prog (Act G) Act.Reply Win)
theorem simOn_le {P : Finset (Party G)} {ι : Type} (s : Finset ι) {E : List (Party G) → Prop} {F : ι → List (Party G) → Prop}
    (h : ∀ l, E l → ∃ i ∈ s, F i l) : simOn g (lateOf (simHost g P)) E A ≤ ∑ i ∈ s, simOn g (lateOf (simHost g P)) (F i) A := by
  unfold simOn
  rw [← val_sum]
  refine val_le_on (fun _ => True) (fun _ _ _ _ _ => trivial) (fun o z _ => ?_) _ _ trivial
  split_ifs with c
  · obtain ⟨i, hi, f⟩ := h _ c.2
    exact le_trans (by rw [if_pos ⟨c.1, f⟩]) (single_le_sum (f := fun i => if z.2 = false ∧ F i z.1.1.falls then simWin g o z.1 else 0)
      (fun _ _ => zero_le) hi)
  · exact zero_le
theorem simOn_parts (P : Finset (Party G)) : simOn g (lateOf (simHost g P)) (·.toFinset = P) A + ∑ j ∈ Pᶜ, simOn g (lateOf (simHost g P)) (Next P j) A ≤
    simOn g (lateOf (simHost g P)) (FellFirst P) A := by
  unfold simOn
  rw [← val_sum, ← val_add]
  refine val_le_on (·.1.1.Orderly) (flagged_keeps (late_orderly (sim_orderly g P))) (fun o z hz => ?_) _ _ orderly_init
  by_cases c : z.2 = false ∧ z.1.1.falls.toFinset = P
  · rw [if_pos c, if_pos ⟨c.1, first_of_all hz.1 c.2⟩, sum_eq_zero, add_zero]
    exact fun j hj => if_neg fun d => mem_compl.1 hj (c.2 ▸ List.mem_toFinset.2 (List.mem_of_getElem? d.2.2))
  · rw [if_neg c, zero_add]
    by_cases d : ∃ j, z.2 = false ∧ Next P j z.1.1.falls
    · obtain ⟨j, d⟩ := d
      rw [if_pos ⟨d.1, d.2.1⟩]
      refine (sum_le_sum_of_subset (subset_univ _)).trans ((sum_eq_single j (fun i _ ne => if_neg fun e => ne ?_) fun h => absurd (mem_univ _) h).trans_le ?_)
      · exact Option.some.inj (e.2.2.symm.trans d.2.2)
      · rw [if_pos d]
    · exact (sum_eq_zero fun j _ => if_neg fun e => d ⟨j, e⟩).trans_le zero_le
theorem borne_step (more : MoreLate) (fit : G.Fit) (n : ℕ) : ∑ P ∈ borne G n, simOn g (lateOf (simHost g P)) (·.toFinset = P) A +
    ∑ Q ∈ borne G (n + 1), simOn g (lateOf (simHost g Q)) (FellFirst Q) A ≤ ∑ P ∈ borne G n, simOn g (lateOf (simHost g P)) (FellFirst P) A := by
  refine le_trans (add_le_add le_rfl ?_) (sum_add_distrib.symm.trans_le (sum_le_sum fun P _ => simOn_parts g A P))
  refine le_trans (sum_le_sum fun Q hQ => ?_) (borne_pairs (fun P j => simOn g (lateOf (simHost g P)) (Next P j) A) n)
  obtain ⟨b, c⟩ := (mem_filter.1 hQ).2
  refine (simOn_le g A Q fun l => first_last c).trans (sum_le_sum fun j hj => ?_)
  have := more G g (Q.erase j) j A fit (notMem_erase _ _) (by rwa [insert_erase hj])
  rwa [insert_erase hj] at this
/-- The values of the simulators on their own final sets sum to at most the value of the simulator that is told nothing. -/
theorem told_sum (more : MoreLate) (fit : G.Fit) : ∑ C with G.Bears C, simOn g (lateOf (simHost g C)) (·.toFinset = C) A ≤
    val (lateOf (simHost g ∅)) (simWin g) A SimStand.init := by
  have up (n : ℕ) : ∑ m ∈ range n, ∑ P ∈ borne G m, simOn g (lateOf (simHost g P)) (·.toFinset = P) A +
      ∑ P ∈ borne G n, simOn g (lateOf (simHost g P)) (FellFirst P) A ≤ val (lateOf (simHost g ∅)) (simWin g) A SimStand.init := by
    induction n with
    | zero =>
      rw [range_zero, sum_empty, zero_add, val_flagged _ _ _ _ false]
      refine (sum_le_sum_of_subset (t := {∅}) fun P hP => mem_singleton.2 (card_eq_zero.1 (mem_filter.1 hP).2.2)).trans ?_
      rw [sum_singleton]
      exact val_le_on (fun _ => True) (fun _ _ _ _ _ => trivial) (fun o z _ => by split_ifs; exacts [le_rfl, zero_le]) _ _ trivial
    | succ n ih => rw [sum_range_succ, add_assoc]; exact (add_le_add le_rfl (borne_step g A more fit n)).trans ih
  refine le_trans (le_of_eq ?_) (le_self_add.trans (up (G.n + 1)))
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (G.n + 1)) fun P _ => mem_range.2 (Nat.lt_succ_of_le (by simpa using card_le_univ P))]
  exact sum_congr rfl fun m _ => sum_congr (by ext P; simp [borne]) fun _ _ => rfl
end MoulinMajority.Adaptive.Late
