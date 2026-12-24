import MoulinHelped.Adaptive.Proof.TopVal
/-! # The simulators that are told the final set, summed over all sets -/
open Common.Hop
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} (g : Oracles)

/-- The first falls are those of P. -/
def FellFirst (P : Finset (Party G)) (l : List (Party G)) : Prop := (l.take #P).toFinset = P
theorem first_of_all {P : Finset (Party G)} {l : List (Party G)} (h : l.Nodup) (e : l.toFinset = P) : FellFirst P l := by
  unfold FellFirst; rw [← e, List.toFinset_card_of_nodup h, List.take_length]
theorem first_last {Q : Finset (Party G)} {l : List (Party G)} {n : ℕ} (c : #Q = n + 1) (h : FellFirst Q l) : ∃ j ∈ Q, Next (Q.erase j) j l := by
  unfold FellFirst at h
  rw [c] at h
  have len : n < l.length := by
    have := List.toFinset_card_le (l.take (n + 1)); rw [h, c, List.length_take] at this; omega
  have e : insert l[n] (l.take n).toFinset = Q := by
    rw [← h, List.take_succ, List.getElem?_eq_getElem len]; ext i
    simp only [List.mem_toFinset, mem_insert, List.mem_append, Option.toList, List.mem_singleton, or_comm]
  have out : l[n] ∉ (l.take n).toFinset := fun m => by
    have := List.toFinset_card_le (l.take n); rw [insert_eq_of_mem m] at e; rw [e, c, List.length_take] at this; omega
  have mem : l[n] ∈ Q := e ▸ mem_insert_self ..
  refine ⟨l[n], mem, ?_⟩
  unfold Next
  rw [card_erase_of_mem mem, c, Nat.add_sub_cancel]
  exact ⟨by rw [← e, erase_insert out], List.getElem?_eq_getElem len⟩
theorem bears_mono {P Q : Finset (Party G)} (h : P ⊆ Q) (b : G.Bears Q) : G.Bears P :=
  fun ρ => (card_le_card (inter_subset_inter_left h)).trans (b ρ)

variable (A : Prog (Act G) Act.Reply Win)
theorem simOn_le {P : Finset (Party G)} {ι : Type} (s : Finset ι) {E : List (Party G) → Prop} {F : ι → List (Party G) → Prop}
    (h : ∀ l, E l → ∃ i ∈ s, F i l) : simOn g (simHost g P) E A ≤ ∑ i ∈ s, simOn g (simHost g P) (F i) A := by
  unfold simOn
  rw [← val_sum]
  refine val_le_on (fun _ => True) (fun _ _ _ _ _ => trivial) (fun o z _ => ?_) _ _ trivial
  split_ifs with c
  · obtain ⟨i, hi, f⟩ := h _ c.2
    exact le_trans (by rw [if_pos ⟨c.1, f⟩]) (single_le_sum (f := fun i => if z.2 = false ∧ F i z.1.1.falls then simWin g o z.1 else 0)
      (fun _ _ => zero_le) hi)
  · exact zero_le
theorem simOn_parts (P : Finset (Party G)) : simOn g (simHost g P) (·.toFinset = P) A + ∑ j ∈ Pᶜ, simOn g (simHost g P) (Next P j) A ≤
    simOn g (simHost g P) (FellFirst P) A := by
  unfold simOn
  rw [← val_sum, ← val_add]
  refine val_le_on (·.1.1.Orderly) (flagged_keeps (sim_orderly g P)) (fun o z hz => ?_) _ _ orderly_init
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
/-- The sets of n parties that the committees bear. -/
def borne (G : Setup) (n : ℕ) : Finset (Finset (Party G)) := {P | G.Bears P ∧ #P = n}
theorem borne_pairs (f : Finset (Party G) → Party G → ℝ≥0∞) (n : ℕ) :
    ∑ Q ∈ borne G (n + 1), ∑ j ∈ Q, f (Q.erase j) j ≤ ∑ P ∈ borne G n, ∑ j ∈ Pᶜ, f P j := by
  rw [sum_sigma', sum_sigma']
  refine le_trans (le_of_eq (sum_image (g := fun x : (_ : Finset (Party G)) × Party G => (⟨x.1.erase x.2, x.2⟩ : (_ : Finset (Party G)) × Party G))
    (f := fun x => f x.1 x.2) fun x hx y hy e => ?_).symm) (sum_le_sum_of_subset fun y hy => ?_)
  · obtain ⟨e1, e2⟩ := Sigma.mk.inj e
    obtain e2 := eq_of_heq e2
    have hx := (mem_sigma.1 (mem_coe.1 hx)).2
    have hy := (mem_sigma.1 (mem_coe.1 hy)).2
    exact Sigma.ext (by rw [← insert_erase hx, e1, e2, insert_erase hy]) (heq_of_eq e2)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨hQ, hj⟩ := mem_sigma.1 hx
    obtain ⟨b, c⟩ := (mem_filter.1 hQ).2
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, bears_mono (erase_subset ..) b, by rw [card_erase_of_mem hj, c]; rfl⟩,
      mem_compl.2 (notMem_erase _ _)⟩
theorem borne_step (more : OneMore) (fit : G.Fit) (n : ℕ) : ∑ P ∈ borne G n, simOn g (simHost g P) (·.toFinset = P) A +
    ∑ Q ∈ borne G (n + 1), simOn g (simHost g Q) (FellFirst Q) A ≤ ∑ P ∈ borne G n, simOn g (simHost g P) (FellFirst P) A := by
  refine le_trans (add_le_add le_rfl ?_) (sum_add_distrib.symm.trans_le (sum_le_sum fun P _ => simOn_parts g A P))
  refine le_trans (sum_le_sum fun Q hQ => ?_) (borne_pairs (fun P j => simOn g (simHost g P) (Next P j) A) n)
  obtain ⟨b, c⟩ := (mem_filter.1 hQ).2
  refine (simOn_le g A Q fun l => first_last c).trans (sum_le_sum fun j hj => ?_)
  have := more G g (Q.erase j) j A fit (notMem_erase _ _) (by rwa [insert_erase hj])
  rwa [insert_erase hj] at this
/-- The values of the simulators on their own final sets sum to at most the value of the simulator that is told nothing. -/
theorem told_sum (more : OneMore) (fit : G.Fit) : ∑ C with G.Bears C, simOn g (simHost g C) (·.toFinset = C) A ≤
    val (simHost g ∅) (simWin g) A SimStand.init := by
  have up (n : ℕ) : ∑ m ∈ range n, ∑ P ∈ borne G m, simOn g (simHost g P) (·.toFinset = P) A +
      ∑ P ∈ borne G n, simOn g (simHost g P) (FellFirst P) A ≤ val (simHost g ∅) (simWin g) A SimStand.init := by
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
end MoulinHelped.Adaptive
