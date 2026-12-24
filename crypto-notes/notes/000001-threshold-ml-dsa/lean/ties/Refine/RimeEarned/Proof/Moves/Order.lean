import Refine.RimeEarned.Proof.Math.Rows
/-! # The order of the sets of ranks -/
noncomputable section
namespace Refine.RimeEarned.Sets
open List
/-- The ranks r below n for which x has bit n - 1 - r. -/
def ranks (n x : ℕ) : List ℕ := (range n).filter fun r => x.testBit (n - 1 - r)
/-- The sets of the first k words from 2^n - 1 down. -/
def down (n k : ℕ) : List (List ℕ) := (range k).map fun b => ranks n (2 ^ n - 1 - b)
/-- The entries of cost below c, by cost. -/
def byCost (L : List (List ℕ)) (c : ℕ) : List (List ℕ) := (range c).flatMap fun d => L.filter (cost · = d)

theorem filter_split {p q : ℕ → Bool} {n r : ℕ} (hr : r < n) (h : ∀ i < r, p i = q i) (hp : p r) (hq : ¬ q r) :
    ∃ pre t t', (range n).filter p = pre ++ r :: t ∧ (range n).filter q = pre ++ t' ∧ ∀ b ∈ t', r < b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = r + 1 + m := ⟨n - (r + 1), by omega⟩
  refine ⟨(range r).filter p, ((range m).map (r + 1 + ·)).filter p, ((range m).map (r + 1 + ·)).filter q, ?_, ?_, fun b hb => ?_⟩
  · rw [range_add, range_succ, filter_append, filter_append, filter_cons_of_pos hp, filter_nil, append_assoc]; rfl
  · rw [range_add, range_succ, filter_append, filter_append, filter_cons_of_neg hq, filter_nil, append_nil,
      filter_congr fun i hi => h i (mem_range.1 hi)]
  · obtain ⟨i, -, rfl⟩ := mem_map.1 (mem_of_mem_filter hb)
    omega
/-- The larger word has the least rank in which the two sets differ. -/
theorem ranks_split {n x y : ℕ} (hx : x < 2 ^ n) (h : y < x) :
    ∃ pre r t t', ranks n x = pre ++ r :: t ∧ ranks n y = pre ++ t' ∧ ∀ b ∈ t', r < b := by
  obtain ⟨i, h1, h2⟩ := Nat.exists_most_significant_bit (n := x ^^^ y) (by rw [Ne, Nat.xor_eq_zero_iff]; omega)
  have above j (hj : i < j) : x.testBit j = y.testBit j := by simpa using h2 j hj
  have ne : x.testBit i ≠ y.testBit i := by simpa using h1
  have hi : x.testBit i = true := by
    by_contra c
    have := Nat.lt_of_testBit (n := x) (m := y) i (by simpa using c) (by cases e : y.testBit i <;> simp_all) above
    omega
  have lt : i < n := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
    cases hi
  have e : n - 1 - (n - 1 - i) = i := by omega
  obtain ⟨pre, t, t', a⟩ := filter_split (p := fun r => x.testBit (n - 1 - r)) (q := fun r => y.testBit (n - 1 - r)) (n := n)
    (r := n - 1 - i) (by omega) (fun j hj => above _ (by omega)) (by rw [e]; exact hi) (by rw [e]; exact fun c => ne (hi.trans c.symm))
  exact ⟨pre, _, t, t', a⟩
theorem cost_append (a b : List ℕ) : cost (a ++ b) = cost a + cost b := by simp [cost]
theorem ranks_order {n x y : ℕ} (hx : x < 2 ^ n) (h : y < x) :
    ranks n x ≠ ranks n y ∧ (cost (ranks n x) = cost (ranks n y) → ranks n x < ranks n y) := by
  obtain ⟨pre, r, t, t', e1, e2, h3⟩ := ranks_split hx h
  rw [e1, e2]
  refine ⟨fun c => lt_irrefl r (h3 r (by rw [← append_cancel_left c]; exact mem_cons_self)), fun c => ?_⟩
  rcases t' with _ | ⟨b, t'⟩
  · rw [cost_append, cost_append] at c
    simp [cost] at c
  · exact append_left_lt (cons_lt_cons_iff.2 (.inl (h3 b mem_cons_self)))
theorem down_order (n : ℕ) : (down n (2 ^ n)).Pairwise fun a b => a ≠ b ∧ (cost a = cost b → a < b) := by
  rw [down, pairwise_map]
  refine pairwise_lt_range.imp_of_mem fun {a b} ha hb h => ?_
  have := mem_range.1 hb
  exact ranks_order (by omega) (by omega)
theorem down_perm (n : ℕ) : down n (2 ^ n) ~ (range n).sublists := by
  refine (subperm_of_subset ((down_order n).imp (·.1)) fun s hs => ?_).perm_of_length_le (by simp [down])
  obtain ⟨b, -, rfl⟩ := mem_map.1 hs
  exact mem_sublists.2 filter_sublist
theorem byCost_order {L : List (List ℕ)} (h : L.Pairwise fun a b => cost a = cost b → a < b) (c : ℕ) :
    (byCost L c).Pairwise fun a b => cost a < cost b ∨ cost a = cost b ∧ a < b := by
  refine pairwise_flatMap.2 ⟨fun d _ => (h.filter _).imp_of_mem fun {a b} ha hb k => ?_, pairwise_lt_range.imp fun k a ha b hb => ?_⟩
  · have e : cost a = cost b := by
      rw [of_decide_eq_true (mem_filter.1 ha).2, of_decide_eq_true (mem_filter.1 hb).2]
    exact .inr ⟨e, k e⟩
  · exact .inl (by rw [of_decide_eq_true (mem_filter.1 ha).2, of_decide_eq_true (mem_filter.1 hb).2]; exact k)
theorem mem_byCost {L : List (List ℕ)} {c : ℕ} {s : List ℕ} : s ∈ byCost L c ↔ s ∈ L ∧ cost s < c := by
  simp only [byCost, mem_flatMap, mem_range, mem_filter, decide_eq_true_iff]
  exact ⟨fun ⟨d, h1, h2, h3⟩ => ⟨h2, h3 ▸ h1⟩, fun ⟨h1, h2⟩ => ⟨_, h2, h1, rfl⟩⟩
theorem byCost_succ (L : List (List ℕ)) (c : ℕ) : byCost L (c + 1) = byCost L c ++ L.filter (cost · = c) := by
  rw [byCost, range_succ, flatMap_append, flatMap_singleton, byCost]
theorem byCost_prefix (L : List (List ℕ)) {c d : ℕ} (h : c ≤ d) : byCost L c <+: byCost L d := by
  induction h with
  | refl => exact prefix_rfl
  | step _ ih => rw [Nat.succ_eq_add_one, byCost_succ]; exact ih.trans (prefix_append _ _)
/-- A list in the order of the sort, with the same entries, is the sorted list. -/
theorem sorted_eq {L S : List (List ℕ)} [DecidableRel fun a b : List ℕ => cost a < cost b ∨ cost a = cost b ∧ a ≤ b]
    (hL : L.Pairwise fun a b => cost a < cost b ∨ cost a = cost b ∧ a < b) (hS : S.Nodup) (h : ∀ s, s ∈ L ↔ s ∈ S) :
    S.insertionSort (fun a b => cost a < cost b ∨ cost a = cost b ∧ a ≤ b) = L := by
  have : Std.Total fun a b : List ℕ => cost a < cost b ∨ cost a = cost b ∧ a ≤ b := ⟨fun a b => by
    rcases lt_trichotomy (cost a) (cost b) with c | c | c
    · exact .inl (.inl c)
    · exact (le_total a b).imp (fun k => .inr ⟨c, k⟩) fun k => .inr ⟨c.symm, k⟩
    · exact .inr (.inl c)⟩
  have : IsTrans (List ℕ) fun a b => cost a < cost b ∨ cost a = cost b ∧ a ≤ b := ⟨fun a b c h1 h2 => by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl (h1.trans h2)
    · exact .inl (h2.1 ▸ h1)
    · exact .inl (h1.1 ▸ h2)
    · exact .inr ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩
  have nd : L.Nodup := hL.imp fun {a b} k e => by
    subst e
    exact k.elim (lt_irrefl _) fun k => lt_irrefl a k.2
  refine Perm.eq_of_pairwise (le := fun a b => cost a < cost b ∨ cost a = cost b ∧ a ≤ b) (fun a b _ _ h1 h2 => ?_)
    (pairwise_insertionSort _ _) (hL.imp fun k => k.imp_right fun k => ⟨k.1, le_of_lt k.2⟩)
    ((perm_insertionSort _ _).trans ((perm_ext_iff_of_nodup hS nd).2 fun s => (h s).symm))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · omega
  · omega
  · omega
  · exact le_antisymm h1.2 h2.2
theorem cost_le {s : List ℕ} {n : ℕ} (h : s <+ range n) : cost s ≤ s.length * (n + 3) := by
  have := sum_le_card_nsmul (s.map (· + 3)) (n + 3) fun y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hy
    have := mem_range.1 (h.subset hi)
    omega
  simpa [cost] using this
theorem sort_eq (n : ℕ) [DecidableRel fun a b : List ℕ => cost a < cost b ∨ cost a = cost b ∧ a ≤ b] :
    ((range n).sublists.filter (·.length ≤ 5)).insertionSort (fun a b => cost a < cost b ∨ cost a = cost b ∧ a ≤ b) =
      byCost ((down n (2 ^ n)).filter (·.length ≤ 5)) (5 * (n + 3) + 1) := by
  refine sorted_eq (byCost_order (((down_order n).imp (·.2)).filter _) _) ((nodup_sublists.2 nodup_range).filter _) fun s => ?_
  rw [mem_byCost, mem_filter, mem_filter, (down_perm n).mem_iff, and_iff_left_iff_imp]
  rintro ⟨h1, h2⟩
  have := cost_le (mem_sublists.1 h1)
  have := Nat.mul_le_mul_right (n + 3) (of_decide_eq_true h2)
  omega
theorem many (n : ℕ) : n.choose 5 ≤ ((range n).sublists.filter (·.length ≤ 5)).length := by
  have := (subperm_of_subset (l₂ := (range n).sublists.filter (·.length ≤ 5)) (nodup_sublistsLen 5 (nodup_range (n := n)))
    fun s hs => by
      obtain ⟨h1, h2⟩ := mem_sublistsLen.1 hs
      exact mem_filter.2 ⟨mem_sublists.2 h1, decide_eq_true h2.le⟩).length_le
  rwa [length_sublistsLen, length_range] at this
/-- The sets of at most five ranks, in the order of the words. -/
def small : List (List ℕ) := (down 16 (2 ^ 16)).filter (·.length ≤ 5)
theorem moves_eq : moves = byCost small 96 := by
  unfold moves small
  exact sort_eq 16
theorem moves_length : 4096 ≤ moves.length := by
  unfold moves
  rw [length_insertionSort]
  exact le_trans (by decide) (many 16)
end Refine.RimeEarned.Sets
