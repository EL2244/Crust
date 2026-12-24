import Refine.QuorumLock.Proof.Field
import Refine.QuorumLock.Proof.Choice
/-! # The module search -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Polynomial Finset Rust quorum_lock
open _root_.QuorumLock.Opening
open scoped Classical
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec

abbrev Flags := Std.Array Bool 200#usize

def count (n : ℕ) (w : Flags) : ℕ := ∑ i ∈ range n, if w.val[i]! = true then 1 else 0
theorem count_le (n : ℕ) (w : Flags) : count n w ≤ n :=
  (sum_le_card_nsmul _ _ 1 fun _ _ => by split <;> omega).trans (by simp)
theorem card_members (n : ℕ) (w : Flags) : (members n w).card = count n w := by
  rw [members, card_filter, Fin.sum_univ_eq_sum_range fun i => if w.val[i]! = true then 1 else 0, count]
theorem mem_members {n : ℕ} {w : Flags} {i : Fin n} : i ∈ members n w ↔ w.val[i.val]! = true := by simp [members]
theorem card_below {n : ℕ} (w : Flags) (i : Fin n) : ((members n w).filter (· < i)).card = count i.val w := by
  rw [members, filter_filter, card_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range fun j => if w.val[j]! = true ∧ j < i.val then 1 else 0, count,
    ← sum_subset (range_subset_range.2 i.isLt.le) fun j _ hj => by simp_all]
  exact sum_congr rfl fun j hj => by simp [mem_range.1 hj]
theorem members_clear {n : ℕ} (hn : n ≤ 200) (w : Flags) (u : Usize) (h : u.val < n) :
    members n (w.set u false) = (members n w).erase ⟨u.val, h⟩ := by
  ext i
  rw [mem_erase, mem_members, mem_members, Array.set_val_eq, get_set (by simp; omega), Ne, Fin.ext_iff]
  split <;> simp [*]

@[step] theorem size_spec (w : Flags) (n : Usize) (hn : n.val ≤ 200) : search.size w n ⦃ r => r.val = count n.val w ⦄ := by
  unfold search.size search.size_loop
  refine index_loop _ (fun k (c : Usize) => c.val = count k w) _ _ _ _ (by simp) (by simp [count]) ?_ ?_
  · intro k it it' c hk e h
    simp only [search.size_loop.body, e, bind_tc_ok]
    have := count_le k.val w
    step*
    · exact ⟨_, rfl, by rw [count, sum_range_succ, ← count, if_pos (by simp_all)]; omega⟩
    · exact ⟨_, rfl, by rw [count, sum_range_succ, ← count, if_neg (by simp_all)]; omega⟩
  · intro it it' c e h
    simpa [search.size_loop.body, e] using h

theorem first_spec (w : Flags) (n t : Usize) (hn : n.val ≤ 200) :
    search.first w n t ⦃ r => ∀ N, n.val = N → members N r = lowest t.val (members N w) ⦄ := by
  unfold search.first search.first_loop
  refine index_loop _ (fun k (s : Flags × Usize) => s.2.val = min t.val (count k w) ∧
    ∀ j < 200, s.1.val[j]! = true ↔ j < k ∧ w.val[j]! = true ∧ count j w < t.val) _ _ _ _ (by simp)
    ⟨by simp [count], fun j hj => by rw [get_repeat _ (by simpa using hj)]; simp⟩ ?_ ?_
  · rintro k it it' ⟨o, c⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [search.first_loop.body, e, bind_tc_ok]
    have := count_le k.val w
    have hc : count (k.val + 1) w = count k.val w + if w.val[k.val]! = true then 1 else 0 := sum_range_succ _ _
    step*
    refine ⟨_, rfl, by simp_all <;> scalar_tac, fun j hj => ?_⟩
    rw [a_post, Array.set_val_eq, get_set (by simp; omega)]
    split
    · subst j; simp_all <;> scalar_tac
    · rw [h2 j hj]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
  · rintro it it' ⟨o, c⟩ e ⟨h1, h2⟩
    simp only [search.first_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rintro _ rfl
    ext i
    rw [lowest, mem_filter, card_below, mem_members, mem_members, h2 i (by omega)]
    simp
attribute [step] first_spec

/-- The table rej holds the relation R on n parties. -/
structure Graph (rej : Slice Flags) (n : ℕ) (R : Fin n → Fin n → Prop) : Prop where
  len : rej.val.length = n
  most : n ≤ 200
  rel : ∀ i j : Fin n, rej.val[i.val]!.val[j.val]! = true ↔ R i j
variable {rej : Slice Flags} {n : ℕ} {R : Fin n → Fin n → Prop}

/-- A loop that writes the flag of each party. -/
theorem flags_loop (body : Span × Flags → Result (ControlFlow (Span × Flags) Flags)) (b : Usize) (hb : b.val = n)
    (hn : n ≤ 200) (W : Finset (Fin n)) (s : Flags)
    (hs : ∀ (i : Usize) (h : i.val < n) it it' x, nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ v, (v = true ↔ ⟨i.val, h⟩ ∈ W) ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => members n r = W ⦄ := by
  refine spec_mono (fill_loop body (fun i v => ∀ h : i < n, v = true ↔ ⟨i, h⟩ ∈ W) _ b s (by simp) (by simp; omega)
    (fun i it it' x _ hi e _ _ => spec_mono (hs i (hb ▸ hi) it it' x e) fun _ ⟨v, h1, h2⟩ => ⟨v, fun _ => h1, h2⟩) hd) ?_
  rintro r ⟨h, -⟩
  ext i
  rw [mem_members, h i (by simp) (hb ▸ i.isLt) i.isLt]

@[step] theorem rejecters_spec (G : Graph rej n R) (w : Flags) (u : Usize) (hu : u.val < n) :
    search.rejecters rej w u ⦃ r => members n r = rejecters R (members n w) ⟨u.val, hu⟩ ⦄ := by
  unfold search.rejecters search.rejecters_loop
  have := G.len; have := G.most
  refine flags_loop _ _ (by simp [G.len]) G.most _ _ (fun x hx it it' o e => ?_) fun it it' o e => ?_
  · simp only [search.rejecters_loop.body, e, bind_tc_ok]
    have h := G.rel ⟨x.val, hx⟩ ⟨u.val, hu⟩
    step as ⟨b, hb⟩
    split <;> step* <;> cases ‹_ = Std.Array.set _ _ _› <;> refine ⟨_, ?_, rfl⟩ <;> simp_all [rejecters, mem_members]
  · simp [search.rejecters_loop.body, e]

@[step] theorem conflicts_spec (G : Graph rej n R) (w : Flags) (u : Usize) (hu : u.val < n) :
    search.conflicts rej w u ⦃ r => members n r = conflicts R (members n w) ⟨u.val, hu⟩ ⦄ := by
  unfold search.conflicts search.conflicts_loop
  have := G.len; have := G.most
  refine flags_loop _ _ (by simp [G.len]) G.most _ _ (fun x hx it it' o e => ?_) fun it it' o e => ?_
  · simp only [search.conflicts_loop.body, e, bind_tc_ok]
    have h := G.rel ⟨x.val, hx⟩ ⟨u.val, hu⟩
    have h' := G.rel ⟨u.val, hu⟩ ⟨x.val, hx⟩
    step as ⟨b, hb⟩
    split
    · simp only [bind_assoc_eq]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      split <;> step* <;> cases ‹_ = Std.Array.set _ _ _› <;> refine ⟨_, ?_, rfl⟩ <;> simp_all [conflicts, mem_members]
    · step*
      cases ‹_ = Std.Array.set _ _ _› <;> refine ⟨_, ?_, rfl⟩ <;> simp_all [conflicts, mem_members]
  · simp [search.conflicts_loop.body, e]

theorem without_spec (w v : Flags) (b : Usize) (hb : b.val = n) (hn : n ≤ 200) :
    search.without w v b ⦃ r => members n r = members n w \ members n v ⦄ := by
  unfold search.without search.without_loop
  refine flags_loop _ _ hb hn _ _ (fun x hx it it' o e => ?_) fun it it' o e => ?_
  · simp only [search.without_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    split <;> step* <;> cases ‹_ = Std.Array.set _ _ _› <;> refine ⟨_, ?_, rfl⟩ <;> simp_all [mem_members]
  · simp [search.without_loop.body, e]

@[step] theorem accuses_spec (G : Graph rej n R) (w : Flags) (x : Usize) (hx : x.val < n) :
    search.accuses rej w x ⦃ r => r = true ↔ ∃ j ∈ members n w, R ⟨x.val, hx⟩ j ⦄ := by
  unfold search.accuses search.accuses_loop
  have := G.len; have := G.most
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ∃ j ∈ members n w, j.val < k ∧ R ⟨x.val, hx⟩ j) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' b hj e h
    have hj' : j.val < n := by simpa [G.len] using hj
    have hr := G.rel ⟨x.val, hx⟩ ⟨j.val, hj'⟩
    have key : (∃ i ∈ members n w, i.val < j.val + 1 ∧ R ⟨x.val, hx⟩ i) ↔
        b = true ∨ (w.val[j.val]! = true ∧ R ⟨x.val, hx⟩ ⟨j.val, hj'⟩) := by
      rw [h]
      refine ⟨fun ⟨i, a, c, d⟩ => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | c
        · exact .inl ⟨i, a, c, d⟩
        · obtain rfl : i = ⟨j.val, hj'⟩ := Fin.ext c
          exact .inr ⟨(mem_members (i := ⟨j.val, hj'⟩)).1 a, d⟩
      · rintro (⟨i, a, c, d⟩ | ⟨a, d⟩)
        exacts [⟨i, a, by omega, d⟩, ⟨⟨j.val, hj'⟩, (mem_members (i := ⟨j.val, hj'⟩)).2 a, by simp, d⟩]
    simp only [search.accuses_loop.body, e, bind_tc_ok, key]
    clear key h
    step* <;> simp_all
  · intro it it' b e h
    simp only [search.accuses_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [G.len] using h⟩

@[step] theorem finish_spec (G : Graph rej n R) (w : Flags) (t : Usize) (sets : alloc.vec.Vec Flags)
    (hs : sets.val.length ≤ 200) : search.finish rej w t sets ⦃ r =>
      r.val.map (members n) = sets.val.map (members n) ++ finish R t.val (members n w) ∧ r.val.length ≤ sets.val.length + 1 ⦄ := by
  unfold search.finish search.finish_loop
  have := G.len; have := G.most
  refine spec_bind (flags_loop _ _ (by simp [G.len]) G.most (members n w \ accusers R (members n w)) _
    (fun x hx it it' o e => ?_) fun it it' o e => ?_) fun rest h => ?_
  · simp only [search.finish_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    split <;> step* <;> cases ‹_ = Std.Array.set _ _ _› <;> refine ⟨_, ?_, rfl⟩ <;> simp_all [accusers, mem_members]
  · simp [search.finish_loop.body, e]
  · have hl : rej.len.val = n := by simp [G.len]
    step as ⟨c, hc⟩
    rw [hl, ← card_members, h] at hc
    unfold finish
    split
    · step as ⟨a, ha⟩
      step as ⟨r, hr⟩
      rw [if_pos (by scalar_tac), hr, List.map_append, List.map_singleton, ha n hl, h]
      simp
    · rw [if_neg (by scalar_tac)]; simp

/-- r is the lowest party with the property p, or is past the end if there is none. -/
def Found (p : Fin n → Prop) (r : Usize) : Prop :=
  (∃ h : r.val < n, least p = some ⟨r.val, h⟩) ∨ (¬ r.val < n ∧ least p = none)

theorem find_loop (body : Usize → Result (ControlFlow Usize Usize)) (p : Fin n → Prop)
    (hs : ∀ u (h : u.val < n), body u ⦃ r => (p ⟨u.val, h⟩ ∧ r = done u) ∨
      (¬ p ⟨u.val, h⟩ ∧ ∃ u', u'.val = u.val + 1 ∧ r = cont u') ⦄)
    (hd : ∀ u, ¬ u.val < n → body u ⦃ r => r = done u ⦄) : loop body 0#usize ⦃ Found p ⦄ := by
  refine loop.spec_decr_nat (fun u => n - u.val) (fun u => ∀ v : Fin n, v.val < u.val → ¬ p v) _ _ _ ?_ (by simp)
  intro u hu
  by_cases h : u.val < n
  · refine spec_mono (hs u h) ?_
    rintro _ (⟨a, rfl⟩ | ⟨a, u', b, rfl⟩)
    · exact .inl ⟨h, least_some a hu⟩
    · refine ⟨fun v hv => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (b ▸ hv) with c | c
      · exact hu v c
      · exact (Fin.ext c : v = ⟨u.val, h⟩) ▸ a
  · refine spec_mono (hd u h) ?_
    rintro _ rfl
    exact .inr ⟨h, least_none.2 fun v => hu v (by omega)⟩

@[step] theorem next_removable_spec (G : Graph rej n R) (w : Flags) (t : Usize) (ht : t.val ≤ 200) :
    search.next_removable rej w t ⦃ Found fun u => t.val ≤ (members n w).card ∧ u ∈ members n w ∧
      (R u u ∨ (members n w).card < t.val + (conflicts R (members n w) u).card) ⦄ := by
  unfold search.next_removable search.next_removable_loop
  have := G.len; have := G.most
  have hl : rej.len.val = n := by simp [G.len]
  step as ⟨all, ha⟩
  rw [hl, ← card_members] at ha
  refine find_loop _ _ (fun u hu => ?_) fun u hu => ?_
  · simp only [search.next_removable_loop.body, search.removable]
    rw [if_pos (by scalar_tac), ← ha, mem_members, ← G.rel]
    split
    · simp only [bind_assoc_eq]
      step as ⟨b, hb⟩
      split
      · simp only [bind_assoc_eq]
        step as ⟨a, ha'⟩
        step as ⟨c, hc⟩
        split
        · simp_all
        · simp only [bind_assoc_eq]
          step as ⟨v, hv⟩
          step as ⟨k, hk⟩
          rw [hl, ← card_members, hv] at hk
          have := card_le (conflicts R (members n w) ⟨u.val, hu⟩)
          rw [← hk]
          step as ⟨s, hs⟩
          split <;> step* <;> simp_all
      · step* <;> simp_all
    · step* <;> simp_all
  · simp only [search.next_removable_loop.body]
    rw [if_neg (by scalar_tac)]; simp

@[step] theorem next_suspect_spec (G : Graph rej n R) (w : Flags) (t ρ : Usize) :
    search.next_suspect rej w t ρ ⦃ Found fun u => t.val ≤ (members n w).card ∧ u ∈ members n w ∧
      ρ.val ≤ (rejecters R (members n w) u).card ⦄ := by
  unfold search.next_suspect search.next_suspect_loop
  have := G.len; have := G.most
  have hl : rej.len.val = n := by simp [G.len]
  step as ⟨all, ha⟩
  rw [hl, ← card_members] at ha
  refine find_loop _ _ (fun u hu => ?_) fun u hu => ?_
  · simp only [search.next_suspect_loop.body, search.suspect]
    rw [if_pos (by scalar_tac), ← ha, mem_members]
    split
    · simp only [bind_assoc_eq]
      step as ⟨b, hb⟩
      split
      · simp only [bind_assoc_eq]
        step as ⟨v, hv⟩
        step as ⟨k, hk⟩
        rw [hl, ← card_members, hv] at hk
        rw [← hk]
        split <;> step* <;> simp_all
      · step* <;> simp_all
    · step* <;> simp_all
  · simp only [search.next_suspect_loop.body]
    rw [if_neg (by scalar_tac)]; simp

@[step] theorem trim_spec (G : Graph rej n R) (w : Flags) (t : Usize) (ht : t.val ≤ 200) :
    search.trim rej w t ⦃ r => members n r = trim R t.val n (members n w) ⦄ := by
  unfold search.trim search.trim_loop
  have := G.len; have := G.most
  step as ⟨u, hu⟩
  refine loop.spec_decr_nat (fun s => (members n s.1).card) (fun s => (∃ k, (members n s.1).card ≤ k ∧
    trim R t.val k (members n s.1) = trim R t.val n (members n w)) ∧
    Found (fun u => t.val ≤ (members n s.1).card ∧ u ∈ members n s.1 ∧
      (R u u ∨ (members n s.1).card < t.val + (conflicts R (members n s.1) u).card)) s.2) _ _ _ ?_ ⟨⟨n, card_le _, rfl⟩, hu⟩
  rintro ⟨v, u⟩ ⟨⟨k, h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> dsimp only at h1 h2 h3 h4 ⊢ <;> unfold search.trim_loop.body
  · have hm := (least_holds h4).2.1
    have hp := card_pos.2 ⟨_, hm⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [trim, h4] at h2
    simp only [if_pos (show u < rej.len by scalar_tac)]
    step as ⟨v', hv⟩
    step as ⟨u', hu'⟩
    rw [hv, members_clear G.most v u h3] at hu' ⊢
    rw [card_erase_of_mem hm] at ⊢
    exact ⟨⟨k, by omega, h2⟩, by rwa [card_erase_of_mem hm] at hu', by omega⟩
  · simp only [if_neg (show ¬ u < rej.len by scalar_tac), spec_ok]
    rw [← h2]
    cases k
    · rfl
    · rw [trim, h4]

@[step] theorem plan_spec (G : Graph rej n R) (w : Flags) (t ρ : Usize) (ht : t.val ≤ 200) :
    search.plan rej w t ρ ⦃ r => r.val.map (members n) = turns R t.val ρ.val n (trim R t.val n (members n w)) ∧
      r.val.length ≤ 201 ⦄ := by
  unfold search.plan search.plan_loop
  have := G.len; have := G.most
  step as ⟨w1, hw1⟩
  step as ⟨u, hu⟩
  rw [← hw1]
  refine spec_bind (loop.spec_decr_nat (fun s => (members n s.2.1).card)
    (fun s => s.1.val.length + (members n s.2.1).card ≤ 200 ∧ (∃ k, (members n s.2.1).card ≤ k ∧
      s.1.val.map (members n) ++ turns R t.val ρ.val k (members n s.2.1) = turns R t.val ρ.val n (members n w1)) ∧
      Found (fun u => t.val ≤ (members n s.2.1).card ∧ u ∈ members n s.2.1 ∧
        ρ.val ≤ (rejecters R (members n s.2.1) u).card) s.2.2)
    (fun s : alloc.vec.Vec Flags × Flags => s.1.val.length ≤ 200 ∧
      s.1.val.map (members n) ++ finish R t.val (members n s.2) = turns R t.val ρ.val n (members n w1)) _ _ ?_
    ⟨by have := card_le (members n w1); simp; omega, ⟨n, card_le _, by simp⟩, hu⟩) ?_
  · rintro ⟨s, v, u⟩ ⟨h0, ⟨k, h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> dsimp only at h0 h1 h2 h3 h4 ⊢ <;>
      unfold search.plan_loop.body
    · have hm := (least_holds h4).2.1
      have hp := card_pos.2 ⟨_, hm⟩
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [turns, h4] at h2
      simp only [if_pos (show u < rej.len by scalar_tac)]
      step as ⟨a, ha⟩
      step with without_spec (n := n) as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨s', hs, hs'⟩
      step as ⟨v1, hv1⟩
      step as ⟨v2, hv2⟩
      step as ⟨u', hu'⟩
      rw [hv1, members_clear G.most v u h3] at hv2
      have := card_le_card (trim_subset (R := R) (T := t.val) n ((members n v).erase ⟨u.val, h3⟩))
      rw [card_erase_of_mem hm, ← hv2] at this
      exact ⟨by omega, ⟨k, by omega, by rw [hs, hc, hb, ha, hv2, List.append_assoc, h2]⟩, hu', by omega⟩
    · simp only [if_neg (show ¬ u < rej.len by scalar_tac), spec_ok]
      refine ⟨by omega, ?_⟩
      rw [← h2]
      cases k
      · rfl
      · rw [turns, h4]
  · rintro ⟨s, v⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    step as ⟨r, hr, hr'⟩
    exact ⟨hr.trans h2, by omega⟩

end Refine.QuorumLock
