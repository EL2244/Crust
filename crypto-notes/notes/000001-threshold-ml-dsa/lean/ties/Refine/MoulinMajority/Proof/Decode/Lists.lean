import Refine.MoulinMajority.Proof.Decode.Arith
/-! # Lists of parties and places -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset

theorem any_loop {T : Type} (l : List T) (P : T → Prop) (c d : Bool) (body : Span → Result (ControlFlow Span Bool)) (b : Usize)
    (hb : b.val = l.length)
    (hs : ∀ (i : Usize) it it' (h : i.val < l.length), nextOf it = ok (some i, it') →
      body it ⦃ r => r = if P l[i.val] then done c else cont it' ⦄)
    (hd : ∀ it, nextOf it = ok (none, it) → body it = ok (done d)) :
    loop body ⟨0#usize, b⟩ ⦃ r => r = if ∃ x ∈ l, P x then c else d ⦄ := by
  refine scan_loop body (fun i => ∀ j (h : j < l.length), j < i → ¬ P l[j]) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi n hI
    refine spec_mono (hs i it it' (hb ▸ hi) n) ?_
    rintro r rfl
    by_cases hp : P (l[i.val]'(hb ▸ hi))
    · simp only [if_pos hp]; rw [if_pos ⟨_, List.getElem_mem _, hp⟩]
    · simp only [if_neg hp, true_and]
      intro j h hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hI j h hj
      · exact hp
  · intro it n hI
    rw [hd it n, spec_ok]
    refine (if_neg ?_).symm
    rintro ⟨x, hx, hp⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact hI j hj (hb ▸ hj) hp
theorem keep_loop {T : Type} (l : List T) (P : T → Bool)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) (b : Usize)
    (hb : b.val = l.length)
    (hs : ∀ (i : Usize) it it' (kept : alloc.vec.Vec T) (h : i.val < l.length), nextOf it = ok (some i, it') →
      kept.val.length < Usize.max → body (it, kept) ⦃ r => ∃ k, r = cont (it', k) ∧
        k.val = if P l[i.val] = true then kept.val ++ [l[i.val]] else kept.val ⦄)
    (hd : ∀ it kept, nextOf it = ok (none, it) → body (it, kept) = ok (done kept)) :
    loop body (⟨0#usize, b⟩, alloc.vec.Vec.new T) ⦃ r => r.val = l.filter P ⦄ := by
  refine span_loop body (fun i k => k.val = (l.take i).filter P) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' k _ hi n hI
    have h1 : k.val.length ≤ i.val := by rw [hI]; exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
    refine spec_mono (hs i it it' k (hb ▸ hi) n (by scalar_tac)) ?_
    rintro r ⟨k', rfl, hk⟩
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [hk, hI, List.take_add_one, List.getElem?_eq_getElem (hb ▸ hi), Option.toList_some, List.filter_append]
    split_ifs with h <;> simp [h]
  · intro it k n hI
    rw [hd it k n, spec_ok]
    simpa [hb] using hI

@[step] theorem lists_spec (l : Slice U8) (s : U8) : decode.lists l s ⦃ r => r = decide (s ∈ l.val) ⦄ := by
  unfold decode.lists decode.lists_loop
  refine spec_mono (any_loop l.val (· = s) true false _ _ (by simp) ?_ ?_) ?_
  · intro i it it' h n
    simp only [decode.lists_loop.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [← hx]; split_ifs <;> simp
  · intro it n; simp only [decode.lists_loop.body, n, bind_tc_ok]; rfl
  · rintro r rfl; by_cases h : s ∈ l.val <;> simp [h]
@[step] theorem unlisted_spec (listed list : Slice U8) :
    decode.unlisted listed list ⦃ r => r.val = listed.val.filter (· ∉ list.val) ⦄ := by
  unfold decode.unlisted decode.unlisted_loop
  refine keep_loop listed.val _ _ _ (by simp) ?_ ?_
  · intro i it it' kept h n hk
    simp only [decode.unlisted_loop.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨b, hb⟩
    rw [← hx]
    by_cases hm : x ∈ list.val
    · simp [hb, hm]
    · simp only [hb, hm, decide_false, Bool.false_eq_true, if_false]
      step as ⟨y, hy⟩
      step as ⟨k, hk'⟩
      simp [hk', hy, hx]
  · intro it kept n; simp only [decode.unlisted_loop.body, n, bind_tc_ok]; rfl
@[step] theorem paired_spec (l : Slice (U8 × U8)) (s : U8) :
    decode.paired l s ⦃ r => r = decide (∃ e ∈ l.val, e.1 = s ∨ e.2 = s) ⦄ := by
  unfold decode.paired decode.paired_loop
  refine spec_mono (any_loop l.val (fun e => e.1 = s ∨ e.2 = s) true false _ _ (by simp) ?_ ?_) ?_
  · intro i it it' h n
    simp only [decode.paired_loop.body, n, bind_tc_ok]
    step as ⟨u, w, hx⟩
    rw [← hx]
    by_cases hu : u = s
    · simp [hu]
    · simp only [hu, if_false, false_or]
      step as ⟨u', w', hy⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (hy.trans hx.symm)
      split_ifs <;> simp
  · intro it n; simp only [decode.paired_loop.body, n, bind_tc_ok]; rfl
  · rintro r rfl; split_ifs with h
    · exact (decide_eq_true h).symm
    · exact (decide_eq_false h).symm
@[step] theorem live_spec (l : Slice (U8 × U8)) (names : Slice U8) :
    decode.live l names ⦃ r => r.val = l.val.filter fun e => e.1 ∉ names.val ∧ e.2 ∉ names.val ⦄ := by
  unfold decode.live decode.live_loop
  refine keep_loop l.val _ _ _ (by simp) ?_ ?_
  · intro i it it' kept h n hk
    simp only [decode.live_loop.body, n, bind_tc_ok]
    step as ⟨u, w, hx⟩
    step as ⟨b, hb⟩
    rw [← hx]
    by_cases hm : u ∈ names.val
    · simp [hb, hm]
    · simp only [hb, hm, decide_false, Bool.false_eq_true, if_false]
      step as ⟨u', w', hy⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (hy.trans hx.symm)
      step as ⟨b', hb'⟩
      by_cases hw : w' ∈ names.val
      · simp [hb', hw]
      · simp only [hb', hw, decide_false, Bool.false_eq_true, if_false]
        step as ⟨y, hz⟩
        step as ⟨k, hk'⟩
        simp [hk', hz, hx]
  · intro it kept n; simp only [decode.live_loop.body, n, bind_tc_ok]; rfl
@[step] theorem unpaired_spec (listed : Slice U8) (places : Slice Usize) (l : Slice (U8 × U8))
    (hp : ∀ p ∈ places.val, p.val < listed.val.length) : decode.unpaired listed places l ⦃ r =>
      r.val = places.val.filter fun p => ¬ ∃ e ∈ l.val, e.1 = listed.val[p.val]! ∨ e.2 = listed.val[p.val]! ⦄ := by
  unfold decode.unpaired decode.unpaired_loop
  refine keep_loop places.val _ _ _ (by simp) ?_ ?_
  · intro i it it' kept h n hk
    simp only [decode.unpaired_loop.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    have hlt : x.val < listed.val.length := hp x (hx ▸ List.getElem_mem _)
    step as ⟨s, hs⟩
    step as ⟨b, hb⟩
    rw [← hx, getElem!_pos listed.val x.val hlt, ← hs]
    by_cases hm : ∃ e ∈ l.val, e.1 = s ∨ e.2 = s
    · simp only [hb, hm, decide_true, if_true, not_true, decide_false, Bool.false_eq_true, if_false]; simp
    · simp only [hb, hm, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, decide_true, if_true]
      step as ⟨y, hy⟩
      step as ⟨k, hk'⟩
      simp [hk', hy, hx]
  · intro it kept n; simp only [decode.unpaired_loop.body, n, bind_tc_ok]; rfl
@[step] theorem unnamed_spec (listed names : Slice U8) : decode.unnamed listed names ⦃ r => Within listed.val.length r.val ∧
    r.val.map (fun p => listed.val[p.val]!) = listed.val.filter (· ∉ names.val) ⦄ := by
  unfold decode.unnamed decode.unnamed_loop
  refine span_loop _ (fun i k => k.val.Nodup ∧ (∀ p ∈ k.val, p.val < i) ∧
    k.val.map (fun p => listed.val[p.val]!) = (listed.val.take i).filter (· ∉ names.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' k _ hi n ⟨h1, h2, h3⟩
    have hi' : i.val < listed.val.length := by simpa using hi
    have hl : k.val.length ≤ i.val := by
      have := congrArg List.length h3
      rw [List.length_map] at this
      rw [this]; exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
    simp only [decode.unnamed_loop.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨b, hb⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.filter_append, ← h3, ← hx]
    by_cases hm : x ∈ names.val
    · simp only [hb, hm, decide_true, if_true, spec_ok]
      exact ⟨trivial, h1, fun p hp => (h2 p hp).trans (Nat.lt_succ_self _), by simp [hm]⟩
    · simp only [hb, hm, decide_false, Bool.false_eq_true, if_false]
      step as ⟨k', hk'⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hk']; exact List.nodup_append.2 ⟨h1, by simp, fun a ha b hb e => by
          have := h2 a ha; rw [List.mem_singleton.1 hb] at e; subst e; omega⟩
      · intro p hp; rw [hk'] at hp
        rcases List.mem_append.1 hp with hp | hp
        · exact (h2 p hp).trans (Nat.lt_succ_self _)
        · rw [List.mem_singleton.1 hp]; exact Nat.lt_succ_self _
      · rw [hx] at hm; simp [hk', hm, hx, hi']
  · intro it k n ⟨h1, h2, h3⟩
    simp only [decode.unnamed_loop.body, n, bind_tc_ok]
    exact ⟨⟨h1, by simpa using h2⟩, by simpa using h3⟩
def width : decode.Column → ℕ | .P v => v.val.length | .Q v => v.val.length
@[step] theorem len_spec (c : decode.Column) : decode.Column.len c ⦃ r => r.val = width c ⦄ := by
  cases c <;> simp [decode.Column.len, width]
@[step] theorem whole_spec (l : Slice decode.Column) (count : Usize) :
    decode.whole l count ⦃ r => r = decide (∀ c ∈ l.val, width c = count.val) ⦄ := by
  unfold decode.whole decode.whole_loop
  refine spec_mono (any_loop l.val (fun c => width c ≠ count.val) false true _ _ (by simp) ?_ ?_) ?_
  · intro i it it' h n
    simp only [decode.whole_loop.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨w, hw⟩
    rw [← hx, ← hw]
    by_cases e : w = count
    · simp [e]
    · have : w.val ≠ count.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [e, this]
  · intro it n; simp only [decode.whole_loop.body, n, bind_tc_ok]; rfl
  · rintro r rfl; split_ifs with h
    · exact (decide_eq_false (by simpa using h)).symm
    · exact (decide_eq_true (by simpa using h)).symm
@[step] theorem formed_spec (m : decode.Misfit) :
    decode.formed m ⦃ r => r = decide (Rising m.parties.val ∧ ∀ c ∈ m.values.val, width c = m.parties.val.length) ⦄ := by
  unfold decode.formed decode.formed_loop
  refine span_loop _ (fun i (last : U8) => Rising (m.parties.val.take i) ∧ ∀ s ∈ 0 :: nums (m.parties.val.take i), s ≤ last.val ∧
    last.val ∈ 0 :: nums (m.parties.val.take i)) _ _ _ _ (by simp) (by simp [Rising]) ?_ ?_
  · intro i it it' last _ hi n ⟨h1, h2⟩
    have hi' : i.val < m.parties.val.length := by simpa using hi
    have ht : m.parties.val.take (i.val + 1) = m.parties.val.take i.val ++ [m.parties.val[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some]
    simp only [decode.formed_loop.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    split_ifs with hle
    · simp only [spec_ok]
      refine (decide_eq_false fun h => ?_).symm
      have hs : Rising (m.parties.val.take (i.val + 1)) :=
        h.1.sublist (((List.take_sublist _ _).map _).cons_cons _)
      rw [ht, Rising, nums, List.map_append, ← List.cons_append, List.pairwise_append] at hs
      have := hs.2.2 _ (h2 0 (by simp)).2 x.val (by simp [hx])
      scalar_tac
    · step as ⟨y, hy⟩
      have hlt : last.val < y.val := by rw [hy, ← hx]; scalar_tac
      refine ⟨?_, ?_⟩
      · rw [ht, Rising, nums, List.map_append, ← List.cons_append, List.pairwise_append]
        refine ⟨h1, by simp, fun a ha b hb => ?_⟩
        have := (h2 a ha).1
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        rw [hb, ← hy]; omega
      · rw [ht, nums, List.map_append, ← List.cons_append, ← hy]
        intro s hs
        refine ⟨?_, by simp⟩
        rcases List.mem_append.1 hs with hs | hs
        · have := (h2 s hs).1; omega
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs; omega
  · intro it last n ⟨h1, _⟩
    simp only [decode.formed_loop.body, n, bind_tc_ok]
    step as ⟨b, hb⟩
    have : Rising m.parties.val := by simpa using h1
    simp [hb, this]
end Refine.Moulin.Plan
