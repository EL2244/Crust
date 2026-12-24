import Refine.Yedoma.Proof.Deal.Lasts
import Refine.Yedoma.Proof.Sets
/-! # A new entry keeps the rules of a dealing -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma
open _root_.seed_engine.program (Wire)
variable {n n' : Net} {D : Dealing} {e : Entry}

theorem get_left {α : Type} [Inhabited α] {l m : List α} {i : ℕ} (h : i < l.length) : (l ++ m)[i]! = l[i]! := by
  simp [List.getElem?_append_left h]
theorem get_last {α : Type} [Inhabited α] (l : List α) (a : α) : (l ++ [a])[l.length]! = a := by simp
theorem get_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by simp [h]
theorem mem_get {α : Type} [Inhabited α] {l : List α} {a : α} (h : a ∈ l) : ∃ i < l.length, l[i]! = a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp [hi]⟩

/-- A sum over different places is at most the sum over all. -/
theorem sum_places {α : Type} [Inhabited α] (f : α → ℕ) (l : List α) {m : List ℕ} (nd : m.Nodup) (h : ∀ k ∈ m, k < l.length) :
    (m.map (f l[·]!)).sum ≤ (l.map f).sum := by
  have e : (l.map f).sum = ∑ i ∈ Finset.range l.length, f l[i]! := by
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    exact List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
  rw [e, ← List.sum_toFinset _ nd]
  exact Finset.sum_le_sum_of_subset fun k hk => Finset.mem_range.2 (h k (List.mem_toFinset.1 hk))
theorem length_places {m : List ℕ} {k : ℕ} (nd : m.Nodup) (h : ∀ i ∈ m, i < k) : m.length ≤ k := by
  rw [← List.toFinset_card_of_nodup nd, ← Finset.card_range k]
  exact Finset.card_le_card fun i hi => Finset.mem_range.2 (h i (List.mem_toFinset.1 hi))
theorem Dealt.before_le (h : Dealt D n) {i} (hi : i < D.bins.length) (k : ℕ) : D.before D.bins[i]! k ≤ D.load :=
  sum_places Entry.count D.entries ((h.bins i hi).2.2.2.1.sublist (List.take_sublist ..))
    fun a ha => ((h.bins i hi).2.2.2.2 a (List.mem_of_mem_take ha)).1
theorem Dealt.bin_le (h : Dealt D n) {i} (hi : i < D.bins.length) : D.bins[i]!.count ≤ D.load := (h.bins i hi).2.2.1 ▸ h.before_le hi _
theorem Dealt.entry_le (D : Dealing) {i} (hi : i < D.entries.length) : D.entries[i]!.count ≤ D.load := by
  simpa [Dealing.load] using sum_places (·.count) D.entries (m := [i]) (by simp) (by simpa using hi)
theorem Dealt.isSmall (h : Dealt D n) (hc : n.calls < lanes) : D.Small := by
  obtain ⟨h1, h2, h3, h4⟩ := h.small
  replace h4 (late) : D.bins.countP (·.late = late) ≤ D.entries.countP (·.late = late) :=
    (h4 late).trans (List.countP_mono_left fun e _ y => by unfold Entry.binned at y; split at y <;> simp_all)
  refine ⟨by omega, by omega, ?_, fun b hb => ?_⟩
  · have a := List.length_eq_countP_add_countP (l := D.bins) (·.late = true)
    have b := List.length_eq_countP_add_countP (l := D.entries) (·.late = true)
    have := h4 true
    have := h4 false
    simp only [Bool.decide_eq_true, Bool.not_eq_true, Bool.decide_eq_false] at *
    omega
  · obtain ⟨i, hi, rfl⟩ := mem_get hb
    have := h.bin_le hi
    have := length_places (h.bins i hi).2.2.2.1 fun a ha => ((h.bins i hi).2.2.2.2 a ha).1
    omega

/-- file takes an open bin that fits, or appends an empty one. -/
theorem filed_spec (D : Dealing) (j : ℕ) (e : Entry) : ∃ (l : List Bin) (i : ℕ),
    D.file j e = (.dealer j i l[i]!.count, l.set i { l[i]! with count := l[i]!.count + e.count, entries := l[i]!.entries ++ [D.entries.length] }) ∧
    i < l.length ∧ (l = D.bins ∨ l = D.bins ++ [⟨j, e.bitSlot, e.long, e.late, 0, [], []⟩]) ∧
    l[i]!.owner = j ∧ l[i]!.long = e.long ∧ l[i]!.late = e.late ∧ l[i]!.inputs = [] := by
  refine ⟨_, _, rfl, ?_⟩
  split
  · next h => rw [h]; simp
  · next h =>
    generalize hf : List.filter _ (List.range D.bins.length) = fits at h ⊢
    cases hl : fits.getLast? with
    | none => simp [hl] at h
    | some i =>
      have := List.mem_of_getLast? hl
      rw [← hf, List.mem_filter, List.mem_range] at this
      simp only [decide_eq_true_eq] at this
      simp only [Option.getD_some]
      exact ⟨this.1, .inl trivial, this.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩

theorem before_append (D : Dealing) (l : List Bin) (e : Entry) (t : ℕ) (b : Bin) (k : ℕ) (h : ∀ a ∈ b.entries.take k, a < D.entries.length) :
    Dealing.before ⟨D.code, D.preparers, t, D.entries ++ [e], l⟩ b k = D.before b k :=
  congrArg List.sum (List.map_congr_left fun a ha => by rw [get_left (h a ha)])

/-- The rules hold after a new entry, whose turn may have been taken just before. -/
theorem Dealt.add (h : Dealt { D with turn := 0 } n) (ht : D.turn ≤ D.entries.length + 1) (hn : n.Within n') (hc : n.calls < n'.calls)
    (dealer : Option ℕ) (source : Option Wire) (hl : D.load + e.count < lanes)
    (hs : e.bitSlot < n.terms.slots.val ∧ e.slot < n.terms.slots.val) (h0 : source = none → e.late)
    (hd : match dealer with | some j => j < 32 | none => (∃ U, e.owner = .outside U) ∧ D.code.leadersOf ≠ 0) :
    let a := dealer.elim (e.owner, D.bins) (D.file · e)
    (∀ w ∈ source, Entry.Holds { e with owner := a.1, source } n' w (ringOf e.long) 0 .drawn) →
    Dealt { D with entries := D.entries ++ [{ e with owner := a.1, source }], bins := a.2 } n' := by
  intro a hw
  have h2 := h.small.2.1.trans_lt hc
  have h := h.within hn hc.le
  rw [← hn.1] at hs
  obtain ⟨-, -, -, h4⟩ := h.small
  have hE := h.entries
  have hB := h.bins
  simp only at h2 h4 hE hB
  have old : ∀ (x : Entry) i, i < (D.entries ++ [x]).length → i < D.entries.length ∨ i = D.entries.length := fun x i hi => by
    simp at hi; omega
  cases dealer with
  | none =>
    obtain ⟨⟨U, hU⟩, hd⟩ := hd
    refine ⟨h.sets, ⟨by simpa using ht, by simp; omega, by simpa [Dealing.load] using hl, fun late => (h4 late).trans (by simp)⟩,
      fun i hi => ?_, fun i hi => ?_⟩
    · rcases old _ i hi with hi | rfl
      · simp only [get_left hi]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hE i hi
        refine ⟨a1, a2, a3, a4, a5, fun j b c e => ?_⟩
        obtain ⟨b1, k, b2, b3⟩ := a6 j b c e
        exact ⟨b1, k, b2, b3.trans (before_append _ _ _ _ _ _ fun x hx => ((hB b b1).2.2.2.2 x (List.mem_of_mem_take hx)).1).symm⟩
      · simp only [get_last]
        exact ⟨hs.1, hs.2, h0, hw, fun _ _ => hd, fun j b c e => by simp [a, hU] at e⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hB i hi
      refine ⟨a1, a2, a3.trans (before_append _ _ _ _ _ _ fun x hx => (a5 x (List.mem_of_mem_take hx)).1).symm, a4, fun k hk => ?_⟩
      obtain ⟨b1, b2⟩ := a5 k hk
      exact ⟨by simp; omega, by rw [get_left b1]; exact b2⟩
  | some j =>
    obtain ⟨l, i, e1, hi, hl', o1, o2, o3, -⟩ := filed_spec D j e
    simp only [a, Option.elim_some, e1] at hw ⊢
    have grow : D.bins.length ≤ l.length ∧ (∀ b < D.bins.length, l[b]! = D.bins[b]!) ∧
        ∀ late, l.countP (·.late = late) ≤ D.entries.countP (·.binned late) + if e.late = late then 1 else 0 := by
      rcases hl' with rfl | rfl
      · exact ⟨le_rfl, fun _ _ => rfl, fun late => (h4 late).trans (by simp)⟩
      · exact ⟨by simp, fun b hb => get_left hb, fun late => by have := h4 late; simp [List.countP_cons] at this ⊢; omega⟩
    have hB' : ∀ b < l.length, l[b]!.owner < 32 ∧ l[b]!.slot < n'.terms.slots.val ∧ l[b]!.count = D.before l[b]! l[b]!.entries.length ∧
        l[b]!.entries.Nodup ∧ ∀ k ∈ l[b]!.entries, k < D.entries.length ∧ D.entries[k]!.long = l[b]!.long ∧
          D.entries[k]!.late = l[b]!.late ∧ ∃ a, D.entries[k]!.owner = .dealer l[b]!.owner b a := by
      intro b hb
      by_cases c : b < D.bins.length
      · rw [grow.2.1 b c]; exact hB b c
      · rcases hl' with rfl | rfl
        · omega
        · obtain rfl : b = D.bins.length := by simp at hb; omega
          rw [get_last]; exact ⟨hd, hs.1, rfl, List.nodup_nil, nofun⟩
    have same : ∀ x : Bin, (l.set i x)[i]! = x := fun x => by simp [hi]
    have other : ∀ (x : Bin) b, b ≠ i → (l.set i x)[b]! = l[b]! := fun x b hb => by simp [List.getElem?_set_ne hb.symm]
    refine ⟨h.sets, ⟨by simpa using ht, by simp; omega, by simpa [Dealing.load] using hl, fun late => ?_⟩, fun k hk => ?_, fun b hb => ?_⟩
    · have := grow.2.2 late
      rw [List.countP_set hi, List.countP_append]
      have pos : l[i].late = late → 0 < l.countP (·.late = late) := fun c => List.countP_pos_iff.2 ⟨l[i], by simp, by simpa using c⟩
      have : l[i]!.late = l[i].late := by simp [hi]
      by_cases c : l[i].late = late <;> simp_all [Entry.binned]
    · rcases old _ k hk with hk | rfl
      · simp only [get_left hk]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hE k hk
        refine ⟨a1, a2, a3, a4, a5, fun j b c e => ?_⟩
        obtain ⟨b1, m, b2, b3⟩ := a6 j b c e
        rw [← grow.2.1 b b1] at b2 b3
        have hm : m < l[b]!.entries.length := (List.getElem?_eq_some_iff.1 b2).1
        have hb := b1.trans_le grow.1
        refine ⟨by simpa using hb, m, ?_⟩
        by_cases c : b = i
        · subst c
          rw [same]
          refine ⟨by simp only; rw [List.getElem?_append_left hm, b2], b3.trans ?_⟩
          simp only [Dealing.before, List.take_append_of_le_length hm.le]
          exact congrArg List.sum (List.map_congr_left fun x hx => by rw [get_left ((hB' b hb).2.2.2.2 x (List.mem_of_mem_take hx)).1])
        · rw [other _ b c]
          exact ⟨b2, b3.trans (before_append _ _ _ _ _ _ fun x hx => ((hB' b hb).2.2.2.2 x (List.mem_of_mem_take hx)).1).symm⟩
      · simp only [get_last]
        refine ⟨hs.1, hs.2, h0, hw, nofun, fun j b c e => ?_⟩
        cases e
        rw [same]
        refine ⟨by simpa using hi, l[i]!.entries.length, by simp, (hB' i hi).2.2.1.trans ?_⟩
        simp only [Dealing.before, List.take_left', List.take_length]
        exact congrArg List.sum (List.map_congr_left fun x hx => by rw [get_left ((hB' i hi).2.2.2.2 x hx).1])
    · have hb : b < l.length := by simpa using hb
      obtain ⟨a1, a2, a3, a4, a5⟩ := hB' b hb
      by_cases c : b = i
      · subst c
        simp only [same]
        refine ⟨a1, a2, ?_, List.nodup_append.2 ⟨a4, by simp, fun x hx y hy => by have := (a5 x hx).1; simp at hy; omega⟩, fun k hk => ?_⟩
        · simp only [Dealing.before, List.take_length, List.map_append, List.sum_append, List.map_cons, get_last] at a3 ⊢
          rw [a3]
          simp only [List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_right_cancel_iff]
          exact congrArg List.sum (List.map_congr_left fun x hx => by rw [get_left (a5 x hx).1])
        · rcases List.mem_append.1 hk with hk | hk
          · exact ⟨by have := (a5 k hk).1; simp; omega, by simpa only [get_left (a5 k hk).1] using (a5 k hk).2⟩
          · obtain rfl := List.mem_singleton.1 hk
            simp only [get_last]
            exact ⟨by simp, o2.symm, o3.symm, _, by rw [o1]⟩
      · simp only [other _ b c]
        refine ⟨a1, a2, a3.trans (before_append _ _ _ _ _ _ fun x hx => (a5 x (List.mem_of_mem_take hx)).1).symm, a4, fun k hk => ?_⟩
        exact ⟨by have := (a5 k hk).1; simp; omega, by simpa only [get_left (a5 k hk).1] using (a5 k hk).2⟩

/-- All entries and bins stay shut. -/
theorem Shut.add (h : ∀ late, Shut D late) (dealer : Option ℕ) (source : Option Wire) (he : e.side = none ∧ e.bits = []) (late : Bool) :
    let a := dealer.elim (e.owner, D.bins) (D.file · e)
    Shut { D with entries := D.entries ++ [{ e with owner := a.1, source }], bins := a.2 } late := by
  refine ⟨fun x hx c => ?_, fun b hb c => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact (h late).1 x hx c
    · rw [List.mem_singleton.1 hx]; exact he
  · cases dealer with
    | none => exact (h late).2 b hb c
    | some j =>
      obtain ⟨l, i, e1, hi, hl', -, -, -, o⟩ := filed_spec D j e
      simp only [Option.elim_some, e1] at hb
      rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      · rcases hl' with rfl | rfl
        · exact (h late).2 b hb c
        · rcases List.mem_append.1 hb with hb | hb
          · exact (h late).2 b hb c
          · rw [List.mem_singleton.1 hb]
      · exact o
end Refine.Yedoma.Deal
