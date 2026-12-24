import Refine.Nunatak.Proof.Party.Marks
/-! # The lists that the party keeps when it forgets -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

section Sieve
variable {α β : Type}
/-- The entries at the places that P marks. -/
def sieve (l : List α) (P : ℕ → Bool) : List α := (l.zipIdx.filter (P ·.2)).map (·.1)
theorem sieve_snoc (l : List α) (a : α) (P : ℕ → Bool) : sieve (l ++ [a]) P = sieve l P ++ if P l.length then [a] else [] := by
  simp only [sieve, List.zipIdx_append, List.filter_append, List.map_append, List.zipIdx_singleton, zero_add, List.filter_cons,
    List.filter_nil]
  split <;> rfl
theorem sieve_take {l : List α} {i : ℕ} (h : i < l.length) (P : ℕ → Bool) :
    sieve (l.take (i + 1)) P = sieve (l.take i) P ++ if P i then [l[i]] else [] := by
  rw [List.take_succ_eq_append_getElem h, sieve_snoc, List.length_take, min_eq_left h.le]
theorem sieve_length (l : List α) (P : ℕ → Bool) : (sieve l P).length = (List.range l.length).countP P := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [sieve_snoc, List.length_append, ih, List.length_append, List.length_singleton, List.range_succ, List.countP_append]
    cases h : P l.length <;> simp [h]
theorem sieve_congr {l : List α} {P Q : ℕ → Bool} (h : ∀ i < l.length, P i = Q i) : sieve l P = sieve l Q := by
  unfold sieve
  rw [List.filter_congr fun y hy => h _ (by simpa using (List.mem_zipIdx hy).2.1)]
theorem sieve_filter (l : List α) (f : α → Bool) : sieve l (fun i => (l[i]?).any f) = l.filter f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [sieve_snoc, sieve_congr (Q := fun i => (l[i]?).any f) fun i hi => by rw [List.getElem?_append_left hi], ih,
      List.filter_append]
    cases h : f a <;> simp [h]
theorem sieve_rel {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (P : ℕ → Bool) :
    List.Forall₂ R (sieve l P) (sieve l' P) := by
  suffices ∀ k, List.Forall₂ R (((l.zipIdx k).filter (P ·.2)).map (·.1)) (((l'.zipIdx k).filter (P ·.2)).map (·.1)) from this 0
  induction h with
  | nil => exact fun _ => .nil
  | cons a _ ih =>
    intro k
    simp only [List.zipIdx_cons, List.filter_cons]
    split
    exacts [.cons a (ih _), ih _]
/-- A kept entry stands after the kept entries before it. -/
theorem sieve_place {l : List α} {P : ℕ → Bool} {b : ℕ} (hb : b < l.length) (h : P b = true) :
    (sieve l P)[(List.range b).countP P]? = some l[b] := by
  have pre : ∀ k, sieve (l.take (b + 1)) P <+: sieve (l.take (b + 1 + k)) P := fun k => by
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih =>
      by_cases c : b + 1 + k < l.length
      · rw [← add_assoc, sieve_take c]; exact ih.trans (List.prefix_append _ _)
      · rw [List.take_of_length_le (l := l) (i := b + 1 + k) (by omega)] at ih
        rwa [List.take_of_length_le (l := l) (i := b + 1 + (k + 1)) (by omega)]
  obtain ⟨r, e⟩ := pre l.length
  have len := sieve_length (l.take b) P
  rw [List.length_take, min_eq_left hb.le] at len
  rw [List.take_of_length_le (l := l) (i := b + 1 + l.length) (by omega), sieve_take hb, if_pos h] at e
  rw [← e, ← len]; simp
theorem countP_take (l : List α) (f : α → Bool) {k : ℕ} (h : k ≤ l.length) :
    (l.take k).countP f = (List.range k).countP fun i => (l[i]?).any f := by
  rw [List.countP_eq_length_filter, ← sieve_filter, sieve_length, List.length_take, min_eq_left h]
  exact List.countP_congr fun i hi => by rw [List.getElem?_take_of_lt (List.mem_range.1 hi)]
end Sieve

theorem places_of_spec (live : Slice Bool) : nunatak.party.places_of live ⦃ r => r.val.length = live.val.length ∧
    ∀ i < live.val.length, (r.val[i]!).val = (List.range i).countP (live.val[·]!) ⦄ := by
  have := live.property
  unfold nunatak.party.places_of nunatak.party.places_of_loop
  step as ⟨v₀, h₀⟩
  refine index_loop (fun y : Span × alloc.vec.Vec Usize × Usize => nunatak.party.places_of_loop.body live y.1 y.2.1 y.2.2)
    (fun i y => y.1.val.length = live.val.length ∧ y.2.val = (List.range i).countP (live.val[·]!) ∧
      ∀ j < i, (y.1.val[j]!).val = (List.range j).countP (live.val[·]!)) _ _ _ _ (by simp) (by simp [h₀]) ?_ ?_
  · rintro i it it' ⟨v, c⟩ hi en ⟨p1, p2, p3⟩
    have hi : i.val < live.val.length := by simpa using hi
    have hc : c.val ≤ i.val := by rw [show c.val = _ from p2]; exact List.countP_le_length.trans (by simp)
    simp only [nunatak.party.places_of_loop.body, en, bind_tc_ok, Std.lift] at p1 p2 p3 ⊢
    step as ⟨_, back, _, hb⟩
    step with slice_read live i hi as ⟨b, eb⟩
    have eb' : (UScalar.cast_fromBool .Usize b).val = b.toNat := UScalar.cast_fromBool_val_eq ..
    have := Bool.toNat_le b
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, by simp [hb, p1], ?_, fun j hj => ?_⟩
    · rw [hc', eb', p2, List.range_succ, List.countP_append, List.countP_singleton, ← eb]; cases b <;> rfl
    · simp only [hb, alloc.vec.Vec.set_val_eq]
      rw [set_at _ _ _ _ (by omega)]
      split_ifs with q
      · rw [q, p2]
      · exact p3 j (by omega)
  · rintro it it' ⟨v, c⟩ en ⟨p1, -, p3⟩
    simp only [nunatak.party.places_of_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, p1, by simpa using p3⟩
theorem compact_spec {T : Type} (list : alloc.vec.Vec T) (live : Slice Bool) (h : live.val.length = list.val.length) :
    nunatak.party.compact list live ⦃ r => r.val = sieve list.val (live.val[·]!) ⦄ := by
  have := live.property
  unfold nunatak.party.compact nunatak.party.compact_loop
  have key := index_loop (fun y : Span × alloc.vec.Vec T × Usize => nunatak.party.compact_loop.body live y.1 y.2.1 y.2.2)
    (fun i y => y.1.val.length = list.val.length ∧ y.2.val ≤ i ∧ y.1.val.take y.2.val = sieve (list.val.take i) (live.val[·]!) ∧
      y.1.val.drop i = list.val.drop i)
    (fun y => y.1.val.take y.2.val = sieve list.val (live.val[·]!)) 0#usize live.len (list, 0#usize) (by simp)
    (by simp [sieve]) ?_ ?_
  · step with key as ⟨v, c, hv⟩
    simpa [alloc.vec.Vec.truncate] using hv
  · rintro i it it' ⟨v, c⟩ hi en ⟨p1, p2, p3, p4⟩
    have hi : i.val < list.val.length := by simpa [h] using hi
    simp only [nunatak.party.compact_loop.body, en, bind_tc_ok] at p1 p2 p3 p4 ⊢
    step with slice_read live i (h ▸ hi) as ⟨b, eb⟩
    have e : v.val[i.val]'(p1 ▸ hi) = list.val[i.val] := by
      have := congrArg (·[0]?) p4
      simpa [hi, p1] using this
    rw [sieve_take hi, ← eb, ← p3]
    cases b
    · refine (WP.spec_ok _).2 ⟨_, rfl, p1, p2.trans (Nat.le_succ _), by simp, ?_⟩
      rw [← List.drop_drop, p4, List.drop_drop]
    simp only [if_true, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, core.slice.Slice.swap]
    have l : v.slice.val = v.val := rfl
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨s, hs⟩
    step as ⟨s', hs'⟩
    step as ⟨c', hc'⟩
    have es : s'.val = (v.val.set c.val list.val[i.val]).set i.val a := by rw [hs', hs, ha', ← e]; simp [l]
    refine ⟨_, rfl, ?_, show c'.val ≤ _ by omega, ?_, ?_⟩
    · show s'.val.length = _
      simp [es, p1]
    · show s'.val.take c'.val = _
      rw [es, hc']
      refine List.ext_getElem? fun j => ?_
      by_cases q : j < c.val
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt q]
      by_cases q' : j = c.val
      · subst q'
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_right (by simp)]
        by_cases w : i.val = c.val
        · simp only [w, List.set_set] at ha e ⊢
          rw [List.getElem?_set_self (by omega), ha, ← e]; simp [l, show c.val ≤ v.val.length by omega]
        · rw [List.getElem?_set_ne w, List.getElem?_set_self (by omega)]; simp [show c.val ≤ v.val.length by omega]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · show s'.val.drop (i.val + 1) = _
      rw [es, List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega), ← List.drop_drop, p4, List.drop_drop]
  · rintro it it' ⟨v, c⟩ en ⟨-, -, p3, -⟩
    simp only [nunatak.party.compact_loop.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (l := list.val) (by simp [h])] at p3

variable (x : nunatak.party.Party)
/-- An attempt that a start can still use. -/
def liveAttempt (m : nunatak.party.AttemptMark) : Bool := !m.used && (x.nonces.val[m.nonce.val]?).elim false (!·.spent)
/-- A batch with such an attempt. -/
def liveBatch (b : ℕ) : Bool := (x.attempts.val.filter (liveAttempt x)).any (·.batch.val = b)
theorem live_nonces_spec : nunatak.party.Party.live_nonces x ⦃ r => r.val = x.nonces.val.map (!·.spent) ⦄ := by
  unfold nunatak.party.Party.live_nonces nunatak.party.Party.live_nonces_loop
  step as ⟨v₀, h₀⟩
  refine index_loop (fun y : Span × alloc.vec.Vec Bool => nunatak.party.Party.live_nonces_loop.body x.nonces y.1 y.2)
    (fun i v => v.val.length = x.nonces.val.length ∧ v.val.take i = (x.nonces.val.take i).map (!·.spent))
    _ _ _ _ (by simp) (by simp [h₀]) ?_ ?_
  · rintro i it it' v hi en ⟨p1, p2⟩
    have hi : i.val < x.nonces.val.length := by simpa using hi
    simp only [nunatak.party.Party.live_nonces_loop.body, en, bind_tc_ok]
    step as ⟨m, hm⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, p1], ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, p2,
      List.take_succ_eq_append_getElem hi, ← hm]
    simp
  · rintro it it' v en ⟨p1, p2⟩
    simp only [nunatak.party.Party.live_nonces_loop.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [p1]), List.take_of_length_le (by simp)] at p2
theorem live_attempts_spec (h : Ranges x) :
    nunatak.party.Party.live_attempts x ⦃ r => r.val = x.attempts.val.map (liveAttempt x) ⦄ := by
  unfold nunatak.party.Party.live_attempts nunatak.party.Party.live_attempts_loop
  step as ⟨v₀, h₀⟩
  refine index_loop (fun y : Span × alloc.vec.Vec Bool =>
      nunatak.party.Party.live_attempts_loop.body x.nonces x.attempts y.1 y.2)
    (fun i v => v.val.length = x.attempts.val.length ∧ v.val.take i = (x.attempts.val.take i).map (liveAttempt x))
    _ _ _ _ (by simp) (by simp [h₀]) ?_ ?_
  · rintro i it it' v hi en ⟨p1, p2⟩
    have hi : i.val < x.attempts.val.length := by simpa using hi
    have hn := (h _ (List.getElem_mem hi)).2
    simp only [nunatak.party.Party.live_attempts_loop.body, en, bind_tc_ok]
    step as ⟨m, hm⟩
    step as ⟨m', hm'⟩
    subst hm hm'
    step as ⟨k, hk⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, p1], ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, p2,
      List.take_succ_eq_append_getElem hi, List.map_append, List.getElem_set_self]
    simp only [List.map_singleton, liveAttempt, List.getElem?_eq_getElem hn, hk, Option.elim, decide_not, Bool.decide_eq_true]
  · rintro it it' v en ⟨p1, p2⟩
    simp only [nunatak.party.Party.live_attempts_loop.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [p1]), List.take_of_length_le (by simp)] at p2
theorem live_batches_spec (h : Ranges x) (live : Slice Bool) (e : live.val = x.attempts.val.map (liveAttempt x)) :
    nunatak.party.Party.live_batches x live ⦃ r => r.val.length = x.batches.val.length ∧
      ∀ b < x.batches.val.length, r.val[b]! = liveBatch x b ⦄ := by
  unfold nunatak.party.Party.live_batches nunatak.party.Party.live_batches_loop
  step as ⟨v₀, h₀⟩
  refine index_loop (fun y : Span × alloc.vec.Vec Bool => nunatak.party.Party.live_batches_loop.body x.attempts live y.1 y.2)
    (fun i v => v.val.length = x.batches.val.length ∧ ∀ b < x.batches.val.length,
      v.val[b]! = ((x.attempts.val.take i).filter (liveAttempt x)).any (·.batch.val = b))
    _ _ _ _ (by simp) ⟨by simp [h₀], fun b hb => by simp [h₀, hb]⟩ ?_ ?_
  · rintro i it it' v hi en ⟨p1, p2⟩
    have hi : i.val < x.attempts.val.length := by simpa [e] using hi
    have hb := (h _ (List.getElem_mem hi)).1
    simp only [nunatak.party.Party.live_batches_loop.body, en, bind_tc_ok]
    step as ⟨m, hm⟩
    subst hm
    step as ⟨a, ha⟩
    step as ⟨c, back, hc, hk⟩
    refine ⟨_, rfl, by simp [hk, p1], fun b hb' => ?_⟩
    have ea : a = liveAttempt x x.attempts.val[i.val] := by simp [ha, e]
    rw [hk, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (by omega), List.take_succ_eq_append_getElem hi, List.filter_append,
      List.any_append, ← p2 b hb', List.filter_cons, ← ea]
    split_ifs with q q' q'
    · simp [q, q', hc]
    · simp [q, q', hc, show x.attempts.val[i.val].batch.val < v.val.length from p1 ▸ hb]
    · simp [Ne.symm q]
    · simp
  · rintro it it' v en ⟨p1, p2⟩
    simp only [nunatak.party.Party.live_batches_loop.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, p1, ?_⟩
    rwa [List.take_of_length_le (by simp [e])] at p2
theorem forget_loop_spec (v : alloc.vec.Vec nunatak.party.AttemptMark) (np bp : alloc.vec.Vec Usize)
    (h : ∀ m ∈ v.val, m.batch.val < bp.val.length ∧ m.nonce.val < np.val.length) :
    nunatak.party.Party.forget_loop ⟨0#usize, v.len⟩ v np bp ⦃ w =>
      w.val = v.val.map fun m => { m with batch := bp.val[m.batch.val]!, nonce := np.val[m.nonce.val]! } ⦄ := by
  unfold nunatak.party.Party.forget_loop
  refine index_loop (fun y : Span × alloc.vec.Vec nunatak.party.AttemptMark =>
      nunatak.party.Party.forget_loop.body np bp y.1 y.2)
    (fun i w => w.val = (v.val.take i).map (fun m => { m with batch := bp.val[m.batch.val]!, nonce := np.val[m.nonce.val]! }) ++
      v.val.drop i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi en hw
    have hi : i.val < v.val.length := by simpa using hi
    have lw : w.val.length = v.val.length := by simp [hw]; omega
    have ey : w.val[i.val] = v.val[i.val] := by simp only [hw]; rw [List.getElem_append_right (by simp)]; simp [hi.le]
    obtain ⟨hb, hn⟩ := h _ (List.getElem_mem hi)
    simp only [nunatak.party.Party.forget_loop.body, en, bind_tc_ok, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step as ⟨m, hm⟩
    step as ⟨m', hm'⟩
    rw [ey] at hm hm'
    subst hm hm'
    step with vec_read np _ hn as ⟨a, ha⟩
    step with vec_change w i (by omega) as ⟨m₂, back, _, e1⟩
    step with vec_read bp _ hb as ⟨b, hb'⟩
    have e1 := e1 ({ · with nonce := a })
    step with vec_change _ i (by rw [e1]; simp; omega) as ⟨m₃, back', _, e2⟩
    have e2 := e2 ({ · with batch := b })
    refine ⟨_, rfl, ?_⟩
    rw [e2, e1, List.modify_modify_eq, ← set_eq_modify _ _ (by omega), ey, hw, List.take_succ_eq_append_getElem hi,
      List.drop_eq_getElem_cons hi, List.set_append_right _ _ (by simp), List.length_map, List.length_take,
      min_eq_left hi.le, Nat.sub_self, List.set_cons_zero, List.map_append, List.append_assoc, ha, hb']
    rfl
  · intro it it' w en hw
    simp only [nunatak.party.Party.forget_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hw⟩
/-- m' is the attempt m at the new places of its batch and its nonce. -/
def Moved (m' m : nunatak.party.AttemptMark) : Prop := { m' with batch := m.batch, nonce := m.nonce } = m ∧
  m'.batch.val = (List.range m.batch.val).countP (liveBatch x) ∧ m'.nonce.val = (x.nonces.val.take m.nonce.val).countP (!·.spent)
theorem batch_in_work_eq : nunatak.party.Party.batch_in_work x = ok ((working x).any (·.waits)) := by
  unfold nunatak.party.Party.batch_in_work working
  rcases x.preparing with _ | y
  · rfl
  cases y <;> rfl
theorem forget_busy (h : x.signing.isSome ∨ (working x).any (·.waits)) : nunatak.party.Party.forget x = ok x := by
  unfold nunatak.party.Party.forget
  rw [batch_in_work_eq]
  cases e : x.signing <;> cases e' : (working x).any (·.waits) <;> simp_all [core.option.Option.is_some]
theorem forget_rust (h : Ranges x) (hs : x.signing = none) (hp : (working x).any (·.waits) = false) :
    nunatak.party.Party.forget x ⦃ x' => { x' with batches := x.batches, nonces := x.nonces, attempts := x.attempts } = x ∧
    x'.batches.val = sieve x.batches.val (liveBatch x) ∧ x'.nonces.val = x.nonces.val.filter (!·.spent) ∧
    List.Forall₂ (Moved x) x'.attempts.val (x.attempts.val.filter (liveAttempt x)) ⦄ := by
  unfold nunatak.party.Party.forget
  rw [batch_in_work_eq, hp]
  simp only [hs, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, bind_tc_ok]
  step with live_nonces_spec x as ⟨ln, e₁⟩
  step with live_attempts_spec x h as ⟨la, e₂⟩
  step with live_batches_spec x h la.deref (by simpa using e₂) as ⟨lb, l₃, e₃⟩
  step with places_of_spec ln.deref as ⟨np, l₄, e₄⟩
  step with places_of_spec lb.deref as ⟨bp, l₅, e₅⟩
  simp only [deref_val] at l₄ e₄ l₅ e₅
  have l₁ : ln.val.length = x.nonces.val.length := by simp [e₁]
  step with forget_loop_spec x.attempts np bp (fun m hm => by have := h m hm; omega) as ⟨v, e₆⟩
  step with compact_spec x.nonces ln.deref (by simpa using l₁) as ⟨v₁, c₁⟩
  step with compact_spec v la.deref (by simp [e₂, e₆]) as ⟨v₂, c₂⟩
  step with compact_spec x.batches lb.deref (by simpa using l₃) as ⟨v₃, c₃⟩
  simp only [deref_val] at c₁ c₂ c₃
  have en : ∀ i < x.nonces.val.length, ln.val[i]! = (x.nonces.val[i]?).any (!·.spent) := fun i hi => by simp [e₁, hi]
  refine ⟨by rw [← hs], c₃.trans (sieve_congr e₃), by rw [c₁, sieve_congr en, sieve_filter], ?_⟩
  rw [c₂, ← sieve_filter, sieve_congr (l := x.attempts.val) (Q := (la.val[·]!)) fun i hi => by simp [e₂, hi]]
  refine sieve_rel ?_ _
  rw [e₆, List.forall₂_map_left_iff, List.forall₂_same]
  intro m hm
  obtain ⟨hb, hn⟩ := h m hm
  refine ⟨rfl, (e₅ _ (by omega)).trans (List.countP_congr fun i hi => ?_), (e₄ _ (by omega)).trans ?_⟩
  · rw [e₃ i (by have := List.mem_range.1 hi; omega)]
  · rw [countP_take _ _ hn.le]
    exact List.countP_congr fun i hi => by rw [en i (by have := List.mem_range.1 hi; omega)]

end Refine.Nunatak
