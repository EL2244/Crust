import Refine.GraupelReshare.Proof.Base
/-! # Messages cut into pieces and handed on -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord
namespace Relay
variable {n m : ℕ}
theorem ok_of {α : Type} {x : α} {P : α → Prop} (h : P x) : (.ok x : Result α) ⦃ y => P y ⦄ := by simpa using h
/-- Message k, and piece i of a string. -/
def at' (x : List (alloc.vec.Vec U8)) (k : ℕ) : Bytes := bytes (x[k]!).val
def cutAt (x : Bytes) (size i : ℕ) : Bytes := (x.drop (size * i)).take size
theorem cutAt_length_le (x : Bytes) (size i : ℕ) : (cutAt x size i).length ≤ size := by simp [cutAt]
theorem flat_le (l : List ℕ) (f : ℕ → Bytes) (c : ℕ) (h : ∀ a, (f a).length ≤ c) : (l.flatMap f).length ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega

theorem map_sort_iff {α β : Type} [Inhabited α] {S : Finset (Fin n)} {y : List α} {g : α → β} {f : Fin n → β} :
    y.map g = S.sort.map f ↔ y.length = #S ∧ ∀ j ∈ S, g y[place S j]! = f j := by
  constructor
  · intro h
    have hl : y.length = #S := by simpa using congrArg List.length h
    refine ⟨hl, fun j hj => ?_⟩
    have hp : place S j < y.length := hl ▸ place_lt hj
    have := congrArg (·[place S j]?) h
    simpa [List.getElem?_map, sort_place hj, hp] using this
  · rintro ⟨hl, h⟩
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < #S
    · obtain ⟨j, hj, rfl⟩ := exists_place hk
      have := h j hj
      have hp : place S j < y.length := hl ▸ place_lt hj
      rw [List.getElem?_map, List.getElem?_map, sort_place hj, List.getElem?_eq_getElem hp, ← getElem!_pos y _ hp]
      exact congrArg some this
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
theorem sort_eq_range (S : Finset (Fin n)) {β : Type} (F : Fin n → β) (G : ℕ → β) (h : ∀ j ∈ S, G (place S j) = F j) :
    (List.range #S).map G = S.sort.map F :=
  map_sort_iff.2 ⟨by simp, fun j hj => by rw [getElem!_pos _ _ (by simpa using place_lt hj)]; simpa using h j hj⟩
theorem row_filterMap {α : Type} (l : List α) (v : α → Option (Fin m → Fin 256)) :
    row (l.filterMap v) = l.flatMap fun j => (v j).elim [] List.ofFn := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases h : v a with _ | b <;> simp_all [row]
/-- The entries on S in a row, by the places of S. -/
theorem row_by_place (S : Finset (Fin n)) (v : Fin n → Option (Fin m → Fin 256)) (G : ℕ → Bytes)
    (h : ∀ j ∈ S, G (place S j) = (v j).elim [] List.ofFn) :
    (List.range #S).flatMap G = row (entries fun j => if j ∈ S then v j else none) := by
  rw [entries_eq_sort (S := S) fun j hj => if_neg hj, row_filterMap, List.flatMap_def, sort_eq_range S _ G h, List.flatMap_def]
  exact congrArg _ (List.map_congr_left fun j hj => by rw [if_pos ((mem_sort _).1 hj)])
theorem cut_row {T : Finset (Fin n)} {t : Fin n → Option (Fin m → Fin 256)} (h : On (· ∈ T) t) {j : Fin n} (hj : j ∈ T) :
    cutAt (row (entries t)) m (place T j) = (t j).elim [] List.ofFn := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((h j).2 hj)
  rw [hv]; exact row_piece _ _ v (by rw [entries_place h hj, hv])
theorem exists_on (T : Finset (Fin n)) (x : Bytes) (h : x.length = m * #T) :
    ∃ t : Fin n → Option (Fin m → Fin 256), On (· ∈ T) t ∧ row (entries t) = x := by
  obtain ⟨l, hl, rfl⟩ := exists_row (m := m) x _ h
  obtain ⟨t, ht, rfl⟩ := exists_entries T l hl
  exact ⟨t, ht, rfl⟩
theorem row_on_length {T : Finset (Fin n)} {t : Fin n → Option (Fin m → Fin 256)} (h : On (· ∈ T) t) :
    (row (entries t)).length = m * #T := by rw [row_length, entries_length h]

theorem sized_spec (x : Replies) (old a new b : Usize) (h : old.val + new.val ≤ 256) : graupel_reshare.sized x old a new b ⦃ out =>
    out = if x.length = old.val + new.val ∧ ∀ k < x.length, (at' x.val k).length = if k < old.val then a.val else b.val
      then .Ok () else .Err .Malformed ⦄ := by
  have := usize_big
  unfold graupel_reshare.sized
  step as ⟨s, hs⟩
  split
  · exact ok_of (by rw [if_neg]; scalar_tac)
  have hl : x.length = old.val + new.val := by scalar_tac
  have : graupel_reshare.sized_loop ⟨0#usize, x.len⟩ x old a b true ⦃ r => r = true ↔ true = true ∧ ∀ j, (0#usize).val ≤ j → j < x.len.val →
      (at' x.val j).length = if j < old.val then a.val else b.val ⦄ := by
    unfold graupel_reshare.sized_loop
    refine all_loop _ _ _ _ _ (by simp) ?_ ?_
    · intro i it it' r _ hi hn
      have hi' : i.val < x.val.length := by scalar_tac
      simp only [graupel_reshare.sized_loop.body, hn, bind_tc_ok]
      cases r
      · simp
      simp only [if_true]
      step as ⟨v, hv⟩
      by_cases c : i < old
      · simp only [c, if_true, bind_tc_ok]
        refine ok_of ⟨_, rfl, ?_⟩
        have : i.val < old.val := c
        simp [at', hi', this, hv]; scalar_tac
      · simp only [c, if_false, bind_tc_ok]
        refine ok_of ⟨_, rfl, ?_⟩
        have : ¬ i.val < old.val := c
        simp [at', hi', this, hv]; scalar_tac
    · intro it it' r hn; simp [graupel_reshare.sized_loop.body, hn]
  step with this as ⟨fit, hf⟩
  split
  · exact ok_of (by rw [if_pos ⟨hl, fun k hk => hf.1 ‹_› k (by simp) (by simpa using hk)⟩])
  · exact ok_of (by rw [if_neg fun p => ‹¬ fit = true› (hf.2 fun k _ hk => p.2 k (by simpa using hk))])

/-- A loop that appends G k at each turn. -/
theorem append_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (G : ℕ → Bytes) (c : ℕ) (e : Usize) (v₀ : alloc.vec.Vec U8) (hG : ∀ k, (G k).length ≤ c)
    (hs : ∀ (i : Usize) it it' v, i.val < e.val → nextOf it = .ok (some i, it') → v.val.length ≤ v₀.val.length + c * i.val →
      body (it, v) ⦃ r => ∃ v', r = .cont (it', v') ∧ bytes v'.val = bytes v.val ++ G i.val ⦄)
    (hd : ∀ it it' v, nextOf it = .ok (none, it') → body (it, v) ⦃ r => r = .done v ⦄) :
    loop body (⟨0#usize, e⟩, v₀) ⦃ v => bytes v.val = bytes v₀.val ++ (List.range e.val).flatMap G ⦄ := by
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = bytes v₀.val ++ (List.range k).flatMap G) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' v hi hn hv
    have : v.val.length ≤ v₀.val.length + c * i.val := by
      have := flat_le (List.range i.val) G c hG
      rw [← bytes_length, hv, List.length_append, bytes_length]; simpa using this
    refine spec_mono (hs i it it' v hi hn this) ?_
    rintro r ⟨v', rfl, h⟩
    exact ⟨v', rfl, by rw [h, hv, List.range_succ, List.flatMap_append]; simp⟩
  · intro it it' v hn hv
    exact spec_mono (hd it it' v hn) fun r h => ⟨v, h, hv⟩
/-- A loop from a to e that pushes, at its turn k, a value y with g y = G k. -/
theorem push_loop {α β : Type} (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (g : α → β) (G : ℕ → β) (a e : Usize) (h : a.val ≤ e.val)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec α), a.val ≤ i.val → i.val < e.val → nextOf it = .ok (some i, it') →
      v.val.length ≤ i.val → body (it, v) ⦃ r => ∃ v' y, r = .cont (it', v') ∧ v'.val = v.val ++ [y] ∧ g y = G (i.val - a.val) ⦄)
    (hd : ∀ it it' v, nextOf it = .ok (none, it') → body (it, v) ⦃ r => r = .done v ⦄) :
    loop body (⟨a, e⟩, alloc.vec.Vec.new α) ⦃ v => v.val.map g = (List.range (e.val - a.val)).map G ⦄ := by
  refine index_loop _ (fun k (v : alloc.vec.Vec α) => a.val ≤ k ∧ v.val.map g = (List.range (k - a.val)).map G) _ _ _ _
    h (by simp) ?_ ?_
  · rintro i it it' v hi hn ⟨ha, hv⟩
    have : v.val.length ≤ i.val := by have := congrArg List.length hv; simp at this; omega
    refine spec_mono (hs i it it' v ha hi hn this) ?_
    rintro r ⟨v', y, rfl, h1, h2⟩
    exact ⟨v', rfl, by omega, by rw [h1, List.map_append, hv, Nat.succ_sub ha, List.range_succ, List.map_append]; simp [h2]⟩
  · rintro it it' v hn ⟨-, hv⟩
    exact spec_mono (hd it it' v hn) fun r h => ⟨v, h, hv⟩

theorem column_spec (x : Replies) (size k : Usize) (hl : x.length ≤ 256) (hs : size.val ≤ 2 ^ 20) (hk : k.val < 256)
    (h : ∀ f < x.length, size.val * (k.val + 1) ≤ (at' x.val f).length) : graupel_reshare.column x size k ⦃ v =>
      bytes v.val = (List.range x.length).flatMap fun f => cutAt (at' x.val f) size.val k.val ⦄ := by
  have := usize_big
  unfold graupel_reshare.column graupel_reshare.column_loop
  refine spec_mono (append_loop _ (fun f => cutAt (at' x.val f) size.val k.val) size.val _ _ (fun _ => cutAt_length_le ..) ?_ ?_)
    fun v hv => by simpa using hv
  · intro i it it' v hi hn hv
    have hi' : i.val < x.val.length := by scalar_tac
    have h1 := h i.val hi'
    have h2 : size.val * i.val ≤ 2 ^ 20 * 256 := Nat.mul_le_mul hs (by scalar_tac)
    simp only [graupel_reshare.column_loop.body, hn, bind_tc_ok]
    step as ⟨y, hy⟩
    have e : at' x.val i.val = bytes y.deref.val := by simp [at', hi', hy, alloc.vec.Vec.deref]
    step with piece_spec y.deref size k (by rw [e, bytes_length] at h1; exact h1) (by omega) as ⟨s, hs'⟩
    have : s.val.length ≤ size.val := by rw [hs', List.length_take]; omega
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, by rw [hv', bytes_append, hs', bytes_take, bytes_drop, e, cutAt]⟩
  · intro it it' v hn; simp [graupel_reshare.column_loop.body, hn]

theorem column_after_spec (x : Replies) (first size k : Usize) (hl : x.length ≤ 256) (hs : size.val ≤ 2 ^ 20) (hk : k.val < 256)
    (h : ∀ f < x.length, first.val + size.val * (k.val + 1) ≤ (at' x.val f).length) :
    graupel_reshare.column_after x first size k ⦃ v =>
      bytes v.val = (List.range x.length).flatMap fun f => cutAt ((at' x.val f).drop first.val) size.val k.val ⦄ := by
  have := usize_big
  unfold graupel_reshare.column_after graupel_reshare.column_after_loop
  refine spec_mono (append_loop _ (fun f => cutAt ((at' x.val f).drop first.val) size.val k.val) size.val _ _
    (fun _ => cutAt_length_le ..) ?_ ?_) fun v hv => by simpa using hv
  · intro i it it' v hi hn hv
    have hi' : i.val < x.val.length := by scalar_tac
    have h1 := h i.val hi'
    have h2 : size.val * i.val ≤ 2 ^ 20 * 256 := Nat.mul_le_mul hs (by scalar_tac)
    simp only [graupel_reshare.column_after_loop.body, hn, bind_tc_ok]
    step as ⟨y, hy⟩
    have e : at' x.val i.val = bytes y.val := by simp [at', hi', hy]
    rw [e, bytes_length] at h1
    step as ⟨u, hu, hu'⟩
    step with piece_spec u size k (by simp only [Slice.length, hu, List.length_drop]; omega) (by omega) as ⟨s, hs'⟩
    have : s.val.length ≤ size.val := by rw [hs', List.length_take]; omega
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, by rw [hv', bytes_append, hs', bytes_take, bytes_drop, hu, bytes_drop, e, cutAt]⟩
  · intro it it' v hn; simp [graupel_reshare.column_after_loop.body, hn]

def slotOf (f t : ℕ) : ℕ := if f < t then t - 1 else t
theorem slot_spec (f t : Usize) : graupel_reshare.slot f t ⦃ s => s.val = slotOf f.val t.val ⦄ := by
  unfold graupel_reshare.slot slotOf
  split
  · step*
  · exact ok_of (by rw [if_neg (by scalar_tac)])
theorem tags_to_spec (x : Replies) (t : Usize) (hl : x.length ≤ 256) (ht : t.val < 256)
    (h : ∀ f < x.length, f ≠ t.val → 32 * (slotOf f t.val + 1) ≤ (at' x.val f).length) : graupel_reshare.tags_to x t ⦃ v =>
      bytes v.val = (List.range x.length).flatMap fun f => if f = t.val then [] else cutAt (at' x.val f) 32 (slotOf f t.val) ⦄ := by
  have := usize_big
  unfold graupel_reshare.tags_to graupel_reshare.tags_to_loop
  refine spec_mono (append_loop _ (fun f => if f = t.val then [] else cutAt (at' x.val f) 32 (slotOf f t.val)) 32 _ _
    (fun _ => by split; simp; exact cutAt_length_le ..) ?_ ?_) fun v hv => by simpa using hv
  · intro i it it' v hi hn hv
    have hi' : i.val < x.val.length := by scalar_tac
    simp only [graupel_reshare.tags_to_loop.body, hn, bind_tc_ok, graupel_reshare.TAG]
    change WP.spec (if (i != t) = true then _ else _) _
    by_cases hc : i = t
    swap
    · have hne : i.val ≠ t.val := by scalar_tac
      rw [if_pos (show (i != t) = true by simpa using hc)]
      have h1 := h i.val hi' hne
      step as ⟨y, hy⟩
      step with slot_spec as ⟨s, hs⟩
      have e : at' x.val i.val = bytes y.deref.val := by simp [at', hi', hy, alloc.vec.Vec.deref]
      step with piece_spec y.deref 32#usize s (by rw [e, bytes_length, ← hs] at h1; exact h1)
        (by rw [hs, slotOf]; split <;> omega) as ⟨p, hp⟩
      have : p.val.length ≤ 32 := by rw [hp, List.length_take]; omega
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by rw [hv', bytes_append, hp, bytes_take, bytes_drop, if_neg hne, e, cutAt, hs]⟩
    · rw [if_neg (show ¬ (i != t) = true by simp [hc])]
      exact ok_of ⟨_, rfl, by rw [if_pos (by rw [hc])]; simp⟩
  · intro it it' v hn; simp [graupel_reshare.tags_to_loop.body, hn]
end Relay
end Refine.GraupelReshare
