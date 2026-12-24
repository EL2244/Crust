import Refine.Serac.Statement.Coordinator
import Refine.Serac.Proof.Order
import Refine.NunatakCores.Proof.Coordinator.Resume
/-! # The coordinator's lists of items and pools -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

abbrev Items := alloc.vec.Vec coordinator.Known
abbrev Pools := alloc.vec.Vec coordinator.Kits
abbrev Names := alloc.vec.Vec order.Name
abbrev Messages := Slice (alloc.vec.Vec U8)

theorem strings_eq : strings = NunatakCores.strings := rfl
theorem strings_length (l : List (alloc.vec.Vec U8)) : (strings l).length = l.length := by simp [strings]
theorem same_refl (c : Coordinator) : Same c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem _root_.Refine.Serac.Same.trans {a b c : Coordinator} (h : Same a b) (k : Same b c) : Same a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, k5.trans h5, k6.trans h6⟩
theorem state_eq (a b : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq a b ⦃ r => (r = true ↔ stand a = stand b) ⦄ := by
  unfold pool.State.Insts.CoreCmpPartialEqState.eq
  cases a <;> cases b <;> simp [stand, read_discriminant, pool.State.read_discriminant, array_eq]
  rename_i x _ y _
  have inj : x.val = y.val ↔ x = y := ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
  split <;> simp_all [lift, UScalar.eq_equiv]
theorem digest_eq (a b : Option (Array U8 64#usize)) : core.option.Option.Insts.CoreCmpPartialEqOption.eq
    (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) a b = ok (decide (a.map (bytes ·.val) = b.map (bytes ·.val))) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, array_eq, array_iff]
@[step] theorem none_spec : deposits.Both.Insts.CoreDefaultDefault.default ⦃ r => both r = none' ∧ RedSix r.p.val ⦄ := by
  simp [deposits.Both.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, both, none', elsSix, elsK, RedSix]
@[step] theorem first_spec (c : Coordinator) : Coordinator.first c ⦃ r => (r = true ↔ c.group.profile.kind = .First) ⦄ := kindEq_spec _ _

/-- A loop that keeps the last place whose entry meets a test. -/
theorem last_loop {α : Type} (body : Span × Option Usize → Result (ControlFlow (Span × Option Usize) (Option Usize))) (hit : α → Prop) (l : List α)
    (n : Usize) (hn : n.val = l.length)
    (hs : ∀ (i : Usize) it it' o (hi : i.val < l.length), nextOf it = ok (some i, it') → body (it, o) ⦃ r =>
      r = .cont (it', if hit l[i.val] then some i else o) ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = .done o ⦄) :
    loop body (⟨0#usize, n⟩, none) ⦃ r => r.map (·.val) = lastOf hit l ∧ ∀ i ∈ r, i.val < l.length ⦄ := by
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) =
    ((List.range k).filter fun i => ∃ h ∈ l[i]?, hit h).getLast? ∧ ∀ i ∈ o, i.val < l.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < l.length := by omega
    refine spec_mono (hs i it it' s hi e) ?_
    rintro _ rfl
    rw [List.range_succ, List.filter_append]
    by_cases c : hit l[i.val]
    · exact ⟨_, rfl, by simp [c, hi], by simpa [c] using hi⟩
    · exact ⟨_, rfl, by simpa [c, hi] using h1, by simpa [c] using h2⟩
  · rintro it it' s e ⟨h1, h2⟩
    exact spec_mono (hd it it' s e) fun _ h => ⟨_, h, by rw [h1, hn]; rfl, h2⟩
theorem lastOf_some {α : Type} {hit : α → Prop} {l : List α} {i : ℕ} (h : lastOf hit l = some i) : ∃ x, l[i]? = some x ∧ hit x := by
  have := List.mem_of_getLast? h
  simpa using (List.mem_filter.1 this).2

@[step] theorem find_spec (l : Slice coordinator.Known) (x : order.Name) :
    coordinator.find l x ⦃ r => r.map (·.val) = placeOf (l.val.map known) (nameId x) ∧ ∀ i ∈ r, i.val < l.val.length ⦄ := by
  unfold coordinator.find coordinator.find_loop
  refine spec_mono (last_loop _ (·.id = nameId x) (l.val.map known) _ (by simp) ?_ ?_) (by simp [placeOf])
  · intro i it it' o hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.find_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    split <;> rename_i c <;> simp [c, ← hk, known] at hb ⊢ <;> simp [hb]
  · intro it it' s e
    simp [coordinator.find_loop.body, e]
@[step] theorem stocked_spec (l : Slice coordinator.Kits) (x : Option (Array U8 64#usize)) : coordinator.stocked l x
    ⦃ r => r.map (·.val) = stocked (l.val.map stock) (x.map (bytes ·.val)) ∧ ∀ i ∈ r, i.val < l.val.length ⦄ := by
  unfold coordinator.stocked coordinator.stocked_loop
  refine spec_mono (last_loop _ (fun s : Stock => s.free ≠ [] ∧ ∀ g ∈ x.map (bytes ·.val), g = s.id) (l.val.map stock) _ (by simp) ?_ ?_)
    (by simp [stocked])
  · intro i it it' o hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.stocked_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    split <;> rename_i c
    · have : k.free.val = [] := by simpa [c] using hb
      simp [← hk, stock, this]
    have ne : k.free.val ≠ [] := by simpa [c] using hb
    rcases x with _ | g
    · simp [← hk, stock, ne]
    · simp only [Option.isNone_some, Bool.false_eq_true, if_false]
      step as ⟨k1, hk1⟩
      rw [digest_eq, bind_tc_ok]
      split <;> rename_i d <;> simp [hk1, ← hk] at d <;> simp [← hk, stock, ne, d]
  · intro it it' s e
    simp [coordinator.stocked_loop.body, e]
@[step] theorem pool_of_spec (l : Slice coordinator.Kits) (g : Array U8 64#usize) : coordinator.pool_of l g
    ⦃ r => r.map (·.val) = lastOf (·.id = bytes g.val) (l.val.map stock) ∧ ∀ i ∈ r, i.val < l.val.length ⦄ := by
  unfold coordinator.pool_of coordinator.pool_of_loop
  refine spec_mono (last_loop _ (·.id = bytes g.val) (l.val.map stock) _ (by simp) ?_ ?_) (by simp)
  · intro i it it' o hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.pool_of_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    rw [array_eq, bind_tc_ok]
    split <;> rename_i c <;> simp at c <;> simp [← hk, stock, c, array_iff]
  · intro it it' s e
    simp [coordinator.pool_of_loop.body, e]
theorem set_raw (l : Slice coordinator.Known) (a b : pool.State) : coordinator.set l a b ⦃ r =>
    r.val = l.val.map fun h => if stand h.state = stand a then { h with state := b } else h ⦄ := by
  unfold coordinator.set coordinator.set_loop
  set F : coordinator.Known → coordinator.Known := fun h => if stand h.state = stand a then { h with state := b } else h with hF
  refine index_loop _ (fun n (s : Slice coordinator.Known) => s.val = (l.val.take n).map F ++ l.val.drop n) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e h
    have hi : i.val < l.val.length := by simpa using hi
    have ls : s.val.length = l.val.length := by rw [h]; simp; omega
    have here : s.val[i.val] = l.val[i.val] := by simp [h, List.getElem_append_right, min_eq_left hi.le]
    have next (y) (hy : y = F l.val[i.val]) : s.val.set i.val y = (l.val.take (i.val + 1)).map F ++ l.val.drop (i.val + 1) := by
      rw [h, List.set_append_right _ _ (by simp), List.take_add_one, List.drop_eq_getElem_cons hi, List.getElem?_eq_getElem hi, hy]
      simp only [List.length_map, List.length_take, min_eq_left hi.le, Nat.sub_self, List.set_cons_zero, Option.toList_some, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    simp only [coordinator.set_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with state_eq as ⟨c, hc⟩
    split <;> rename_i d
    · step as ⟨y, back, hy, hback⟩
      exact ⟨_, rfl, by rw [hback, Slice.set_val_eq]; exact next { y with state := b } (by rw [hF, ← here, ← hx, hy, ← hx]; simp [hc.1 d])⟩
    · refine ⟨_, rfl, ?_⟩
      rw [← next s.val[i.val] (by rw [hF, ← here, ← hx]; simp [mt hc.2 d]), List.set_getElem_self]
  · rintro it it' s e h
    simp only [coordinator.set_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h⟩
@[step] theorem set_spec (l : Slice coordinator.Known) (a b : pool.State) : coordinator.set l a b ⦃ r =>
    r.val.map known = restate (l.val.map known) (stand a) (stand b) ∧ r.val.map (·.sums) = l.val.map (·.sums) ⦄ := by
  refine spec_mono (set_raw l a b) fun r h => ?_
  simp only [h, restate, List.map_map]
  constructor <;> refine List.map_congr_left fun x _ => ?_ <;> by_cases c : stand x.state = stand a <;> simp [known, c]
/-- Items with the same sums have reduced sums alike. -/
theorem red_of {l l' : List coordinator.Known} (e : l'.map (·.sums) = l.map (·.sums)) (h : ∀ x ∈ l, RedSix x.sums.p.val) :
    ∀ x ∈ l', RedSix x.sums.p.val := fun x m => by
  have : x.sums ∈ l.map (·.sums) := e ▸ List.mem_map_of_mem m
  obtain ⟨y, hy, e⟩ := List.mem_map.1 this
  exact e ▸ h y hy

theorem item_at (l : Slice coordinator.Known) (x : Ident) {o : Option Usize} (h : o.map (·.val) = placeOf (l.val.map known) x) :
    itemOf (l.val.map known) x = o.bind fun i => l.val[i.val]?.map known := by
  rw [itemOf, ← h]; cases o <;> simp
@[step] theorem source_spec (l : Slice coordinator.Known) (s : Slice coordinator.Kits) (x : coordinator.Live) (h : x.of.names.val ≠ []) :
    coordinator.source l s x ⦃ r => (∀ b : Board, b.items = l.val.map known → b.pools = s.val.map stock → r.map (·.val) = b.source (live x)) ∧
      ∀ i ∈ r, i.val < s.val.length ⦄ := by
  unfold coordinator.source
  have := List.length_pos_iff.2 h
  step as ⟨n, hn⟩
  step as ⟨o, h1, h2⟩
  have e : (live x).of.names[0]! = nameId n := by simp [live, due, hn, this]
  rcases o with _ | i
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact ⟨fun b e1 _ => by rw [Board.source, e1, e, item_at l _ h1]; rfl, by simp⟩
  have hi := h2 i rfl
  simp only [branch_some, bind_tc_ok]
  step as ⟨k, hk⟩
  step as ⟨r, r1, r2⟩
  exact ⟨fun b e1 e2 => by rw [Board.source, e1, e2, e, item_at l _ h1, r1]; simp [hi, hk, known], r2⟩

end Refine.Serac.Proof.Coord
