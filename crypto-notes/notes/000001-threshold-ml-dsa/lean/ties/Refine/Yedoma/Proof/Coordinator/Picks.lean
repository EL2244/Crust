import Refine.Yedoma.Proof.Coordinator.Loads
/-! # Salts, free parts and attempts in the code -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical Planning
open Refine.SeedEngine (Matches Words64)

theorem tagOf_bytes (a : Tag) : tagOf (bytes a.val) = a := by
  have h : bytes (tagOf (bytes a.val)).val = bytes a.val := (bytes_arr 64#usize _).trans (ofFn_fix 64 _ (by simp))
  exact Aeneas.Std.Array.ext _ _ (bytes_injective h)
theorem clone_new : alloc.vec.CloneVec.clone core.clone.CloneUsize (alloc.vec.Vec.new Usize) = ok (alloc.vec.Vec.new Usize) := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := (alloc.vec.Vec.new Usize).slice)
    fun _ _ => rfl)
  unfold alloc.vec.CloneVec.clone
  rw [e, bind_tc_ok]
theorem take_salts_spec (salts : Slice (alloc.vec.Vec U8)) : coordinator.take_salts salts ⦃ r => match r with
    | .Ok v => (∀ s ∈ owned salts.val, s.length = 64) ∧ v.val = (owned salts.val).map tagOf
    | .Err e => e = .Malformed ∧ ∃ s ∈ owned salts.val, s.length ≠ 64 ⦄ := by
  unfold coordinator.take_salts coordinator.take_salts_loop
  step as ⟨out, ho, ho'⟩
  · exact array_clone _
  refine bind_with (fun x : alloc.vec.Vec Tag × Bool => (x.2 = true ↔ ∀ s ∈ owned salts.val, s.length = 64) ∧
    (x.2 = true → x.1.val = (owned salts.val).map tagOf)) ?_ ?_
  · refine index_loop _ (fun k (x : alloc.vec.Vec Tag × Bool) => x.1.val.length = salts.val.length ∧
      (x.2 = true ↔ ∀ s ∈ (owned salts.val).take k, s.length = 64) ∧ (x.2 = true → x.1.val.take k = ((owned salts.val).map tagOf).take k))
      _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
    · rintro i it it' ⟨v, good⟩ hi e ⟨h1, h2, h3⟩
      have hi' : i.val < salts.val.length := by simpa using hi
      have et : (owned salts.val).take (i.val + 1) = (owned salts.val).take i.val ++ [bytes salts.val[i.val].val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [owned])]; simp [owned]
      dsimp only at h1 h2 h3
      simp only [coordinator.take_salts_loop.body, e, bind_tc_ok]
      step as ⟨s, hs⟩
      split
      · next h =>
        have h64 : salts.val[i.val].val.length = 64 := by rw [← hs]; simpa using congrArg UScalar.val h
        step as ⟨a, back, ha, hback⟩
        step as ⟨s1, back1, hs1, hback1⟩
        step as ⟨s2, hs2⟩
        step as ⟨s3, hs3⟩
        · simp [hs1, hs2, h64]
        refine ⟨_, rfl, by simp [hback, h1], by simp [et, h2, h64, or_imp, forall_and], fun g => ?_⟩
        have ea : back1 s3 = tagOf (bytes salts.val[i.val].val) := by
          rw [← tagOf_bytes (back1 s3), hback1, hs3, hs2]; simp [Array.from_slice, h64]
        rw [← List.map_take, et, List.map_append, List.map_take, ← h3 g, hback, ea, alloc.vec.Vec.set_val_eq, List.take_add_one,
          List.take_set_of_le le_rfl, List.getElem?_set_self (by omega)]
        rfl
      · next h =>
        have h64 : salts.val[i.val].val.length ≠ 64 := fun h' => h (UScalar.eq_of_val_eq (by simp [hs, h']))
        exact (spec_ok _).2 ⟨_, rfl, h1, by simp [et, h64, or_imp, forall_and], nofun⟩
    · rintro it it' ⟨v, good⟩ e ⟨h1, h2, h3⟩
      simp only [coordinator.take_salts_loop.body, e, bind_tc_ok]
      dsimp only at h1
      rw [List.take_of_length_le (by simp [owned])] at h2
      rw [List.take_of_length_le (by simp [h1]), List.take_of_length_le (by simp [owned])] at h3
      exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
  rintro ⟨v, good⟩ ⟨h1, h2⟩
  cases good
  · exact (spec_ok _).2 ⟨rfl, by simpa using h1⟩
  · exact (spec_ok _).2 ⟨h1.1 rfl, h2 rfl⟩

/-- The parts at these places are locked. -/
def lock (l : List Known) (used : List ℕ) : List Known := l.mapIdx fun j x => if j ∈ used then { x with state := .locked } else x
theorem lock_congr {l : List Known} {u w : List ℕ} (h : ∀ j, j ∈ u ↔ j ∈ w) : lock l u = lock l w := by simp only [lock, h]
theorem lock_name (l : List Known) (u : List ℕ) {j : ℕ} (h : j < l.length) : (lock l u)[j]!.name = l[j]!.name := by
  rw [getElem!_pos _ j (by simpa [lock]), getElem!_pos _ j h]
  simp only [lock, List.getElem_mapIdx]; split <;> rfl
theorem lock_set (l : List Known) (u : List ℕ) (j : ℕ) (h : j < (lock l u).length) :
    (lock l u).set j { (lock l u)[j] with state := .locked } = lock l (u ++ [j]) := by
  apply List.ext_getElem (by simp [lock])
  intro i h1 h2
  simp only [lock, List.getElem_set, List.getElem_mapIdx, List.mem_append, List.mem_singleton]
  by_cases e : j = i
  · subst e; simp only [if_true, or_true]; split <;> rfl
  · simp [e, Ne.symm e]
/-- Part i of a class with these free parts, where the new ones start at first. -/
def pickAt (P : List Known) (free : List ℕ) (first i : ℕ) : Named :=
  free[i]?.elim (.new (first + i - free.length)) fun j => .carried P[j]!.name
def pairOf (a : Array items.Named 2#usize) : Named × Named := (.of a.val[0]!, .of a.val[1]!)
variable [Engine]
def known (c : coordinator.Coordinator) : List Known := c.parts.val.map .of
/-- c' is c with the parts at these places locked. -/
def Locked (c' c : coordinator.Coordinator) (used : List ℕ) : Prop := ∃ v, c' = { c with parts := v } ∧ v.val.map .of = lock (known c) used

theorem free_spec (hw : Words64) (c : coordinator.Coordinator) (k : profile.Kind) (hp : (prof c).Valid)
    (hs : ∀ x ∈ (Books.of c).parts, x.new.Fits (prof c)) :
    coordinator.Coordinator.free c k ⦃ r => placesIn r.val = (Books.of c).free (prof c) k ⦄ := by
  unfold coordinator.Coordinator.free coordinator.Coordinator.free_loop
  refine bind_with _ (classes_spec hw c hp) ?_
  rintro ⟨n, lead⟩ ⟨hn, hlead⟩
  dsimp only at hn hlead ⊢
  step as ⟨out, ho, ho'⟩
  · exact clone_new
  refine index_loop _ (fun m (x : alloc.vec.Vec (alloc.vec.Vec Usize)) => placesIn x.val = (List.range (classes (prof c))).map fun a =>
    (List.range m).filter fun i => (known c)[i]!.kind = k ∧ (known c)[i]!.state = .free ∧ classOf (prof c) (known c)[i]!.new = a)
    _ _ _ _ (by simp) (by simp [ho, placesIn, hn, nats, List.map_const']) ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < c.parts.val.length := by simpa using hi
    have ek : (known c)[i.val]! = .of c.parts.val[i.val] := by rw [getElem!_pos _ _ (by simpa [known])]; simp [known]
    have lx : x.val.length = classes (prof c) := by simpa [placesIn] using congrArg List.length hx
    have fits := hs (.of c.parts.val[i.val]) (List.mem_map_of_mem (List.getElem_mem hi'))
    simp only [coordinator.Coordinator.free_loop.body, e, bind_tc_ok]
    step as ⟨part, hpart⟩
    refine bind_with (fun a : Usize => a.val = classOf (prof c) (Known.of part).new ∧ a.val < classes (prof c)) ?_ ?_
    · rw [← hpart] at fits
      simp only [New.Fits, classOf, classes, ← hlead] at fits ⊢
      cases lead
      · exact (spec_ok _).2 ⟨rfl, fits.2⟩
      · exact (spec_ok _).2 ⟨rfl, fits.1⟩
    rintro a ⟨ha, ha'⟩
    rw [← hpart] at ek
    step as ⟨b, hb⟩
    have skip : ¬ (part.kind = k ∧ Pool.State.of part.state = .free) → placesIn x.val = (List.range (classes (prof c))).map fun a =>
        (List.range (i.val + 1)).filter fun i => (known c)[i]!.kind = k ∧ (known c)[i]!.state = .free ∧ classOf (prof c) (known c)[i]!.new = a := by
      intro h
      rw [hx]
      refine List.map_congr_left fun a _ => ?_
      rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (by rw [ek, decide_eq_true_eq]; exact fun g => h ⟨g.1, g.2.1⟩)]
      simp
    split
    · next kb =>
      step as ⟨b1, hb1⟩
      split
      · next fb =>
        have ea := congrArg (·[a.val]!) hx
        simp only [places_get (show a.val < x.val.length by omega)] at ea
        rw [getElem!_pos _ _ (by simpa using ha'), List.getElem_map, List.getElem_range] at ea
        have : x.val[a.val].val.length ≤ i.val := by
          rw [← nats_len, ea]; exact (List.length_filter_le ..).trans (by simp)
        have := c.parts.property
        step as ⟨v1, back, hv1, hback⟩
        step as ⟨v2, hv2⟩
        refine ⟨_, rfl, ?_⟩
        apply List.ext_getElem (by simp [placesIn, hback, lx])
        intro j h1 h2
        have hj : j < classes (prof c) := by simpa using h2
        have ej := congrArg (·[j]!) hx
        simp only [places_get (show j < x.val.length by omega)] at ej
        rw [getElem!_pos _ _ (by simpa using hj), List.getElem_map, List.getElem_range] at ej
        simp only [placesIn, hback, alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_range, List.getElem_set, List.range_succ,
          List.filter_append]
        have k1 : (Known.of part).kind = k := hb.1 kb
        have k2 : (Known.of part).state = .free := hb1.1 fb
        split
        · next h => subst h; rw [← ea, List.filter_cons_of_pos (by simp [ek, k1, k2, ha])]; simp [hv2, hv1, nats]
        · next h => rw [← ej, List.filter_cons_of_neg (by simp [ek, k1, k2, ← ha, h])]; simp
      · next fb => exact (spec_ok _).2 ⟨_, rfl, skip fun h => fb (hb1.2 h.2)⟩
    · next kb => exact (spec_ok _).2 ⟨_, rfl, skip fun h => kb (hb.2 h.1)⟩
  · intro it it' x e hx
    simp only [coordinator.Coordinator.free_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Books.free, Books.of, known] using hx⟩
theorem pick_spec (c c0 : coordinator.Coordinator) (u : List ℕ) (free : Slice Usize) (i first : Usize) (h : Locked c c0 u)
    (hf : ∀ j ∈ nats free.val, j < (known c0).length) (hb : first.val + i.val ≤ Usize.max) :
    coordinator.Coordinator.pick c free i first ⦃ r c' => Named.of r = pickAt (known c0) (nats free.val) first.val i.val ∧
      Locked c' c0 (u ++ (nats free.val)[i.val]?.toList) ⦄ := by
  obtain ⟨v, rfl, hv⟩ := h
  unfold coordinator.Coordinator.pick
  have lv : v.val.length = (known c0).length := by simpa [lock] using congrArg List.length hv
  dsimp only
  split
  · next lt =>
    have hi : i.val < free.val.length := by scalar_tac
    have ei : (nats free.val)[i.val]? = some free.val[i.val].val := by simp [nats, hi]
    have hj := hf _ (List.mem_of_getElem? ei)
    step as ⟨j, ej⟩
    step as ⟨k, back, hk, hback⟩
    step as ⟨j', ej'⟩
    subst ej ej'
    step as ⟨k1, hk1⟩
    · simp [hback]; omega
    have e1 : (lock (known c0) u)[free.val[i.val].val]'(by simpa [lock]) = .of k := by simp [← hv, hk]
    refine ⟨?_, _, rfl, ?_⟩
    · have := lock_name (known c0) u hj
      rw [getElem!_pos _ _ (by simpa [lock]), e1] at this
      simp only [pickAt, ei, Option.elim, ← this, hk1, hback, alloc.vec.Vec.set_val_eq, List.getElem_set_self]
      rfl
    · rw [ei, Option.toList_some, ← lock_set _ _ _ (by simpa [lock]), e1, hback, alloc.vec.Vec.set_val_eq, List.map_set, hv]
      rfl
  · next lt =>
    have hi : free.val.length ≤ i.val := by scalar_tac
    have ei : (nats free.val)[i.val]? = none := by simp [nats, hi]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    exact ⟨by simp [pickAt, ei, Named.of, hb, ha], v, rfl, by simp [ei, hv]⟩
theorem attempts_spec (c c0 : coordinator.Coordinator) (u : List ℕ) (o : items.Order) (n a b : Usize) (K F : Slice Usize) (h : Locked c c0 u)
    (hk : ∀ j ∈ nats K.val, j < (known c0).length) (hf : ∀ j ∈ nats F.val, j < (known c0).length) (ha : a.val ≤ 64) (hb : b.val ≤ 64)
    (hn : o.attempts.val.length + n.val ≤ 64) :
    coordinator.Coordinator.attempts c o n K F (Array.make 2#usize [a, b]) ⦃ c' o' =>
      Locked c' c0 (u ++ ((nats K.val).take n.val ++ (nats F.val).take n.val)) ∧ ∃ v, o' = { o with attempts := v } ∧
        v.val.map pairOf = o.attempts.val.map pairOf ++ (List.range n.val).map fun i =>
          (pickAt (known c0) (nats K.val) a.val i, pickAt (known c0) (nats F.val) b.val i) ⦄ := by
  unfold coordinator.Coordinator.attempts coordinator.Coordinator.attempts_loop
  have big := usize_big
  refine index_loop _ (fun m (x : coordinator.Coordinator × items.Order) =>
    Locked x.1 c0 (u ++ ((nats K.val).take m ++ (nats F.val).take m)) ∧ ∃ v, x.2 = { o with attempts := v } ∧
      v.val.map pairOf = o.attempts.val.map pairOf ++ (List.range m).map fun i =>
        (pickAt (known c0) (nats K.val) a.val i, pickAt (known c0) (nats F.val) b.val i))
    _ _ _ _ (by simp) ⟨by simpa using h, _, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, _⟩ hi e ⟨h1, v, rfl, h2⟩
    have lv : v.val.length = o.attempts.val.length + i.val := by simpa using congrArg List.length h2
    simp only [coordinator.Coordinator.attempts_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    obtain rfl : i1 = a := by simpa using e1
    refine bind_with _ (pick_spec x c0 _ K i i1 h1 hk (by omega)) ?_
    rintro ⟨k, x1⟩ ⟨p1, l1⟩
    step as ⟨i2, e2⟩
    obtain rfl : i2 = b := by simpa using e2
    refine bind_with _ (pick_spec x1 c0 _ F i i2 l1 hf (by omega)) ?_
    rintro ⟨f, x2⟩ ⟨p2, w, rfl, l2⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ⟨w, rfl, l2.trans (lock_congr fun j => ?_)⟩, _, rfl, ?_⟩
    · simp only [List.take_add_one, List.mem_append]; tauto
    · rw [hv', List.map_append, h2, List.range_succ, List.map_append, List.append_assoc]
      simp [pairOf, p1, p2]
  · rintro it it' ⟨x, o'⟩ e h
    simp only [coordinator.Coordinator.attempts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Yedoma.Proof.Coordinator
