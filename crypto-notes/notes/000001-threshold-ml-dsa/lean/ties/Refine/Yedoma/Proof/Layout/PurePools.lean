import Refine.Yedoma.Proof.Layout.PureLots
/-! # Pools of nonces, and the places of digits -/
namespace Refine.Yedoma.Pure
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Words64)
open Deal (Pool Lines pairs)
open profile (Kind)
variable {p : profile.Profile} {o : items.Order}

/-- The new parts of a lot with their turns and slots, and the keys in the order of first use. -/
noncomputable def partsOf (O : Order) (x : Lot × ℕ) : List (New × ℕ × ℕ) :=
  if x.1.kind = .Low then [] else (List.range x.1.count).map fun a => ((O.news x.1.kind)[x.1.first + a]!, x.2, a)
noncomputable def keysOf (all : List (New × ℕ × ℕ)) : List New := all.foldl (fun l x => if x.1 ∈ l then l else l ++ [x.1]) []
theorem keysOf_concat (all : List (New × ℕ × ℕ)) (x) : keysOf (all ++ [x]) = if x.1 ∈ keysOf all then keysOf all else keysOf all ++ [x.1] := by
  rw [keysOf, List.foldl_append]; rfl
theorem keysOf_facts (all : List (New × ℕ × ℕ)) : (keysOf all).Nodup ∧ (keysOf all).length ≤ all.length ∧ ∀ x ∈ all, x.1 ∈ keysOf all := by
  induction all using List.reverseRecOn with
  | nil => simp [keysOf]
  | append_singleton l x ih =>
    rw [keysOf_concat]
    split <;> rename_i c
    · exact ⟨ih.1, by simp; omega, fun y m => (List.mem_append.1 m).elim (ih.2.2 y) fun m => by simp at m; rwa [m]⟩
    · exact ⟨by simp [List.nodup_append, ih.1]; rintro a m rfl; exact c m, by simp; omega,
        fun y m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (ih.2.2 y m)) fun m => by simp at m; simp [m]⟩
theorem keysOf_length (all : List (New × ℕ × ℕ)) : (keysOf all).length ≤ all.length := (keysOf_facts all).2.1
/-- The parts all are filed under their keys. -/
def Filed (all : List (New × ℕ × ℕ)) (keys : alloc.vec.Vec items.New) (parts : alloc.vec.Vec (alloc.vec.Vec (Usize × Usize))) : Prop :=
  keys.val.map New.of = keysOf all ∧ parts.val.map (pairs ·.val) = (keysOf all).map fun k => (all.filter (·.1 = k)).map (·.2)
theorem place_of_spec (keys : Slice items.New) (new : items.New) : layout.place_of keys new ⦃ a =>
    a.val = keys.val.length ∧ New.of new ∉ keys.val.map New.of ∨ (keys.val.map New.of)[a.val]? = some (.of new) ⦄ := by
  unfold layout.place_of layout.place_of_loop
  refine index_loop (fun x => layout.place_of_loop.body keys new x.1 x.2) (fun k (a : Usize) =>
    a.val = keys.val.length ∧ New.of new ∉ (keys.val.map New.of).take k ∨ (keys.val.map New.of)[a.val]? = some (.of new)) _ 0#usize _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' a hi e h
    have hi' : i.val < keys.val.length := by simpa using hi
    simp only [layout.place_of_loop.body, e, bind_tc_ok]
    step as ⟨n, en⟩
    have : items.New.Insts.CoreCmpPartialEqNew.eq n new = ok (decide (New.of n = .of new)) := by
      simp only [items.New.Insts.CoreCmpPartialEqNew.eq, New.of, New.mk.injEq]
      split <;> rename_i c <;> simp [UScalar.eq_equiv] at c ⊢ <;> simp [c]
    simp only [this, bind_tc_ok, decide_eq_true_eq]
    split <;> rename_i c <;> simp only [spec_ok]
    · exact ⟨_, rfl, .inr (by simp [hi', ← en, c])⟩
    · refine ⟨_, rfl, h.imp_left fun h => ⟨h.1, ?_⟩⟩
      rw [List.take_add_one]; simp [hi', ← en, Ne.symm c]; simpa using h.2
  · intro it it' a e h
    simp only [layout.place_of_loop.body, e, bind_tc_ok]
    exact ⟨a, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem file_spec (x : layout.Sort) (g : Usize) (keys parts) (all) (h : Filed all keys parts) (hl : all.length ≤ 1024) (hk : x.kind ≠ .Low)
    (hn : (Lot.of x).first + (Lot.of x).count ≤ ((Order.of o).news (Lot.of x).kind).length) (hc : x.first.val + x.count.val ≤ 64) :
    layout.file o x g keys parts ⦃ keys' parts' => Filed (all ++ partsOf (.of o) (.of x, g.val)) keys' parts' ⦄ := by
  have := usize_big
  simp only [Lot.of] at hn
  let f (a : ℕ) : New × ℕ × ℕ := (((Order.of o).news x.kind)[x.first.val + a]!, g.val, a)
  unfold layout.file layout.file_loop
  refine index_loop (fun y => layout.file_loop.body o x.kind x.first g y.1 y.2.1 y.2.2)
    (fun k y => Filed (all ++ (List.range k).map f) y.1 y.2) _ 0#usize _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro a it it' ⟨keys, parts⟩ ha e h
    rw [List.range_succ, List.map_append, ← List.append_assoc]
    have lA : (all ++ (List.range a.val).map f).length ≤ 2048 := by simp; omega
    generalize all ++ (List.range a.val).map f = A at h lA
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    obtain ⟨k1, k2, k3⟩ := keysOf_facts A
    have lk : keys.val.length = (keysOf A).length := by simp [← h1]
    have lp : parts.val.length = keys.val.length := by simpa [← h1] using congrArg List.length h2
    simp only [layout.file_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨new, en⟩
    have hf : f a.val = (.of new, g.val, a.val) := by simp only [f, en, ei]
    step with place_of_spec as ⟨t, ht⟩
    rw [deref_val, h1] at ht
    simp only [List.map, hf, Filed, keysOf_concat]
    have head : (if t = keys.len then do
          let keys2 ← keys.push new
          let parts2 ← parts.push (alloc.vec.Vec.new (Usize × Usize))
          ok (keys2, parts2)
        else ok (keys, parts) : Result _) ⦃ keys1 parts1 => if New.of new ∈ keysOf A then keys1 = keys ∧ parts1 = parts ∧
          (keysOf A)[t.val]? = some (.of new) else keys1.val = keys.val ++ [new] ∧ parts1.val = parts.val ++ [.new _] ∧
            t.val = keys.val.length ⦄ := by
      rcases ht with ⟨h, h'⟩ | h
      · rw [if_pos (by scalar_tac)]
        step as ⟨k2, e2⟩
        step as ⟨p2, e3⟩
        simp [h', e2, e3, h]
      · have := (List.getElem?_eq_some_iff.1 h).1
        rw [if_neg (by scalar_tac)]
        simp [List.mem_of_getElem? h, h]
    step with head as ⟨keys1, parts1, h3⟩
    split at h3 <;> rename_i c
    · obtain ⟨rfl, rfl, h3⟩ := h3
      obtain ⟨lt, h3⟩ := List.getElem?_eq_some_iff.1 h3
      step as ⟨v, back, ev, eback⟩
      have hv : pairs v.val = (A.filter (·.1 = New.of new)).map (·.2) := by
        have := congrArg (·[t.val]?) h2
        simpa [lt, show t.val < parts1.val.length by omega, ← ev, h3] using this
      have : v.val.length ≤ A.length := by
        have := congrArg List.length hv
        have := List.length_filter_le (fun x => decide (x.1 = New.of new)) A
        simp [pairs] at *; omega
      step as ⟨v1, e1⟩
      refine ⟨_, rfl, by simp [c, h1], ?_⟩
      simp only [c, if_true, eback, alloc.vec.Vec.set_val_eq, List.map_set, h2]
      refine List.ext_getElem (by simp) fun j _ hj => ?_
      have hj : j < (keysOf A).length := by simpa using hj
      rw [List.getElem_set, List.getElem_map, List.getElem_map, List.filter_append, List.map_append]
      split <;> rename_i d
      · subst d; rw [h3, ← hv, e1]; simp [pairs]
      · have : New.of new ≠ (keysOf A)[j] := fun z => d ((List.Nodup.getElem_inj_iff k1).1 (h3.trans z))
        simp [this]
    · obtain ⟨e2, e3, h3⟩ := h3
      have : t.val < parts1.val.length := by simp [e3]; omega
      step as ⟨v, back, ev, eback⟩
      have hv : v.val = [] := by simp [ev, e3, h3, ← lp]
      step as ⟨v1, e1⟩
      refine ⟨_, rfl, by simp [c, h1, e2], ?_⟩
      have no : A.filter (·.1 = New.of new) = [] := List.filter_eq_nil_iff.2 fun y m z => c (by simp at z; exact z ▸ k3 y m)
      simp only [c, if_false, eback, alloc.vec.Vec.set_val_eq, e3, h3, ← lp, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero,
        List.map_append, h2, List.filter_append, no, List.map]
      congr 1
      · refine List.map_congr_left fun k m => ?_
        have : New.of new ≠ k := fun z => c (z ▸ m)
        simp [this]
      · simp [e1, hv, pairs]
  · rintro it it' ⟨keys, parts⟩ e h
    simp only [layout.file_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [partsOf, Lot.of, hk, f] using h⟩
@[step] theorem nonce_pools_spec (h64 : Words64) (hp : (Profile.of p).Valid) (sorts : Slice layout.Sort) (hs : SmallLots (sorts.val.map .of))
    (hn : ∀ x ∈ sorts.val.map Lot.of, x.kind ≠ .Low → x.first + x.count ≤ ((Order.of o).news x.kind).length) :
    layout.nonce_pools p o sorts ⦃ a b =>
      (a.val.map Pool.of, b.val.map (pairs ·.val)) = noncePools (.of p) (.of o) (sorts.val.map .of) ∧ a.val.length ≤ 192 ⦄ := by
  have := usize_big
  have h3 : sorts.val.length ≤ 3 := by simpa using hs.1
  let all (k : ℕ) := ((sorts.val.map Lot.of).zipIdx.take k).flatMap (partsOf (.of o))
  have first : layout.nonce_pools_loop0 ⟨0#usize, sorts.len⟩ o sorts (.new _) (.new _) ⦃ keys parts =>
      Filed (all sorts.val.length) keys parts ∧ (all sorts.val.length).length ≤ sorts.val.length * 64 ⦄ := by
    unfold layout.nonce_pools_loop0
    refine index_loop (fun x => layout.nonce_pools_loop0.body o sorts x.1 x.2.1 x.2.2)
      (fun k x => Filed (all k) x.1 x.2 ∧ (all k).length ≤ k * 64) _ 0#usize _ _ (by simp) (by simp [Filed, all, keysOf]) ?_ ?_
    · rintro g it it' ⟨keys, parts⟩ hi e ⟨h1, h2⟩
      have hi' : g.val < sorts.val.length := by simpa using hi
      have ea : all (g.val + 1) = all g.val ++ partsOf (.of o) (.of sorts.val[g.val], g.val) := by
        simp only [all]; rw [List.take_add_one, List.flatMap_append]; simp [hi']
      have hx := hs.2 _ (List.mem_map_of_mem (List.getElem_mem hi'))
      simp only [layout.nonce_pools_loop0.body, e, bind_tc_ok]
      step as ⟨x, ex⟩
      have ne : core.cmp.PartialEq.ne.trait_default profile.Kind.Insts.CoreCmpPartialEqKind x.kind .Low = ok (decide (x.kind ≠ .Low)) := by
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, kind_eq]
      simp only [ne, bind_tc_ok, decide_eq_true_eq]
      rw [← ex] at hx ea
      by_cases c : x.kind = .Low
      · have : partsOf (.of o) (.of x, g.val) = [] := by simp [partsOf, Lot.of, c]
        rw [if_neg (not_not.2 c), spec_ok]
        exact ⟨_, rfl, by rwa [ea, this, List.append_nil], by rw [ea, this, List.append_nil]; omega⟩
      · rw [if_pos c]
        step as ⟨x', ex'⟩
        obtain rfl : x' = x := ex'.trans ex.symm
        step with file_spec x' g keys parts _ h1 (by omega) c (hn _ (List.mem_map_of_mem (ex ▸ List.getElem_mem hi')) c)
          (by have := hx.2; simp only [Lot.of] at this; omega) as ⟨k', p', hf⟩
        refine ⟨_, rfl, ea ▸ hf, ?_⟩
        have := hx.2
        simp only [ea, List.length_append, partsOf, Lot.of, c, if_false, List.length_map, List.length_range] at this ⊢; omega
    · rintro it it' ⟨keys, parts⟩ e h
      simp only [layout.nonce_pools_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa using h⟩
  unfold layout.nonce_pools
  step as ⟨b, hb⟩
  step with first as ⟨keys, parts, hf, hl⟩
  obtain ⟨A, hA⟩ : ∃ A, all sorts.val.length = A := ⟨_, rfl⟩
  replace hf : Filed A keys parts := by rw [← hA]; exact hf
  replace hl : A.length ≤ sorts.val.length * 64 := by rw [← hA]; exact hl
  have hA' : (sorts.val.map Lot.of).zipIdx.flatMap (partsOf (.of o)) = A := by rw [← hA]; simp only [all]; rw [List.take_of_length_le (by simp)]
  have lk : keys.val.length ≤ A.length := by simpa [← hf.1] using keysOf_length A
  have lp : parts.val.length = keys.val.length := by simpa [← hf.1] using congrArg List.length hf.2
  let g (k : New) : Pool := ⟨longLines (placesOf (sorts.val.map .of) ((A.filter (·.1 = k)).map (·.2))), k.slot,
    if 0 < (Profile.of p).leaders then some k.turn else none⟩
  have second : layout.nonce_pools_loop1 ⟨0#usize, keys.len⟩ sorts keys parts (.new _) b ⦃ out => out.val.map Pool.of = (keysOf A).map g ⦄ := by
    unfold layout.nonce_pools_loop1
    refine index_loop (fun x => layout.nonce_pools_loop1.body sorts keys parts x.1 x.2.1 x.2.2)
      (fun k x => x.2 = b ∧ x.1.val.map Pool.of = ((keysOf A).take k).map g) _ 0#usize _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨out, _⟩ hi e ⟨rfl, h2⟩
      have hi' : i.val < keys.val.length := by simpa using hi
      have hk : i.val < (keysOf A).length := by simpa [← hf.1] using hi'
      have lo : out.val.length ≤ i.val := by have := congrArg List.length h2; simp at this; omega
      simp only [layout.nonce_pools_loop1.body, e, bind_tc_ok]
      step as ⟨v, ev⟩
      have hv : pairs v.val = (A.filter (·.1 = (keysOf A)[i.val])).map (·.2) := by
        have := congrArg (·[i.val]?) hf.2
        simpa [hk, show i.val < parts.val.length by omega, ← ev] using this
      have lv : v.val.length ≤ A.length := by
        have := congrArg List.length hv
        have := List.length_filter_le (fun x => decide (x.1 = (keysOf A)[i.val])) A
        simp [pairs] at *; omega
      have hm : ∀ x ∈ v.val, x.1.val < sorts.val.length := fun x m => by
        have : (x.1.val, x.2.val) ∈ pairs v.val := List.mem_map_of_mem m
        rw [hv] at this
        generalize (keysOf A)[i.val] = k at this
        rw [← hA'] at this
        simp only [List.mem_map, List.mem_filter, List.mem_flatMap] at this
        obtain ⟨y, ⟨⟨z, hz, hy⟩, -⟩, e⟩ := this
        have := (List.mem_zipIdx' hz).1
        simp only [partsOf] at hy
        split at hy <;> simp only [List.not_mem_nil, List.mem_map] at hy
        obtain ⟨a, -, rfl⟩ := hy
        simp only [Prod.mk.injEq, List.length_map] at e this; omega
      step with places_of_spec sorts v.deref (by simp; omega) (by simpa using hm) as ⟨n, en, hn⟩
      step with long_lines_spec h64 n (by simp only [lanes, deref_val] at *; omega) as ⟨l, el⟩
      step as ⟨k, ek⟩
      have hk' : New.of k = (keysOf A)[i.val] := by simp [← hf.1, ek]
      rw [deref_val, hv] at en
      simp only at h2 hb
      split <;> rename_i c <;> step as ⟨out', eo⟩ <;> refine ⟨_, rfl, by simp [c], ?_⟩ <;>
        rw [List.take_add_one, List.map_append, ← h2, List.getElem?_eq_getElem hk] <;>
        simp [eo, g, Pool.of, el, en, ← hk', ← hb, c, New.of]
    · rintro it it' ⟨out, _⟩ e ⟨-, h⟩
      simp only [layout.nonce_pools_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rw [h, List.take_of_length_le (by simp [← hf.1])]⟩
  step with second as ⟨out, eo⟩
  refine ⟨?_, by have := congrArg List.length eo; simp [← hf.1] at this; omega⟩
  rw [eo, hf.2]
  subst hA'
  rfl
/-- The counts by slot and size, each at most k. -/
def Counted (slots k : ℕ) (c : List (Array Usize 3#usize)) : Prop := c.length = slots ∧ ∀ a ∈ c, ∀ x ∈ a.val, x.val ≤ k
abbrev countsOf (c : List (Array Usize 3#usize)) : List (List ℕ) := c.map (nats ·.val)
theorem numbered_spec (h64 : Words64) (hp : (Profile.of p).Valid) (ho : (Order.of o).Small) (x : layout.Sort) (bits : Usize)
    (counts : Slice (Array Usize 3#usize)) (k : ℕ) (hk : k < 2 ^ 31) (hc : 0 < x.count.val) (hf : x.first.val + x.count.val ≤ 64)
    (hb : 4 ≤ bits.val ∧ bits.val ≤ 6) (h : Counted p.slots.val k counts.val) : layout.numbered p o x bits counts ⦃ l c =>
      (nats l.val, countsOf c.val) = numbered (.of p) (.of o) (.of x) bits.val (countsOf counts.val) ∧
        Counted p.slots.val (k + 64 * 26) c.val ⦄ := by
  have := usize_big
  unfold layout.numbered layout.numbered_loop
  step as ⟨n, en⟩
  have hn : n.val ≤ 26 * 64 := en ▸ Nat.mul_le_mul (shape_le x.kind).2.1 (show x.count.val ≤ 64 by omega)
  let g (y : List ℕ × List (List ℕ)) (lane : ℕ) : List ℕ × List (List ℕ) :=
    let r := (Lot.of x).shortSlot (.of p) (.of o) lane
    (y.1 ++ [(y.2[r]!)[bits.val - 4]!], y.2.modify r (·.modify (bits.val - 4) (· + 1)))
  refine index_loop (fun y => layout.numbered_loop.body p o x bits y.1 y.2.1 y.2.2) (fun j y => y.2.val.length = j ∧
    Counted p.slots.val (k + j) y.1.val ∧ (nats y.2.val, countsOf y.1.val) = (List.range j).foldl g ([], countsOf counts.val)) _ 0#usize n _
    (by simp) ⟨rfl, by simpa using h, by simp [nats]⟩ ?_ ?_
  · rintro i it it' ⟨c, out⟩ hi e ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have := h2.1
    simp only [layout.numbered_loop.body, e, bind_tc_ok]
    step with lot_slot_spec h64 hp ho x i hc (by omega) (by simp only [lanes]; omega) as ⟨r, er, hr⟩
    step as ⟨b, eb⟩
    step as ⟨a, ea⟩
    step as ⟨v, ev⟩
    step as ⟨out', eo⟩
    step as ⟨b', eb'⟩
    obtain rfl : b' = b := by scalar_tac
    step as ⟨a', ea'⟩
    obtain rfl : a' = a := ea'.trans ea.symm
    step as ⟨v', ev'⟩
    obtain rfl : v' = v := ev'.trans ev.symm
    have ha := h2.2 a' (ea ▸ List.getElem_mem (by omega))
    have := ha v' (ev ▸ List.getElem_mem (by simp; omega))
    step as ⟨w, ew⟩
    step as ⟨a2, back, e2, eback⟩
    obtain rfl : a2 = a' := e2.trans ea.symm
    step as ⟨a3, e3⟩
    have hr' : r.val < c.val.length := by omega
    have hb' : b'.val < a2.val.length := by simp; omega
    have hrow : (countsOf c.val)[r.val]! = nats a2.val := by simp [countsOf, hr', ea]
    refine ⟨_, rfl, by simp [eo, h1], ⟨by simp [eback, h2.1], fun z m y m' => ?_⟩, ?_⟩
    · simp only [eback, Slice.set_val_eq] at m
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      · have := h2.2 z m y m'; omega
      · simp only [e3, Array.set_val_eq] at m'
        rcases List.mem_or_eq_of_mem_set m' with m' | rfl
        · have := ha y m'; omega
        · omega
    · rw [List.range_succ, List.foldl_append, ← h3]
      simp only [List.foldl, g, ← er, ← eb, hrow]
      rw [modify_set _ _ _ (by simpa using hr'), ← getElem!_pos (countsOf c.val) _ (by simpa using hr'), hrow,
        modify_set _ _ _ (by simpa using hb')]
      simp [eo, eback, e3, nats, countsOf, List.map_set, ew, ev, List.getElem?_eq_getElem hb']
  · rintro it it' ⟨c, out⟩ e ⟨-, h2, h3⟩
    simp only [layout.numbered_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h3, en]; rfl, h2.1, fun a m x m' => (h2.2 a m x m').trans (by omega)⟩
@[step] theorem number_all_spec (h64 : Words64) (hp : (Profile.of p).Valid) (ho : (Order.of o).Small) (sorts : Slice layout.Sort)
    (counts : Slice (Array Usize 3#usize)) (k : ℕ) (hk : k < 2 ^ 30) (hs : SmallLots (sorts.val.map .of))
    (hd : ∀ x ∈ sorts.val.map Lot.of, x.digits.length = 2 ∧ ∀ d ∈ x.digits, 4 ≤ d.bits ∧ d.bits ≤ 6)
    (hc : Counted p.slots.val k counts.val) : layout.number_all p o sorts counts ⦃ s c =>
      (s.val.map Lot.of, countsOf c.val) = numberAll (.of p) (.of o) (sorts.val.map .of) (countsOf counts.val) ∧
        Counted p.slots.val (k + 6 * (64 * 26)) c.val ⦄ := by
  have := usize_big
  have h3 : sorts.val.length ≤ 3 := by simpa using hs.1
  unfold layout.number_all layout.number_all_loop
  step as ⟨n, en⟩
  have en : n.val = 2 * sorts.val.length := by simpa using en
  let g (y : List Lot × List (List ℕ)) (i : ℕ) : List Lot × List (List ℕ) :=
    let z := numbered (.of p) (.of o) y.1[i / 2]! y.1[i / 2]!.digits[i % 2]!.bits y.2
    (y.1.modify (i / 2) fun x => { x with digits := x.digits.modify (i % 2) ({ · with place := z.1 }) }, z.2)
  refine index_loop (fun x => layout.number_all_loop.body p o x.1 x.2.1 x.2.2) (fun j x => x.1.val.length = sorts.val.length ∧
    (∀ y ∈ x.1.val.map Lot.of, (0 < y.count ∧ y.first + y.count ≤ 64) ∧ y.digits.length = 2 ∧ ∀ d ∈ y.digits, 4 ≤ d.bits ∧ d.bits ≤ 6) ∧
    Counted p.slots.val (k + j * (64 * 26)) x.2.val ∧
    (x.1.val.map Lot.of, countsOf x.2.val) = (List.range j).foldl g (sorts.val.map .of, countsOf counts.val)) _ 0#usize n _ (by simp)
    ⟨rfl, fun y m => ⟨hs.2 y m, hd y m⟩, by simpa using hc, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, c⟩ hi e ⟨h1, h2, h4, h5⟩
    simp only at h1 h2 h4 h5
    simp only [layout.number_all_loop.body, e, bind_tc_ok]
    have hi2 : i.val / 2 < s.val.length := by omega
    step as ⟨a, ea⟩
    step as ⟨x, ex⟩
    step as ⟨a', ea'⟩
    step as ⟨x', ex'⟩
    obtain rfl : x' = x := by rw [ex, ex']; congr 1; omega
    have hx := h2 (.of x') (List.mem_map_of_mem (ex ▸ List.getElem_mem (by omega)))
    have hl : x'.digits.val.length = 2 := by simpa [Lot.of] using hx.2.1
    step as ⟨b, eb⟩
    step as ⟨d, ed⟩
    have hd' := hx.2.2 (.of d) (List.mem_map_of_mem (ed ▸ List.getElem_mem (by omega)))
    step with numbered_spec h64 hp ho x' d.bits c _ (by omega) hx.1.1 hx.1.2 hd' h4 as ⟨pl, c', e1, h6⟩
    step as ⟨a'', ea''⟩
    step as ⟨y, back, ey, eback⟩
    obtain rfl : y = x' := by rw [ex, ey]; congr 1; omega
    step as ⟨b', eb'⟩
    step as ⟨d', back', ed', eback'⟩
    obtain rfl : d' = d := by rw [ed, ed']; congr 1; omega
    have hy : (s.val.map Lot.of)[i.val / 2]! = .of y := by simp [hi2, ex, ea]
    have hb : (Lot.of y).digits[i.val % 2]! = .of d' := by simp [Lot.of, show i.val % 2 < y.digits.val.length by omega, ed, eb]
    have hm : (back { y with digits := back' { d' with «at» := pl } }).val.map Lot.of = (s.val.map Lot.of).modify (i.val / 2) fun x =>
        { x with digits := x.digits.modify (i.val % 2) ({ · with place := nats pl.val }) } := by
      rw [modify_set _ _ _ (by simpa using hi2), ← getElem!_pos (s.val.map Lot.of) _ (by simpa using hi2), hy,
        modify_set _ _ _ (by rw [hx.2.1]; omega), ← getElem!_pos (Lot.of y).digits _ (by rw [hx.2.1]; omega), hb]
      simp [eback, eback', List.map_set, Lot.of, Digits.of, ea'', eb']
    refine ⟨_, rfl, by simp [eback, h1], ?_, by rw [Nat.add_mul, ← Nat.add_assoc]; simpa using h6, ?_⟩
    · rw [hm, modify_set _ _ _ (by simpa using hi2), ← getElem!_pos (s.val.map Lot.of) _ (by simpa using hi2), hy]
      intro z m
      rw [← and_assoc]
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      · exact h2 z m
      · refine ⟨hx.1, by simpa using hx.2.1, fun t m => ?_⟩
        simp only at m
        rw [modify_set _ _ _ (by rw [hx.2.1]; omega)] at m
        rcases List.mem_or_eq_of_mem_set m with m | rfl
        · exact hx.2.2 t m
        · exact hx.2.2 (Lot.of y).digits[i.val % 2] (List.getElem_mem _)
    · rw [List.range_succ, List.foldl_append, ← h5, hm]
      simp only [List.foldl, g, hy, hb]
      rw [show (Digits.of d').bits = d'.bits.val from rfl, ← e1]
  · rintro it it' ⟨s, c⟩ e ⟨-, -, h4, h5⟩
    simp only [layout.number_all_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, by rw [h5, en]; simp [numberAll, g], h4.1, fun a m x m' => (h4.2 a m x m').trans (by omega)⟩

end Refine.Yedoma.Pure
