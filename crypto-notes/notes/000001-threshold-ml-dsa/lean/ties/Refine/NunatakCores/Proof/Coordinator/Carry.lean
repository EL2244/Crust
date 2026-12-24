import Refine.NunatakCores.Proof.Coordinator.Lists
import Refine.NunatakCores.Proof.Items
/-! # The order of a request, and what it reads from memory -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

namespace Carry
theorem digest_inj : Function.Injective fun a : Array U8 64#usize => bytes a.val :=
  fun _ _ e => Aeneas.Std.Array.ext _ _ (bytes_injective e)
theorem firsts_concat {α : Type} (l : List α) (x : α) : firsts (l ++ [x]) = if x ∈ firsts l then firsts l else firsts l ++ [x] := by
  have e : firsts (l ++ [x]) = _ := List.foldl_concat ..
  rw [e]
  by_cases c : x ∈ firsts l
  · rw [if_pos c]; exact if_pos c
  · rw [if_neg c]; exact if_neg c
theorem firsts_facts {α : Type} (l : List α) : (firsts l).Nodup ∧ ∀ x ∈ firsts l, x ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [firsts]
  | append_singleton l y ih =>
    rw [firsts_concat]
    split
    · exact ⟨ih.1, fun x hx => List.mem_append_left _ (ih.2 x hx)⟩
    · refine ⟨List.nodup_append.2 ⟨ih.1, List.nodup_singleton _, ?_⟩, fun x hx => ?_⟩
      · intro a ha b hb e
        rw [List.mem_singleton.1 hb] at e
        subst e; contradiction
      · rcases List.mem_append.1 hx with h | h
        exacts [List.mem_append_left _ (ih.2 x h), List.mem_append_right _ h]

theorem fold_facts (l : List Known) (s : List Known × List Bytes × List (Option Ident)) :
    (l.foldl carryOne s).1.length = s.1.length + l.length ∧
    (∀ h ∈ (l.foldl carryOne s).1, h ∈ s.1 ∨ ∃ h' ∈ l, h.part = h'.part) ∧
    (l.foldl carryOne s).2.2.length = s.2.2.length ∧ (∀ g ∈ s.2.1, g ∈ (l.foldl carryOne s).2.1) ∧
    (s.2.1.length ≤ 255 → (l.foldl carryOne s).2.1.length ≤ 255) ∧
    ∀ x, some x ∈ (l.foldl carryOne s).2.2 → some x ∈ s.2.2 ∨ x.1 ∈ (l.foldl carryOne s).2.1 := by
  induction l generalizing s with
  | nil => exact ⟨rfl, fun _ m => .inl m, rfl, fun _ m => m, id, fun _ m => .inl m⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (carryOne s a)
    have one : (carryOne s a).1.length = s.1.length + 1 ∧ (∀ h ∈ (carryOne s a).1, h ∈ s.1 ∨ h.part = a.part) ∧
        (carryOne s a).2.2.length = s.2.2.length ∧ (∀ g ∈ s.2.1, g ∈ (carryOne s a).2.1) ∧
        (s.2.1.length ≤ 255 → (carryOne s a).2.1.length ≤ 255) ∧
        ∀ x, some x ∈ (carryOne s a).2.2 → some x ∈ s.2.2 ∨ x.1 ∈ (carryOne s a).2.1 := by
      unfold carryOne
      split
      · rename_i c
        refine ⟨by simp, fun h hh => ?_, by simp, fun g hg => ?_, fun hb => ?_, fun x hx => ?_⟩
        · rcases List.mem_append.1 hh with m | m
          · exact .inl m
          · rw [List.mem_singleton.1 m]; exact .inr rfl
        · dsimp only; split
          exacts [hg, List.mem_append_left _ hg]
        · dsimp only; split
          · exact hb
          · rename_i n
            have := c.2.2.resolve_left n
            simp; omega
        · rcases List.mem_or_eq_of_mem_set hx with m | m
          · exact .inl m
          · obtain rfl := Option.some.inj m
            dsimp only; split
            exacts [.inr ‹_›, .inr (by simp)]
      · refine ⟨by simp, fun h hh => ?_, rfl, fun g hg => hg, id, fun x hx => .inl hx⟩
        rcases List.mem_append.1 hh with m | m
        · exact .inl m
        · rw [List.mem_singleton.1 m]; exact .inr rfl
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := one
    rw [List.foldl_cons]
    refine ⟨by rw [h1, o1, List.length_cons]; omega, fun h hh => ?_, h3.trans o3, fun g hg => h4 g (o4 g hg), fun hb => h5 (o5 hb), fun x hx => ?_⟩
    · rcases h2 h hh with m | ⟨h', m, e⟩
      · rcases o2 h m with m | e
        exacts [.inl m, .inr ⟨a, List.mem_cons_self, e⟩]
      · exact .inr ⟨h', List.mem_cons_of_mem _ m, e⟩
    · rcases h6 x hx with m | m
      · rcases o6 x m with m | m
        exacts [.inl m, .inr (h4 _ m)]
      · exact .inr m

theorem facts (parts : ℕ) (l : List Known) (n : ℕ) :
    (carry parts l n).1.length = l.length ∧ (∀ h ∈ (carry parts l n).1, ∃ h' ∈ l, h.part = h'.part) ∧
    (carry parts l n).2.2.length = n ∧ (∀ a ∈ (carry parts l n).2.2, a.length = parts) ∧
    (carry parts l n).2.1.length ≤ 255 ∧ ∀ a ∈ (carry parts l n).2.2, ∀ x, some x ∈ a → x.1 ∈ (carry parts l n).2.1 := by
  induction n with
  | zero => exact ⟨rfl, fun h hh => ⟨h, hh, rfl⟩, rfl, by simp [carry], by simp [carry], by simp [carry]⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fold_facts (carry parts l n).1 ([], (carry parts l n).2.1, List.replicate parts none)
    simp only [carry]
    refine ⟨by rw [h1, i1]; simp, fun h hh => ?_, by simp [i3], fun a ha => ?_, h5 i5, fun a ha x hx => ?_⟩
    · rcases h2 h hh with m | ⟨h', m, e⟩
      · simp at m
      · obtain ⟨h'', m', e'⟩ := i2 h' m
        exact ⟨h'', m', e.trans e'⟩
    · rcases List.mem_append.1 ha with m | m
      · exact i4 a m
      · rw [List.mem_singleton.1 m, h3]; simp
    · rcases List.mem_append.1 ha with m | m
      · exact h4 _ (i6 a m x hx)
      · rw [List.mem_singleton.1 m] at hx
        exact (h6 x hx).resolve_left (by simp)
end Carry

theorem carry_facts (parts : ℕ) (l : List Known) (n : ℕ) :
    (carry parts l n).1.length = l.length ∧ (∀ h ∈ (carry parts l n).1, ∃ h' ∈ l, h.part = h'.part) ∧
    (carry parts l n).2.2.length = n ∧ (∀ a ∈ (carry parts l n).2.2, a.length = parts) ∧
    (firsts (((carry parts l n).2.2.flatten.reduceOption).map (·.1))).length ≤ 255 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Carry.facts parts l n
  refine ⟨h1, h2, h3, h4, le_trans (List.Subperm.length_le ((Carry.firsts_facts _).1.subperm fun g hg => ?_)) h5⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((Carry.firsts_facts _).2 g hg)
  obtain ⟨a, ha, m⟩ := List.mem_flatten.1 (List.reduceOption_mem_iff.1 hx)
  exact h6 a ha x m

namespace Carry
theorem free_eq (s : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq s .Free = ok (decide (stand s = .free)) := by
  cases s <;> simp [pool.State.Insts.CoreCmpPartialEqState.eq, stand, read_discriminant, pool.State.read_discriminant]

@[step] theorem lists_spec (B : Slice (Array U8 64#usize)) (g : Array U8 64#usize) :
    coordinator.lists B g ⦃ r => (r = true ↔ bytes g.val ∈ B.val.map (bytes ·.val)) ⦄ := by
  unfold coordinator.lists coordinator.lists_loop
  refine index_loop _ (fun k (x : Bool) => (x = true ↔ g ∈ B.val.take k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h1
    have hi' : i.val < B.val.length := by simpa using hi
    simp only [coordinator.lists_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    simp only [array_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi', ← ha]
    simp only [Bool.or_eq_true, h1, decide_eq_true_eq, Option.toList_some, List.mem_append, List.mem_singleton]
    exact or_congr_right eq_comm
  · rintro it it' x e h1
    simp only [coordinator.lists_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨x, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp), List.mem_map_of_injective digest_inj]

theorem carry_spec (l : Slice coordinator.Known) (B : alloc.vec.Vec (Array U8 64#usize)) (parts : Usize)
    (h : ∀ x ∈ l.val, x.part.val < parts.val) :
    coordinator.carry l B parts ⦃ r l' B' =>
      (l'.val.map known, B'.val.map (bytes ·.val), r.val.map (·.map nameId)) =
        (l.val.map known).foldl carryOne ([], B.val.map (bytes ·.val), List.replicate parts.val none) ⦄ := by
  unfold coordinator.carry coordinator.carry_loop
  step as ⟨names, hn⟩
  · simp [core.option.Option.Insts.CoreCloneClone.clone]
  refine index_loop _ (fun k (x : Slice coordinator.Known × alloc.vec.Vec (Array U8 64#usize) × alloc.vec.Vec (Option items.Name)) =>
    x.1.val.length = l.val.length ∧ x.1.val.drop k = l.val.drop k ∧ x.2.2.val.length = parts.val ∧
    ((x.1.val.take k).map known, x.2.1.val.map (bytes ·.val), x.2.2.val.map (·.map nameId)) =
      ((l.val.take k).map known).foldl carryOne ([], B.val.map (bytes ·.val), List.replicate parts.val none)) _ _ _ _ (by simp)
      ⟨rfl, rfl, by simp [hn], by simp [hn]⟩ ?_ ?_
  · rintro i it it' ⟨x, b, n⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi' : i.val < l.val.length := by simpa using hi
    have hx : x.val[i.val]'(by omega) = l.val[i.val] := by
      have := congrArg (·[0]?) h2
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hp := h _ (List.getElem_mem hi')
    have hd : x.val.drop (i.val + 1) = l.val.drop (i.val + 1) := by rw [← List.drop_drop, ← List.drop_drop, h2]
    have step1 : ((l.val.take (i.val + 1)).map known).foldl carryOne ([], B.val.map (bytes ·.val), List.replicate parts.val none) =
        carryOne ((x.val.take i.val).map known, b.val.map (bytes ·.val), n.val.map (·.map nameId)) (known l.val[i.val]) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append, List.foldl_append, ← h4]; rfl
    have keep : (x.val.take (i.val + 1)).map known = (x.val.take i.val).map known ++ [known l.val[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hx]; simp
    have lock : ((x.val.set i.val { l.val[i.val] with state := .Locked }).take (i.val + 1)).map known =
        (x.val.take i.val).map known ++ [{ known l.val[i.val] with state := .locked }] := by
      rw [List.take_add_one, List.getElem?_set_self (by omega), List.take_set_of_le le_rfl]; simp [known, stand]
    have ld : (x.val.set i.val { l.val[i.val] with state := .Locked }).drop (i.val + 1) = l.val.drop (i.val + 1) := by
      rw [List.drop_set_of_lt (by omega), hd]
    have nn : (n.val.map (·.map nameId))[(known l.val[i.val]).part]! = none ↔ n.val[l.val[i.val].part.val]'(by omega) = none := by
      rw [getElem!_pos _ _ (by simp [known]; omega)]; simp [known]
    simp only [coordinator.carry_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    rw [hx] at hk hk1 hk2
    subst hk hk1 hk2
    simp only [free_eq, bind_tc_ok]
    step as ⟨ls, hls⟩
    rw [deref_val] at hls
    rw [step1]
    split
    · rename_i cf
      have cf : (known l.val[i.val]).state = .free := by simpa [known] using cf
      step as ⟨o1, ho1⟩
      split
      · rename_i cn
        have cn : (n.val.map (·.map nameId))[(known l.val[i.val]).part]! = none := by
          rw [nn, ← ho1]; simpa using cn
        split
        · rename_i cl
          have cl : (known l.val[i.val]).id.1 ∈ b.val.map (bytes ·.val) := hls.1 cl
          step as ⟨_, back, _, hb⟩
          step as ⟨k3, back1, hk3, hb1⟩
          refine ⟨_, rfl, by simp [hb1, h1], ?_, by simp [hb, h3], ?_⟩
          · simp only [hb1, Slice.set_val_eq, hk3, hx]; exact ld
          · simp only [hb1, hb, Slice.set_val_eq, alloc.vec.Vec.set_val_eq, hk3, hx, lock]
            rw [carryOne, if_pos ⟨cf, cn, .inl cl⟩, if_pos cl]
            simp [known, List.map_set]
        · rename_i cl
          have cl : ¬ (known l.val[i.val]).id.1 ∈ b.val.map (bytes ·.val) := fun m => cl (hls.2 m)
          split
          · rename_i c5
            have c5 : b.val.length < 255 := by scalar_tac
            step as ⟨b1, hb1'⟩
            step as ⟨_, back, _, hb⟩
            step as ⟨k3, back1, hk3, hb1⟩
            refine ⟨_, rfl, by simp [hb1, h1], ?_, by simp [hb, h3], ?_⟩
            · simp only [hb1, Slice.set_val_eq, hk3, hx]; exact ld
            · simp only [hb1, hb, Slice.set_val_eq, alloc.vec.Vec.set_val_eq, hk3, hx, lock, hb1']
              rw [carryOne, if_pos ⟨cf, cn, .inr (by simpa using c5)⟩, if_neg cl]
              simp [known, nameId, List.map_set]
          · rename_i c5
            have c5 : ¬ b.val.length < 255 := by scalar_tac
            refine (spec_ok _).2 ⟨_, rfl, h1, hd, h3, ?_⟩
            rw [carryOne, if_neg (fun c => c.2.2.elim cl (by simpa using c5)), keep]
      · rename_i cn
        refine (spec_ok _).2 ⟨_, rfl, h1, hd, h3, ?_⟩
        rw [carryOne, if_neg (fun c => cn (by rw [ho1, nn.1 c.2.1]; rfl)), keep]
    · rename_i cf
      refine (spec_ok _).2 ⟨_, rfl, h1, hd, h3, ?_⟩
      rw [carryOne, if_neg (fun c => cf (by simpa [known] using c.1)), keep]
  · rintro it it' ⟨x, b, n⟩ e ⟨h1, h2, h3, h4⟩
    simp only [coordinator.carry_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at h1 h4 ⊢
    rwa [List.take_of_length_le (by simp [h1]), List.take_of_length_le (by simp)] at h4
end Carry

@[step] theorem carried_spec (l : Slice coordinator.Known) (n parts : Usize) (hn : n.val ≤ 64) (_hp : parts.val ≤ 7)
    (h : ∀ x ∈ l.val, x.part.val < parts.val) :
    coordinator.carried l n parts ⦃ r l' => r.val.map (fun a => a.val.map (·.map nameId)) = (carry parts.val (l.val.map known) n.val).2.2 ∧
      l'.val.map known = (carry parts.val (l.val.map known) n.val).1 ⦄ := by
  unfold coordinator.carried coordinator.carried_loop
  refine index_loop _ (fun k (x : Slice coordinator.Known × alloc.vec.Vec (alloc.vec.Vec (Option items.Name)) × alloc.vec.Vec (Array U8 64#usize)) =>
    (x.1.val.map known, x.2.2.val.map (bytes ·.val), x.2.1.val.map fun a => a.val.map (·.map nameId)) = carry parts.val (l.val.map known) k)
      _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' ⟨x, o, b⟩ hi e h1
    dsimp only at h1
    obtain ⟨-, f2, f3, -⟩ := carry_facts parts.val (l.val.map known) i.val
    rw [← h1] at f2 f3
    have hl : o.val.length = i.val := by simpa using f3
    have hx : ∀ y ∈ x.val, y.part.val < parts.val := fun y hy => by
      obtain ⟨h', m, e⟩ := f2 (known y) (List.mem_map_of_mem hy)
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
      exact (show y.part.val = z.part.val from e) ▸ h z mz
    simp only [coordinator.carried_loop.body, e, bind_tc_ok]
    step with Carry.carry_spec x b parts hx as ⟨v, x', b', hv⟩
    have := @usize_big
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    simp only [carry, ← h1, ← hv, ho', List.map_append, List.map_cons, List.map_nil]
  · rintro it it' ⟨x, o, b⟩ e h1
    simp only [coordinator.carried_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at h1 ⊢
    rw [← h1]; exact ⟨rfl, rfl⟩

@[step] theorem digests_spec (salts : Slice (alloc.vec.Vec U8)) (h : ∀ s ∈ salts.val, s.val.length = 64) :
    coordinator.digests salts ⦃ r => r.val.map (bytes ·.val) = strings salts.val ⦄ := by
  unfold coordinator.digests coordinator.digests_loop
  step as ⟨out, ho⟩
  · exact array_clone _
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array U8 64#usize)) => x.val.length = salts.val.length ∧
    (x.val.take k).map (bytes ·.val) = strings (salts.val.take k)) _ _ _ _ (by simp) ⟨by simp [ho], by simp [strings]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi' : i.val < salts.val.length := by simpa using hi
    simp only [coordinator.digests_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step as ⟨s, back1, hs, hb1⟩
    step as ⟨v, hv⟩
    have hl : v.val.length = 64 := hv ▸ h _ (List.getElem_mem hi')
    have hl' : s.val.length = (alloc.vec.Vec.deref v).val.length := by simp [hs, hl]
    step as ⟨s2, hs2⟩
    refine ⟨_, rfl, by simp [hb, h1], ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    rw [List.take_add_one, List.getElem?_set_self (by omega), List.take_set_of_le le_rfl, List.map_append, h2, List.take_add_one,
      List.getElem?_eq_getElem hi', ← hv]
    simp [strings, hb1, hs2, hl]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [coordinator.digests_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [h1]), List.take_of_length_le (by simp)] at h2

namespace Carry
/-- The name of the batch g after some carried items, from the value r. -/
def ridAfter (L : List Known) (xs : List Ident) (g r : Bytes) : Bytes := (((xs.filter (·.1 = g)).filterMap (itemOf L)).getLast?.map (·.rid)).getD r
theorem ridAfter_concat (L : List Known) (xs : List Ident) (x : Ident) (g r : Bytes) : ridAfter L (xs ++ [x]) g r =
    match itemOf L x with
    | some h => if g = x.1 then h.rid else ridAfter L xs g r
    | none => ridAfter L xs g r := by
  unfold ridAfter
  rw [List.filter_append, List.filterMap_append]
  by_cases c : x.1 = g
  · cases e : itemOf L x <;> simp [c, e]
  · have c' : ¬ g = x.1 := fun e => c e.symm
    cases e : itemOf L x <;> simp [c, c']

theorem item_of (l : Slice coordinator.Known) (x : items.Name) (o : Option Usize)
    (h : o.map (·.val) = placeOf (l.val.map known) (nameId x)) (h' : ∀ i ∈ o, i.val < l.val.length) :
    itemOf (l.val.map known) (nameId x) = o.bind fun i => l.val[i.val]?.map known := by
  rw [itemOf, ← h]
  cases o <;> simp

theorem recall_spec (l : Slice coordinator.Known) (x : Option items.Name) (part : Usize) (B R : Slice (Array U8 64#usize))
    (g : alloc.vec.Vec (alloc.vec.Vec U8)) (xs : List Ident) (hg : g.val.length < Usize.max)
    (hR : R.val.map (bytes ·.val) = (B.val.map (bytes ·.val)).map fun b => ridAfter (l.val.map known) xs b b) :
    coordinator.recall l x part B R g ⦃ R' g' =>
      R'.val.map (bytes ·.val) = (B.val.map (bytes ·.val)).map (fun b => ridAfter (l.val.map known) (xs ++ (x.map nameId).toList) b b) ∧
      strings g'.val = strings g.val ++ if part.val = 0 then (((x.map nameId).bind (itemOf (l.val.map known))).map (·.g)).toList else [] ⦄ := by
  unfold coordinator.recall
  cases x with
  | none => simpa using hR
  | some x =>
    dsimp only
    step as ⟨o, ho, ho'⟩
    have hi := item_of l x o ho ho'
    cases o with
    | none =>
      simp only [Option.bind_none] at hi
      refine (spec_ok _).2 ⟨?_, by simp [hi]⟩
      simp only [hR, Option.map_some, Option.toList_some, ridAfter_concat, hi]
    | some i =>
      have hl := ho' i rfl
      simp only [Option.bind_some, List.getElem?_eq_getElem hl, Option.map_some] at hi
      have hlen : R.val.length = B.val.length := by simpa using congrArg List.length hR
      have loop : coordinator.recall_loop ⟨0#usize, B.len⟩ l B R x i ⦃ R' => R'.val.map (bytes ·.val) =
          (B.val.map (bytes ·.val)).map (fun b => ridAfter (l.val.map known) (xs ++ [nameId x]) b b) ⦄ := by
        unfold coordinator.recall_loop
        refine index_loop _ (fun k (y : Slice (Array U8 64#usize)) => y.val.length = B.val.length ∧
          ∀ j (hj : j < B.val.length), y.val[j]? = if j < k ∧ B.val[j] = x.batch then some l.val[i.val].rid else R.val[j]?) _ _ _ _
            (by simp) ⟨hlen, by simp⟩ ?_ ?_
        · rintro b it it' y hb e ⟨h1, h2⟩
          have hb' : b.val < B.val.length := by simpa using hb
          simp only [coordinator.recall_loop.body, e, bind_tc_ok]
          step as ⟨a, ha⟩
          simp only [array_eq, bind_tc_ok]
          split
          · rename_i c
            have c : B.val[b.val] = x.batch := by simpa [ha] using c
            step as ⟨k, hk⟩
            step as ⟨s, hs⟩
            refine ⟨_, rfl, by simp [hs, h1], fun j hj => ?_⟩
            rw [hs, Slice.set_val_eq]
            by_cases d : b.val = j
            · subst d
              rw [List.getElem?_set_self (by omega), if_pos ⟨by omega, c⟩, hk]
            · rw [List.getElem?_set_ne d, h2 j hj]
              simp only [show j < b.val + 1 ↔ j < b.val by omega]
          · rename_i c
            have c : ¬ B.val[b.val] = x.batch := by simpa [ha] using c
            refine (spec_ok _).2 ⟨_, rfl, h1, fun j hj => ?_⟩
            rw [h2 j hj]
            by_cases d : b.val = j
            · subst d; simp [c]
            · simp only [show j < b.val + 1 ↔ j < b.val by omega]
        · rintro it it' y e ⟨h1, h2⟩
          simp only [coordinator.recall_loop.body, e, bind_tc_ok]
          refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem? fun j => ?_⟩
          by_cases hj : j < B.val.length
          · have := congrArg (·[j]?) hR
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at this
            simp only [List.getElem?_map, h2 j hj, List.getElem?_eq_getElem hj, Option.map_some, ridAfter_concat, hi]
            by_cases c : B.val[j] = x.batch
            · rw [if_pos ⟨by simpa using hj, c⟩, if_pos (by rw [c]; rfl)]; rfl
            · rw [if_neg (fun d => c d.2), if_neg (fun d : bytes B.val[j].val = (nameId x).1 => c (digest_inj d)), this]
          · simp [h1, Nat.le_of_not_lt hj]
      dsimp only
      step with loop as ⟨R', hR'⟩
      split
      · rename_i c
        step as ⟨k, hk⟩
        simp only [vec_clone, bind_tc_ok]
        step as ⟨g', hg'⟩
        refine ⟨hR', ?_⟩
        simp [strings, hg', c, hi, hk, known]
      · rename_i c
        have c : ¬ part.val = 0 := by scalar_tac
        exact (spec_ok _).2 ⟨hR', by simp [c]⟩

abbrev parts (a : alloc.vec.Vec (Option items.Name)) : List (Option Ident) := a.val.map (·.map nameId)

theorem held_inner (l : Slice coordinator.Known) (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (B R : alloc.vec.Vec (Array U8 64#usize))
    (g : alloc.vec.Vec (alloc.vec.Vec U8)) (k n : Usize) (hk : k.val < v.val.length) (hn : n.val = v.val[k.val].val.length) (xs : List Ident)
    (hg : g.val.length + 1 < Usize.max)
    (hR : R.val.map (bytes ·.val) = (B.val.map (bytes ·.val)).map fun b => ridAfter (l.val.map known) xs b b) :
    coordinator.held_loop0_loop0 ⟨0#usize, n⟩ l v B g R k ⦃ g' R' =>
      R'.val.map (bytes ·.val) = (B.val.map (bytes ·.val)).map (fun b => ridAfter (l.val.map known) (xs ++ (parts v.val[k.val]).reduceOption) b b) ∧
      strings g'.val = strings g.val ++ (((parts v.val[k.val]).head?.join.bind (itemOf (l.val.map known))).map (·.g)).toList ⦄ := by
  unfold coordinator.held_loop0_loop0
  refine index_loop _ (fun i (y : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (Array U8 64#usize)) =>
    y.2.val.map (bytes ·.val) = (B.val.map (bytes ·.val)).map
      (fun b => ridAfter (l.val.map known) (xs ++ ((parts v.val[k.val]).take i).reduceOption) b b) ∧
    strings y.1.val = strings g.val ++ ((((parts v.val[k.val]).take i).head?.join.bind (itemOf (l.val.map known))).map (·.g)).toList)
      _ _ _ _ (by simp) ⟨by simpa using hR, by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, r⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [coordinator.held_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    have ht : (parts v.val[k.val]).take (i.val + 1) = (parts v.val[k.val]).take i.val ++ [x.map nameId] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp [hx, ha]
    have hy : y.val.length < Usize.max := by
      have := congrArg List.length h2
      have h3 := Option.length_toList_le (o := ((((parts v.val[k.val]).take i.val).head?.join.bind (itemOf (l.val.map known))).map (·.g)))
      simp only [strings, List.length_map, List.length_append] at this
      omega
    step with recall_spec l x i (alloc.vec.Vec.deref B) r.slice y _ hy (by rw [deref_val]; exact h1) as ⟨R', g', hR', hg'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [ht, List.reduceOption_append, ← List.append_assoc]
      rw [deref_val] at hR'
      have : [x.map nameId].reduceOption = (x.map nameId).toList := by cases x <;> rfl
      rw [this, ← hR']; rfl
    · dsimp only
      rw [hg', h2, ht]
      by_cases c : i.val = 0
      · simp [c]
      · have : (parts v.val[k.val]).take i.val ≠ [] := by
          rw [← List.length_pos_iff, List.length_take]; simp; omega
        rw [if_neg c, List.append_nil, List.head?_append_of_ne_nil _ this]
  · rintro it it' ⟨y, r⟩ e ⟨h1, h2⟩
    simp only [coordinator.held_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn, List.take_of_length_le (by simp)] at h1 h2
    exact ⟨h1, h2⟩
end Carry

@[step] theorem recalled_spec (W : Words64) (l : Slice coordinator.Known) (o : items.Order) (h : (named o).length ≤ 64)
    (h' : ∀ a ∈ named o, a.length ≤ 7) :
    coordinator.held l o ⦃ names g => names.val.map (bytes ·.val) = rids (l.val.map known) o ∧ strings g.val = roundings (l.val.map known) o ⦄ := by
  have hc : o.attempts.val.length ≤ 64 := by simpa [named] using h
  unfold coordinator.held coordinator.held_loop0
  step with batches_spec W o (by omega) (fun a m => by have := h' a m; omega) as ⟨B, hB⟩
  have ec : alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize core.clone.CloneU8) B = ok B := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 64#usize core.clone.CloneU8).clone) (s := B.slice)
      fun x _ => array_clone x)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  simp only [ec, bind_tc_ok]
  refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (Array U8 64#usize)) =>
    y.2.val.map (bytes ·.val) = (B.val.map (bytes ·.val)).map
      (fun b => Carry.ridAfter (l.val.map known) ((named o).take k).flatten.reduceOption b b) ∧
    strings y.1.val = ((named o).take k).filterMap fun a => (a.head?.join.bind (itemOf (l.val.map known))).map (·.g))
      _ _ _ _ (by simp) ⟨by simp [Carry.ridAfter], by simp [strings]⟩ ?_ ?_
  · rintro k it it' ⟨y, r⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk' : k.val < o.attempts.val.length := by simpa using hk
    simp only [coordinator.held_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have hy : y.val.length + 1 < Usize.max := by
      have := congrArg List.length h2
      have h3 := List.length_filterMap_le (fun a : List (Option Ident) => (a.head?.join.bind (itemOf (l.val.map known))).map (·.g)) ((named o).take k.val)
      have := @usize_big
      simp only [strings, List.length_map, List.length_take] at *
      omega
    step with Carry.held_inner l o.attempts B r y k a.len hk' (by simp [ha]) _ hy h1 as ⟨g', R', hR', hg'⟩
    have ht : (named o).take (k.val + 1) = (named o).take k.val ++ [Carry.parts o.attempts.val[k.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [named] using hk')]
      simp [named]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [hR', ht, List.flatten_append, List.reduceOption_append]; simp
    · dsimp only
      rw [hg', h2, ht, List.filterMap_append]
      congr 1
  · rintro it it' ⟨y, r⟩ e ⟨h1, h2⟩
    simp only [coordinator.held_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [named]), hB] at h1
    rw [List.take_of_length_le (by simp [named])] at h2
    exact ⟨h1, h2⟩

end Refine.NunatakCores.Proof.Coord
