import Refine.Serac.Proof.Coordinator.Tidy
import Refine.NunatakCores.Proof.Coordinator.Carry
/-! # The items that a request names -/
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
open Refine.NunatakCores (firsts)
open Refine.NunatakCores.Proof.Coord.Carry (digest_inj firsts_facts)
theorem carryOne_facts (n part : ℕ) (s : List Known × List Bytes × List Ident) (a : Known) : let r := carryOne n part s a
    (∀ g ∈ s.2.1, g ∈ r.2.1) ∧ (s.2.1.length ≤ 255 → r.2.1.length ≤ 255) ∧ ∀ x ∈ r.2.2, x ∈ s.2.2 ∨ x.1 ∈ r.2.1 := by
  unfold carryOne
  split
  · rename_i c
    refine ⟨fun g hg => ?_, fun hb => ?_, fun x hx => ?_⟩
    · dsimp only; split
      exacts [hg, List.mem_append_left _ hg]
    · dsimp only; split
      · exact hb
      · rename_i m
        have := c.2.2.2.resolve_left m
        simp; omega
    · rcases List.mem_append.1 hx with m | m
      · exact .inl m
      · obtain rfl := List.mem_singleton.1 m
        dsimp only; split
        exacts [.inr ‹_›, .inr (by simp)]
  · exact ⟨fun g hg => hg, id, fun x hx => .inl hx⟩
theorem fold_facts (n part : ℕ) (l : List Known) (s : List Known × List Bytes × List Ident) : let r := l.foldl (carryOne n part) s
    (∀ g ∈ s.2.1, g ∈ r.2.1) ∧ (s.2.1.length ≤ 255 → r.2.1.length ≤ 255) ∧ ∀ x ∈ r.2.2, x ∈ s.2.2 ∨ x.1 ∈ r.2.1 := by
  induction l generalizing s with
  | nil => exact ⟨fun _ m => m, id, fun _ m => .inl m⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (carryOne n part s a)
    obtain ⟨o1, o2, o3⟩ := carryOne_facts n part s a
    refine ⟨fun g hg => h1 g (o1 g hg), fun hb => h2 (o2 hb), fun x hx => ?_⟩
    rcases h3 x hx with m | m
    · exact (o3 x m).imp id (h1 _)
    · exact .inr m
theorem carry_facts (n : ℕ) (l : List Known) (parts : ℕ) : (carry n l parts).2.2.length = parts ∧ (carry n l parts).2.1.length ≤ 255 ∧
    ∀ a ∈ (carry n l parts).2.2, ∀ x ∈ a, x.1 ∈ (carry n l parts).2.1 := by
  induction parts with
  | zero => simp [carry]
  | succ k ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨h1, h2, h3⟩ := fold_facts n k (carry n l k).1 ([], (carry n l k).2.1, [])
    simp only [carry]
    refine ⟨by simp [i1], h2 i2, fun a ha x hx => ?_⟩
    rcases List.mem_append.1 ha with m | m
    · exact h1 _ (i3 a m x hx)
    · rw [List.mem_singleton.1 m] at hx
      exact (h3 x hx).resolve_left (by simp)
/-- One byte counts the batches that the rows name. -/
theorem rows_few (n : ℕ) (l : List Known) (parts : ℕ) :
    (firsts ((((List.range n).map fun k => (carry n l parts).2.2.map (·[k]?)).flatten.reduceOption).map (·.1))).length ≤ 255 := by
  obtain ⟨-, h2, h3⟩ := carry_facts n l parts
  refine le_trans (List.Subperm.length_le ((firsts_facts _).1.subperm fun g hg => ?_)) h2
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((firsts_facts _).2 g hg)
  obtain ⟨a, ha, m⟩ := List.mem_flatten.1 (List.reduceOption_mem_iff.1 hx)
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨col, mc, e⟩ := List.mem_map.1 m
  exact h3 col mc x (List.mem_of_getElem? e)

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

theorem carry_spec (l : Slice coordinator.Known) (B : alloc.vec.Vec (Array U8 64#usize)) (part n : Usize) :
    coordinator.carry l B part n ⦃ r l' B' => (l'.val.map known, B'.val.map (bytes ·.val), r.val.map nameId) =
      (l.val.map known).foldl (carryOne n.val part.val) ([], B.val.map (bytes ·.val), []) ∧ l'.val.map (·.sums) = l.val.map (·.sums) ⦄ := by
  unfold coordinator.carry coordinator.carry_loop
  refine index_loop _ (fun k (x : Slice coordinator.Known × alloc.vec.Vec (Array U8 64#usize) × Names) =>
    x.1.val.map (·.sums) = l.val.map (·.sums) ∧ x.1.val.drop k = l.val.drop k ∧
    ((x.1.val.take k).map known, x.2.1.val.map (bytes ·.val), x.2.2.val.map nameId) =
      ((l.val.take k).map known).foldl (carryOne n.val part.val) ([], B.val.map (bytes ·.val), [])) _ _ _ _ (by simp)
      ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, b, m⟩ hi e ⟨h0, h2, h4⟩
    dsimp only at h0 h2 h4
    have h1 : x.val.length = l.val.length := by simpa using congrArg List.length h0
    have hi' : i.val < l.val.length := by simpa using hi
    have hx : x.val[i.val]'(by omega) = l.val[i.val] := by
      have := congrArg (·[0]?) h2
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hd : x.val.drop (i.val + 1) = l.val.drop (i.val + 1) := by rw [← List.drop_drop, ← List.drop_drop, h2]
    have step1 : ((l.val.take (i.val + 1)).map known).foldl (carryOne n.val part.val) ([], B.val.map (bytes ·.val), []) =
        carryOne n.val part.val ((x.val.take i.val).map known, b.val.map (bytes ·.val), m.val.map nameId) (known l.val[i.val]) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append, List.foldl_append, ← h4]; rfl
    have keep : (x.val.take (i.val + 1)).map known = (x.val.take i.val).map known ++ [known l.val[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hx]; simp
    have lock : ((x.val.set i.val { l.val[i.val] with state := .Locked }).take (i.val + 1)).map known =
        (x.val.take i.val).map known ++ [{ known l.val[i.val] with state := .locked }] := by
      rw [List.take_add_one, List.getElem?_set_self (by omega), List.take_set_of_le le_rfl]; simp [known, stand]
    have ld : (x.val.set i.val { l.val[i.val] with state := .Locked }).drop (i.val + 1) = l.val.drop (i.val + 1) := by
      rw [List.drop_set_of_lt (by omega), hd]
    have ls : (x.val.set i.val { l.val[i.val] with state := .Locked }).map (·.sums) = l.val.map (·.sums) := by
      rw [List.map_set, h0]
      exact List.ext_getElem (by simp) fun j _ _ => by by_cases c : i.val = j <;> simp [c]
    simp only [coordinator.carry_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨k1, hk1⟩
    rw [hx] at hk hk1
    have flag : (if k1.part = part then do
          let k2 ← Slice.index_usize x i
          pool.State.Insts.CoreCmpPartialEqState.eq k2.state pool.State.Free
        else ok false : Result Bool) ⦃ f => (f = true ↔ (known k1).part = part.val ∧ (known k1).state = .free) ⦄ := by
      split
      · rename_i c
        step as ⟨k2, hk2⟩
        simp [state_free, known, c, hk2, hx, ← hk1]
      · rename_i c
        have : k1.part.val ≠ part.val := fun z => c (UScalar.eq_of_val_eq z)
        simp [known, this]
    refine spec_bind flag fun f hf => ?_
    subst hk hk1
    step as ⟨listed, hls⟩
    rw [deref_val] at hls
    rw [step1]
    have few : alloc.vec.Vec.len m < n ↔ (m.val.map nameId).length < n.val := by simp [UScalar.lt_equiv]
    have nb := n.hBounds
    split
    · rename_i cn
      have cm : m.val.length < n.val := by simpa using few.1 cn
      split
      · rename_i cf
        split
        · rename_i cl
          have cl : (known l.val[i.val]).id.1 ∈ b.val.map (bytes ·.val) := hls.1 cl
          step as ⟨m', hm'⟩
          step as ⟨k3, back, hk3, hb⟩
          refine ⟨_, rfl, by simp only [hb, Slice.set_val_eq, hk3, hx]; exact ls, by simp only [hb, Slice.set_val_eq, hk3, hx]; exact ld, ?_⟩
          simp only [hb, Slice.set_val_eq, hk3, hx, lock]
          rw [carryOne, if_pos ⟨few.1 cn, (hf.1 cf).1, (hf.1 cf).2, .inl cl⟩, if_pos cl]
          simp [known, hm']
        · rename_i cl
          have cl : ¬ (known l.val[i.val]).id.1 ∈ b.val.map (bytes ·.val) := fun y => cl (hls.2 y)
          split
          · rename_i c5
            have c5 : b.val.length < 255 := by scalar_tac
            step as ⟨b1, hb1⟩
            step as ⟨m', hm'⟩
            step as ⟨k3, back, hk3, hb⟩
            refine ⟨_, rfl, by simp only [hb, Slice.set_val_eq, hk3, hx]; exact ls, by simp only [hb, Slice.set_val_eq, hk3, hx]; exact ld, ?_⟩
            simp only [hb, Slice.set_val_eq, hk3, hx, lock, hb1]
            rw [carryOne, if_pos ⟨few.1 cn, (hf.1 cf).1, (hf.1 cf).2, .inr (by simpa using c5)⟩, if_neg cl]
            simp [known, nameId, hm']
          · rename_i c5
            have c5 : ¬ b.val.length < 255 := by scalar_tac
            refine (spec_ok _).2 ⟨_, rfl, h0, hd, ?_⟩
            rw [carryOne, if_neg (fun c => c.2.2.2.elim cl (by simpa using c5)), keep]
      · rename_i cf
        refine (spec_ok _).2 ⟨_, rfl, h0, hd, ?_⟩
        rw [carryOne, if_neg (fun c => cf (hf.2 ⟨c.2.1, c.2.2.1⟩)), keep]
    · rename_i cn
      refine (spec_ok _).2 ⟨_, rfl, h0, hd, ?_⟩
      rw [carryOne, if_neg (fun c => cn (few.2 c.1)), keep]
  · rintro it it' ⟨x, b, m⟩ e ⟨h0, -, h4⟩
    simp only [coordinator.carry_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h0⟩
    dsimp only at h0 h4 ⊢
    have h1 : x.val.length = l.val.length := by simpa using congrArg List.length h0
    rwa [List.take_of_length_le (by simp [h1]), List.take_of_length_le (by simp)] at h4

theorem carried_spec (l : Slice coordinator.Known) (parts n : Usize) :
    coordinator.carried l parts n ⦃ r l' => r.val.map (·.val.map nameId) = (carry n.val (l.val.map known) parts.val).2.2 ∧
      l'.val.map known = (carry n.val (l.val.map known) parts.val).1 ∧ l'.val.map (·.sums) = l.val.map (·.sums) ⦄ := by
  unfold coordinator.carried coordinator.carried_loop
  refine index_loop _ (fun k (x : Slice coordinator.Known × alloc.vec.Vec Names × alloc.vec.Vec (Array U8 64#usize)) =>
    (x.1.val.map known, x.2.2.val.map (bytes ·.val), x.2.1.val.map (·.val.map nameId)) = carry n.val (l.val.map known) k ∧
      x.1.val.map (·.sums) = l.val.map (·.sums)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, o, b⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have f3 := (carry_facts n.val (l.val.map known) i.val).1
    rw [← h1] at f3
    have hl : o.val.length = i.val := by simpa using f3
    simp only [coordinator.carried_loop.body, e, bind_tc_ok]
    step with carry_spec x b i n as ⟨v, x', b', hv, hs⟩
    have := parts.hBounds
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_, hs.trans h2⟩
    simp only [carry, ← h1, ← hv, ho', List.map_append, List.map_cons, List.map_nil]
  · rintro it it' ⟨x, o, b⟩ e ⟨h1, h2⟩
    simp only [coordinator.carried_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at h1 ⊢
    rw [← h1]; exact ⟨rfl, rfl, h2⟩

theorem oneRow_spec (columns : Slice Names) (k : Usize) :
    coordinator.row columns k ⦃ r => r.val = columns.val.map (·.val[k.val]?) ⦄ := by
  unfold coordinator.row coordinator.row_loop
  refine index_loop _ (fun j (x : alloc.vec.Vec (Option order.Name)) => x.val = (columns.val.take j).map (·.val[k.val]?)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi' : i.val < columns.val.length := by simpa using hi
    have hl : x.val.length < Usize.max := by have := columns.property; rw [h]; simp; omega
    have t : columns.val.take (i.val + 1) = columns.val.take i.val ++ [columns.val[i.val]] := (List.take_concat_get' _ _ hi').symm
    simp only [coordinator.row_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    split
    · rename_i c
      step as ⟨v1, hv1⟩
      have c : k.val < v1.val.length := by rw [hv1, ← hv]; scalar_tac
      step as ⟨y, hy⟩
      step as ⟨x', hx'⟩
      exact ⟨_, rfl, by rw [hx', h, t, ← hv1, hy]; simp [c]⟩
    · rename_i c
      have c : v.val.length ≤ k.val := by scalar_tac
      step as ⟨x', hx'⟩
      exact ⟨_, rfl, by rw [hx', h, t, ← hv]; simp [c]⟩
  · intro it it' x e h
    simp only [coordinator.row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, List.take_of_length_le (by simp)]⟩
theorem rows_spec (columns : Slice Names) (n : Usize) : coordinator.rows columns n ⦃ r =>
    partsOf r.val = (List.range n.val).map fun k => (columns.val.map (·.val.map nameId)).map (·[k]?) ⦄ := by
  unfold coordinator.rows coordinator.rows_loop
  refine index_loop _ (fun j (x : alloc.vec.Vec (alloc.vec.Vec (Option order.Name))) =>
    partsOf x.val = (List.range j).map fun k => (columns.val.map (·.val.map nameId)).map (·[k]?)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e h
    have hl : x.val.length = i.val := by simpa [partsOf] using congrArg List.length h
    have := n.hBounds
    simp only [coordinator.rows_loop.body, e, bind_tc_ok]
    step with oneRow_spec columns i as ⟨v, hv⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← h, hx']
    simp [partsOf, hv]
  · intro it it' x e h
    simp only [coordinator.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem digests_spec (salts : Messages) (h : ∀ s ∈ salts.val, s.val.length = 64) :
    coordinator.digests salts ⦃ r => r.val.map (bytes ·.val) = strings salts.val ⦄ := by
  unfold coordinator.digests coordinator.digests_loop
  step as ⟨v, ho⟩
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
theorem counts_spec (want : Want) (n : Usize) :
    coordinator.counts want n ⦃ r => (r = true ↔ ¬ (n.val = 0 ∨ want = .Attempts ∧ 128 < n.val)) ⦄ := by
  unfold coordinator.counts
  have ne : core.cmp.PartialEq.ne.trait_default coordinator.Want.Insts.CoreCmpPartialEqWant want .Attempts = ok (!decide (want = .Attempts)) :=
    ne_of_eq _ (by cases want <;> simp [coordinator.Want.Insts.CoreCmpPartialEqWant.eq, read_discriminant, coordinator.Want.read_discriminant])
  have hm : profile.MOST_ATTEMPTS.val = 128 := by simp [profile.MOST_ATTEMPTS]
  split
  · rename_i c
    have c : n.val ≠ 0 := by scalar_tac
    rw [ne]
    by_cases w : want = .Attempts <;> simp [w, c, UScalar.le_equiv, hm]
  · rename_i c
    have c : n.val = 0 := by scalar_tac
    simp [c]
theorem newest_spec (pools : Slice coordinator.Kits) (first : Bool) : coordinator.newest pools first ⦃ r =>
    if first = true ∧ pools.val = [] then r = .Err .Used
    else ∃ o, r = .Ok o ∧ o.map (bytes ·.val) = if first then (pools.val.map stock).getLast?.map (·.id) else none ⦄ := by
  unfold coordinator.newest
  cases first
  · simp
  simp only [if_true, true_and]
  step as ⟨b, hb⟩
  split
  · rename_i c
    have : pools.val = [] := by simpa [c] using hb
    simp [this]
  rename_i c
  have ne : pools.val ≠ [] := by simpa [c] using hb
  have := List.length_pos_iff.mpr ne
  step as ⟨i, hi⟩
  step with last_spec pools i ne (by scalar_tac) as ⟨x, hx⟩
  simp [ne, List.getLast?_map, hx, stock]

end Refine.Serac.Proof.Coord
