import Refine.NunatakCores.Statement.Items
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Wire
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort)
open Common (Bytes)

/-! # batches, encode and held -/
theorem firsts_concat {α : Type} (l : List α) (x : α) : firsts (l ++ [x]) = if x ∈ firsts l then firsts l else firsts l ++ [x] := by
  rw [firsts, List.foldl_append]; rfl
theorem mem_firsts {α : Type} {l : List α} {x : α} : x ∈ firsts l ↔ x ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [firsts]
  | append_singleton l y ih =>
    rw [firsts_concat]
    split
    · rename_i c
      simp only [ih, List.mem_append, List.mem_singleton]
      refine ⟨Or.inl, fun h => h.elim id fun e => ?_⟩
      subst e; exact ih.1 c
    · simp [ih]
theorem nodup_firsts {α : Type} (l : List α) : (firsts l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp [firsts]
  | append_singleton l y ih =>
    rw [firsts_concat]
    split
    · exact ih
    · rename_i c
      exact List.nodup_append.2 ⟨ih, List.nodup_singleton _, fun a ha b hb e => c (by rw [← List.mem_singleton.1 hb, ← e]; exact ha)⟩
theorem length_firsts {α : Type} (l : List α) : (firsts l).length ≤ l.length :=
  ((nodup_firsts l).subperm fun _ h => mem_firsts.1 h).length_le

/-- A digest. -/
abbrev Dg := Array U8 64#usize
/-- The parts of one attempt. -/
abbrev partsOf (a : alloc.vec.Vec (Option items.Name)) : List (Option Ident) := a.val.map (·.map nameId)
/-- The batches that some parts name. -/
abbrev batchesIn (l : List (Option Ident)) : List Bytes := firsts (l.reduceOption.map (·.1))
theorem batchesIn_length (l : List (Option Ident)) : (batchesIn l).length ≤ l.length :=
  (length_firsts _).trans (by rw [List.length_map]; exact List.reduceOption_length_le l)
theorem digest_eq (x y : Array U8 64#usize) :
    (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8).eq x y = ok (decide (x = y)) := by
  convert array_eq x y
theorem digest_inj : Function.Injective fun a : Array U8 64#usize => bytes a.val :=
  fun _ _ e => Aeneas.Std.Array.ext _ _ (bytes_injective e)
theorem flatten_take_length {α : Type} (l : List (List α)) (m k : ℕ) (h : ∀ a ∈ l, a.length < m) : (l.take k).flatten.length ≤ m * k := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih k fun b hb => h b (List.mem_cons_of_mem _ hb)
      have := h a List.mem_cons_self
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append, Nat.mul_succ]
      omega

theorem batches_inner (W : Words64) (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (out : alloc.vec.Vec (Array U8 64#usize))
    (k n : Usize) (hk : k.val < v.val.length) (hn : n.val = v.val[k.val].val.length) (l : List (Option Ident))
    (hl : l.length + n.val < 2 ^ 40) (ho : out.val.map (bytes ·.val) = batchesIn l) :
    items.Order.batches_loop0_loop0 ⟨0#usize, n⟩ v out k ⦃ r => r.val.map (bytes ·.val) = batchesIn (l ++ partsOf v.val[k.val]) ⦄ := by
  have hm := Put.usize_max W
  unfold items.Order.batches_loop0_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec (Array U8 64#usize)) =>
    x.val.map (bytes ·.val) = batchesIn (l ++ (partsOf v.val[k.val]).take i)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro i it it' x hi e h1
    simp only [items.Order.batches_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    have ht : (partsOf v.val[k.val]).take (i.val + 1) = (partsOf v.val[k.val]).take i.val ++ [y.map nameId] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp [hy, ha]
    have hx : x.val.length ≤ l.length + i.val := by
      have := congrArg List.length h1
      have h2 := batchesIn_length (l ++ (partsOf v.val[k.val]).take i.val)
      simp only [List.length_map, List.length_append, List.length_take] at this h2
      omega
    cases y with
    | none =>
      refine (spec_ok _).2 ⟨x, rfl, ?_⟩
      rw [ht, ← List.append_assoc, h1]
      simp [batchesIn, List.reduceOption_append]
    | some z =>
      have hz : batchesIn (l ++ (partsOf v.val[k.val]).take (i.val + 1)) =
          if z.batch ∈ x.val then x.val.map (bytes ·.val) else x.val.map (bytes ·.val) ++ [bytes z.batch.val] := by
        rw [ht, ← List.append_assoc, batchesIn, List.reduceOption_append, List.map_append]
        simp only [Option.map_some, List.reduceOption_cons_of_some, List.reduceOption_nil, List.map_cons, List.map_nil]
        rw [firsts_concat, ← batchesIn, ← h1]
        simp only [nameId, List.mem_map_of_injective digest_inj]
      simp only [contains_eq _ digest_eq, bind_tc_ok, deref_val]
      by_cases c : z.batch ∈ x.val
      · simp only [c, decide_true, if_true]
        exact (spec_ok _).2 ⟨x, rfl, by rw [hz, if_pos c]⟩
      · simp only [c, decide_false, Bool.false_eq_true, if_false]
        step as ⟨w, hw⟩
        exact ⟨w, rfl, by rw [hz, if_neg c, hw]; simp⟩
  · rintro it it' x e h1
    simp only [items.Order.batches_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, hn, List.take_of_length_le (by simp)]⟩

@[step] theorem batches_spec (W : Words64) (o : items.Order) (h : (named o).length < 2 ^ 16) (h' : ∀ a ∈ named o, a.length < 2 ^ 16) :
    items.Order.batches o ⦃ r => r.val.map (bytes ·.val) = batchesOf o ⦄ := by
  have hc : o.attempts.val.length < 2 ^ 16 := by simpa [named] using h
  unfold items.Order.batches items.Order.batches_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array U8 64#usize)) =>
    x.val.map (bytes ·.val) = batchesIn ((named o).take k).flatten) _ _ _ _ (by simp) (by simp [batchesIn, firsts]) ?_ ?_
  · rintro k it it' x hk e h1
    simp only [items.Order.batches_loop0.body, e, bind_tc_ok]
    have hk' : k.val < o.attempts.val.length := by simpa using hk
    step as ⟨a, ha⟩
    have h2 := flatten_take_length (named o) _ k.val h'
    have h3 := h' (partsOf a) (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _))
    step with batches_inner W o.attempts x k a.len hk' (by simp [ha]) _ (by simp only [List.length_map, vec_len_val] at h3 ⊢; omega) h1 as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, List.take_add_one, List.getElem?_eq_getElem (by simpa [named] using hk')]
    simp [named]
  · rintro it it' x e h1
    simp only [items.Order.batches_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, List.take_of_length_le (by simp [named])]; rfl⟩

/-! ## encode -/
theorem digests_loop (v : List (Array U8 64#usize)) (x : List U8) (k : ℕ) (hk : k < v.length) :
    bytes x ++ ((v.take (k + 1)).map (bytes ·.val)).flatten = bytes x ++ ((v.take k).map (bytes ·.val)).flatten ++ bytes v[k].val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [List.map_append, List.flatten_append, Option.toList_some, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

theorem encode_listed (v : alloc.vec.Vec (Array U8 64#usize)) (out : alloc.vec.Vec U8) (n : Usize) (hn : n.val = v.val.length)
    (h : out.val.length + 64 * v.val.length ≤ Usize.max) :
    items.Order.encode_loop0 ⟨0#usize, n⟩ v out ⦃ x => bytes x.val = bytes out.val ++ (v.val.map (bytes ·.val)).flatten ⦄ := by
  unfold items.Order.encode_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = out.val.length + 64 * k ∧
    bytes x.val = bytes out.val ++ ((v.val.take k).map (bytes ·.val)).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [items.Order.encode_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have hl : s.val.length = 64 := by rw [hs]; simp
    step as ⟨y, hy⟩
    refine ⟨y, rfl, by rw [hy, List.length_append]; omega, ?_⟩
    rw [hy, bytes_append, h2, digests_loop _ _ _ (by omega), hs, ha, to_slice_val]
  · rintro it it' x e ⟨-, h2⟩
    simp only [items.Order.encode_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h2, hn, List.take_length]⟩

theorem le_two (a b : U8) (n : ℕ) (ha : a.val = n % 256) (hb : b.val = n / 256 % 256) : le 2 n = [byte a, byte b] := by
  rw [le_succ, le_succ]
  simp only [le, List.range_zero, List.map_nil, List.cons.injEq, and_true]
  exact ⟨Fin.ext ha.symm, Fin.ext hb.symm⟩

theorem encode_entry (v : alloc.vec.Vec Dg) (entry : Array U8 3#usize) (x : items.Name) (n : Usize)
    (hn : n.val = v.val.length) (hv : v.val.length ≤ 255) (nd : (v.val.map (bytes ·.val)).Nodup) (hx : x.batch ∈ v.val) :
    items.Order.encode_loop1_loop0_loop0 ⟨0#usize, n⟩ v entry x
      ⦃ r => bytes r.val = partBytes (v.val.map (bytes ·.val)) (some (nameId x)) ⦄ := by
  have hi : (v.val.map (bytes ·.val)).idxOf (bytes x.batch.val) < v.val.length := by
    simpa using List.idxOf_lt_length_iff.2 (List.mem_map_of_mem (f := fun a : Array U8 64#usize => bytes a.val) hx)
  unfold items.Order.encode_loop1_loop0_loop0
  refine index_loop _ (fun k (r : Array U8 3#usize) => k ≤ (v.val.map (bytes ·.val)).idxOf (bytes x.batch.val) ∨
    bytes r.val = partBytes (v.val.map (bytes ·.val)) (some (nameId x))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi' e h1
    simp only [items.Order.encode_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have key : (v.val.map (bytes ·.val)).idxOf (bytes a.val) = i.val := by
      have := nd.idxOf_getElem (i := i.val) (by simp; omega)
      simpa [ha] using this
    simp only [array_eq, bind_tc_ok]
    by_cases c : a = x.batch
    · simp only [c, decide_true, if_true]
      step as ⟨i1, hi1⟩
      have e1 : i1.val = i.val := by rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have bits : 8 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      refine ⟨_, rfl, .inr ?_⟩
      rw [partBytes, nameId, ← c, key, ← e1, ← hi2, le_one, le_two i3 i5 x.index.val (by rw [hi3, UScalar.cast_val_eq]; rfl)
        (by rw [hi5, UScalar.cast_val_eq, hi4, Nat.shiftRight_eq_div_pow]; rfl)]
      rfl
    · simp only [c, decide_false, Bool.false_eq_true, if_false]
      refine (spec_ok _).2 ⟨_, rfl, h1.imp_left fun h => ?_⟩
      refine lt_of_le_of_ne h fun e' => c (digest_inj ?_)
      have := List.getElem_idxOf (xs := v.val.map (bytes ·.val)) (x := bytes x.batch.val) (by simpa using hi)
      simp only [← e'] at this
      simpa [ha] using this
  · rintro it it' r e h1
    simp only [items.Order.encode_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h1.resolve_left (by omega)⟩

theorem partBytes_length (B : List Bytes) (x : Option Ident) : (partBytes B x).length = 3 := by cases x <;> rfl
theorem parts_length (B : List Bytes) (l : List (Option Ident)) : (l.flatMap (partBytes B)).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, partBytes_length, List.length_cons]; omega

theorem encode_inner (W : Words64) (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (B : alloc.vec.Vec Dg)
    (out : alloc.vec.Vec U8) (k n : Usize) (hk : k.val < v.val.length) (hn : n.val = v.val[k.val].val.length)
    (hB : B.val.length ≤ 255) (nd : (B.val.map (bytes ·.val)).Nodup) (hx : ∀ x, some x ∈ v.val[k.val].val → x.batch ∈ B.val)
    (ho : out.val.length + 3 * n.val < 2 ^ 60) :
    items.Order.encode_loop1_loop0 ⟨0#usize, n⟩ v B out k
      ⦃ r => bytes r.val = bytes out.val ++ (partsOf v.val[k.val]).flatMap (partBytes (B.val.map (bytes ·.val))) ⦄ := by
  have hm := Put.usize_max W
  unfold items.Order.encode_loop1_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec U8) => bytes x.val =
    bytes out.val ++ ((partsOf v.val[k.val]).take i).flatMap (partBytes (B.val.map (bytes ·.val)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h1
    simp only [items.Order.encode_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    have ht : (partsOf v.val[k.val]).take (i.val + 1) = (partsOf v.val[k.val]).take i.val ++ [y.map nameId] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp [hy, ha]
    have hl := congrArg List.length h1
    simp only [List.length_append, bytes_length, parts_length, List.length_take, List.length_map] at hl
    cases y with
    | none =>
      step as ⟨s, hs⟩
      have : s.val.length = 3 := by rw [hs]; simp
      step as ⟨z, hz⟩
      refine ⟨z, rfl, ?_⟩
      rw [hz, bytes_append, h1, ht, hs]
      simp only [List.flatMap_append, List.append_assoc]
      rfl
    | some w =>
      step with encode_entry B _ w B.len (by simp) hB nd (hx w (by rw [← ha, hy]; exact List.getElem_mem _)) as ⟨r, hr⟩
      step as ⟨s, hs⟩
      have : s.val.length = 3 := by rw [hs]; simp
      step as ⟨z, hz⟩
      refine ⟨z, rfl, ?_⟩
      rw [hz, bytes_append, h1, ht, hs, to_slice_val, hr]
      simp
  · rintro it it' x e h1
    simp only [items.Order.encode_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, hn, List.take_of_length_le (by simp)]⟩

theorem encode_outer (W : Words64) (o : items.Order) (B : alloc.vec.Vec (Array U8 64#usize)) (out : alloc.vec.Vec U8) (n : Usize)
    (hn : n.val = o.attempts.val.length) (h : (named o).length < 2 ^ 16) (h' : ∀ a ∈ named o, a.length < 2 ^ 16)
    (hB : B.val.map (bytes ·.val) = batchesOf o) (hb : (batchesOf o).length ≤ 255) (ho : out.val.length < 2 ^ 32) :
    items.Order.encode_loop1 ⟨0#usize, n⟩ o.attempts B out
      ⦃ r => bytes r.val = bytes out.val ++ (named o).flatten.flatMap (partBytes (batchesOf o)) ⦄ := by
  have hc : o.attempts.val.length < 2 ^ 16 := by simpa [named] using h
  unfold items.Order.encode_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val =
    bytes out.val ++ ((named o).take k).flatten.flatMap (partBytes (batchesOf o))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e h1
    simp only [items.Order.encode_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have h2 := flatten_take_length (named o) _ k.val h'
    have hmem : partsOf a ∈ named o := by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _)
    have h3 := h' _ hmem
    have hl := congrArg List.length h1
    simp only [List.length_append, bytes_length, parts_length] at hl
    have hk' : k.val < o.attempts.val.length := by omega
    have inB : ∀ z, some z ∈ o.attempts.val[k.val].val → z.batch ∈ B.val := fun z hz => by
      rw [← List.mem_map_of_injective digest_inj, hB, batchesOf, mem_firsts]
      refine List.mem_map.2 ⟨nameId z, ?_, rfl⟩
      rw [carried, List.reduceOption_mem_iff]
      exact List.mem_flatten.2 ⟨_, hmem, List.mem_map.2 ⟨some z, by rw [ha]; exact hz, rfl⟩⟩
    step with encode_inner W o.attempts B x k a.len hk' (by simp [ha]) (by rw [← hB] at hb; simpa using hb)
      (by rw [hB]; exact nodup_firsts _) inB (by simp only [List.length_map, vec_len_val] at h3 ⊢; omega) as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, h1, hB, List.take_add_one, List.getElem?_eq_getElem (by simpa [named] using hk')]
    simp [named]
  · rintro it it' x e h1
    simp only [items.Order.encode_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, List.take_of_length_le (by simp [named, hn])]⟩

theorem le_one_cast (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := by
  rw [← le_one, UScalar.cast_val_eq]; exact (Naming.le_mod_pow 1 _).symm

@[step] theorem order_encode_spec (W : Words64) (o : items.Order) (h : (named o).length < 2 ^ 16) (h' : ∀ a ∈ named o, a.length < 2 ^ 16)
    (hb : (batchesOf o).length ≤ 255) : items.Order.encode o ⦃ r => bytes r.val = body o ⦄ := by
  have hm := Put.usize_max W
  unfold items.Order.encode
  step as ⟨B, hB⟩
  have hBl : B.val.length = (batchesOf o).length := by rw [← hB, List.length_map]
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step as ⟨o1, e1⟩
  have e1' : bytes o1.val = le 4 o.signers.val := by rw [e1, hs, to_slice_val, Naming.le_four_of ha]
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  step as ⟨s1, hs1⟩
  step with Naming.extend_known o1 s1 e1' (b := le 1 (named o).length ++ le 1 (batchesOf o).length)
    (by rw [hs1, ← hBl, show (named o).length = o.attempts.len.val by simp [named], ← vec_len_val B, le_one_cast, le_one_cast, ← hi1, ← hi3]; rfl)
    (by simp; omega) as ⟨o2, e2⟩
  have l2 := congrArg List.length e2
  simp only [List.length_append, bytes_length, le_length] at l2
  step with encode_listed B o2 B.len (by simp) (by omega) as ⟨o3, e3⟩
  have l3 := congrArg List.length e3
  simp only [List.length_append, bytes_length, Naming.salts_length] at l3
  step with encode_outer W o B o3 o.attempts.len (by simp) h h' hB hb (by omega) as ⟨o4, e4⟩
  have l4 := congrArg List.length e4
  have h2 := flatten_take_length (named o) _ (named o).length h'
  rw [List.take_length] at h2
  have h3 : 2 ^ 16 * (named o).length < 2 ^ 32 := by omega
  simp only [List.length_append, bytes_length, parts_length] at l4
  rw [e3, e2, hB] at e4
  by_cases c : o.approvers.val = 0
  · rw [if_neg (by simp [c])]
    exact (spec_ok _).2 (by rw [e4, body, if_pos c]; simp)
  · rw [if_pos (by simp [c])]
    step as ⟨a1, ha1⟩
    step as ⟨s2, hs2⟩
    have : s2.val.length = 4 := by rw [hs2]; simp
    refine spec_mono (extend_spec o4 s2 (by omega)) fun r e => ?_
    rw [e, bytes_append, e4, hs2, to_slice_val, Naming.le_four_of ha1, body, if_neg c]
    simp

/-! ## held -/
theorem held_values (g : Slice (alloc.vec.Vec U8)) (y n : Usize) (hy : y.val < g.val.length) (hn : n.val = g.val[y.val].val.length)
    (v : alloc.vec.Vec U32) (hv : v.val = []) : items.held_loop1_loop0 ⟨0#usize, n⟩ g y v ⦃ r => nats r.val = nats g.val[y.val].val ⦄ := by
  unfold items.held_loop1_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec U32) => nats x.val = nats (g.val[y.val].val.take i)) _ _ _ _ (by simp)
    (by simp [hv, nats]) ?_ ?_
  · rintro i it it' x hi e h1
    simp only [items.held_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have hl := congrArg List.length h1
    simp only [nats_length, List.length_take] at hl
    have := g.val[y.val].property
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, nats_append, h1, List.take_add_one, List.getElem?_eq_getElem (by omega), nats_append]
    simp [nats, hc, hb, ha]
  · rintro it it' x e h1
    simp only [items.held_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, hn, List.take_length]⟩

@[step] theorem held_spec (W : Words64) (rids : Slice (Array U8 64#usize)) (g : Slice (alloc.vec.Vec U8)) (h : rids.val.length < 2 ^ 16)
    (hg : g.val.length < 2 ^ 16) (hy : ∀ y ∈ g.val, y.val.length < 2 ^ 16 ∧ ∀ x ∈ y.val, x.val < 8) :
    items.held rids g ⦃ r => bytes r.val = (rids.val.flatMap (bytes ·.val)) ++ g.val.flatMap fun y => pack 3 (nats y.val) ⦄ := by
  have hm := Put.usize_max W
  unfold items.held
  have first : items.held_loop0 ⟨0#usize, rids.len⟩ rids (alloc.vec.Vec.new U8)
      ⦃ x => x.val.length = 64 * rids.val.length ∧ bytes x.val = rids.val.flatMap (bytes ·.val) ⦄ := by
    unfold items.held_loop0
    refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = 64 * k ∧
      bytes x.val = bytes [] ++ ((rids.val.take k).map (bytes ·.val)).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' x hi e ⟨h1, h2⟩
      simp only [items.held_loop0.body, e, bind_tc_ok]
      have hi' : i.val < rids.val.length := by simpa using hi
      step as ⟨a, ha⟩
      step as ⟨s, hs⟩
      have hl : s.val.length = 64 := by rw [hs]; simp
      step as ⟨y, hy⟩
      refine ⟨y, rfl, by rw [hy, List.length_append]; omega, ?_⟩
      rw [hy, bytes_append, h2, digests_loop _ _ _ hi', hs, ha, to_slice_val]
    · rintro it it' x e ⟨h1, h2⟩
      simp only [items.held_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨x, rfl, by simpa using h1, by rw [h2]; simp [List.flatMap_def]⟩
  step with first as ⟨out, l1, e1⟩
  unfold items.held_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length ≤ out.val.length + 2 ^ 16 * k ∧
    bytes x.val = bytes out.val ++ (g.val.take k).flatMap fun y => pack 3 (nats y.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    simp only [items.held_loop1.body, e, bind_tc_ok]
    have hk' : k.val < g.val.length := by simpa using hk
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    obtain ⟨y1, y2⟩ := hy _ (List.getElem_mem hk')
    step with held_values g k a'.len hk' (by simp [ha']) (.with_capacity U32 a.len) rfl as ⟨v, hv⟩
    have lv := congrArg List.length hv
    simp only [nats_length] at lv
    have small : ∀ z ∈ v.deref.val, z.val < 2 ^ (3#usize).val := fun z hz => by
      have : z.val ∈ nats g.val[k.val].val := by rw [← hv]; exact List.mem_map_of_mem (by simpa using hz)
      obtain ⟨w, hw, e'⟩ := List.mem_map.1 this
      have := y2 w hw
      simp only [← e']; simpa using this
    step with put_values_spec W x v.deref 3#usize (by omega) (by simp; omega) (by simp) small as ⟨z, hz⟩
    have lz := congrArg List.length hz
    simp only [List.length_append, bytes_length, pack, le_length, nats_length, deref_val] at lz
    refine ⟨z, rfl, by omega, ?_⟩
    rw [hz, h2, deref_val, hv, List.take_add_one, List.getElem?_eq_getElem hk']
    simp only [List.flatMap_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · rintro it it' x e ⟨-, h2⟩
    simp only [items.held_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h2, e1]; simp⟩

end Refine.NunatakCores
