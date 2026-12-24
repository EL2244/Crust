import Refine.Serac.Statement.Order
import Refine.NunatakCores.Proof.Items
/-! # The writer of orders -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile)
open Common (Bytes)
open Refine.NunatakCores (Ident firsts partBytes Dg batchesIn batchesIn_length firsts_concat mem_firsts nodup_firsts digest_inj flatten_take_length digests_loop
  le_two partBytes_length parts_length le_one_cast byteAt byteAt_drop byteAt_bytes le_one_eq le_two_eq flatten_length flatten_inj drop_flatten four_at)

/-- The parts of one attempt. -/
abbrev rowOf (a : alloc.vec.Vec (Option order.Name)) : List (Option Ident) := a.val.map (·.map nameId)
abbrev Rows' := Slice (alloc.vec.Vec (Option order.Name))
theorem partsOf_eq (l : List (alloc.vec.Vec (Option order.Name))) : partsOf l = l.map rowOf := rfl
theorem digestEq (x y : Dg) : (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8).eq x y = ok (decide (x = y)) := by
  convert array_eq x y

theorem batches_inner (W : Words64) (v : Rows') (out : alloc.vec.Vec Dg)
    (k n : Usize) (hk : k.val < v.val.length) (hn : n.val = v.val[k.val].val.length) (l : List (Option Ident))
    (hl : l.length + n.val < 2 ^ 40) (ho : out.val.map (bytes ·.val) = batchesIn l) :
    order.batches_loop0_loop0 ⟨0#usize, n⟩ v out k ⦃ r => r.val.map (bytes ·.val) = batchesIn (l ++ rowOf v.val[k.val]) ⦄ := by
  have hm := Put.usize_max W
  unfold order.batches_loop0_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec Dg) =>
    x.val.map (bytes ·.val) = batchesIn (l ++ (rowOf v.val[k.val]).take i)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro i it it' x hi e h1
    simp only [order.batches_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    have ht : (rowOf v.val[k.val]).take (i.val + 1) = (rowOf v.val[k.val]).take i.val ++ [y.map nameId] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp [hy, ha]
    have hx : x.val.length ≤ l.length + i.val := by
      have := congrArg List.length h1
      have h2 := batchesIn_length (l ++ (rowOf v.val[k.val]).take i.val)
      simp only [List.length_map, List.length_append, List.length_take] at this h2
      omega
    cases y with
    | none =>
      refine (spec_ok _).2 ⟨x, rfl, ?_⟩
      rw [ht, ← List.append_assoc, h1]
      simp [batchesIn, List.reduceOption_append]
    | some z =>
      have hz : batchesIn (l ++ (rowOf v.val[k.val]).take (i.val + 1)) =
          if z.batch ∈ x.val then x.val.map (bytes ·.val) else x.val.map (bytes ·.val) ++ [bytes z.batch.val] := by
        rw [ht, ← List.append_assoc, batchesIn, List.reduceOption_append, List.map_append]
        simp only [Option.map_some, List.reduceOption_cons_of_some, List.reduceOption_nil, List.map_cons, List.map_nil]
        rw [firsts_concat, ← batchesIn, ← h1]
        simp only [nameId, List.mem_map_of_injective digest_inj]
      simp only [contains_eq _ digestEq, bind_tc_ok, deref_val]
      by_cases c : z.batch ∈ x.val
      · simp only [c, decide_true, if_true]
        exact (spec_ok _).2 ⟨x, rfl, by rw [hz, if_pos c]⟩
      · simp only [c, decide_false, Bool.false_eq_true, if_false]
        step as ⟨w, hw⟩
        exact ⟨w, rfl, by rw [hz, if_neg c, hw]; simp⟩
  · rintro it it' x e h1
    simp only [order.batches_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, hn, List.take_of_length_le (by simp)]⟩

theorem batches_spec (W : Words64) (v : Rows') (h : v.val.length < 2 ^ 16) (h' : ∀ a ∈ partsOf v.val, a.length < 2 ^ 16) :
    order.batches v ⦃ r => r.val.map (bytes ·.val) = batchesIn (partsOf v.val).flatten ⦄ := by
  unfold order.batches order.batches_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec Dg) =>
    x.val.map (bytes ·.val) = batchesIn ((partsOf v.val).take k).flatten) _ _ _ _ (by simp) (by simp [batchesIn, firsts]) ?_ ?_
  · rintro k it it' x hk e h1
    simp only [order.batches_loop0.body, e, bind_tc_ok]
    have hk' : k.val < v.val.length := by simpa using hk
    step as ⟨a, ha⟩
    have h2 := flatten_take_length (partsOf v.val) _ k.val h'
    have h3 := h' (rowOf a) (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _))
    step with batches_inner W v x k a.len hk' (by simp [ha]) _ (by simp only [List.length_map, vec_len_val] at h3 ⊢; omega) h1 as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, List.take_add_one, List.getElem?_eq_getElem (by simpa [partsOf] using hk')]
    simp [partsOf]
  · rintro it it' x e h1
    simp only [order.batches_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, List.take_of_length_le (by simp [partsOf])]⟩

theorem entry_found (v : Slice Dg) (entry : Array U8 3#usize) (x : order.Name) (n : Usize)
    (hn : n.val = v.val.length) (hv : v.val.length ≤ 255) (nd : (v.val.map (bytes ·.val)).Nodup) (hx : x.batch ∈ v.val) :
    order.entry_loop ⟨0#usize, n⟩ v entry x ⦃ r => bytes r.val = partBytes (v.val.map (bytes ·.val)) (some (nameId x)) ⦄ := by
  have hi : (v.val.map (bytes ·.val)).idxOf (bytes x.batch.val) < v.val.length := by
    simpa using List.idxOf_lt_length_iff.2 (List.mem_map_of_mem (f := fun a : Array U8 64#usize => bytes a.val) hx)
  unfold order.entry_loop
  refine index_loop _ (fun k (r : Array U8 3#usize) => k ≤ (v.val.map (bytes ·.val)).idxOf (bytes x.batch.val) ∨
    bytes r.val = partBytes (v.val.map (bytes ·.val)) (some (nameId x))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi' e h1
    simp only [order.entry_loop.body, e, bind_tc_ok]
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
    simp only [order.entry_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h1.resolve_left (by omega)⟩

theorem entry_spec (v : Slice Dg) (y : Option order.Name) (hv : v.val.length ≤ 255) (nd : (v.val.map (bytes ·.val)).Nodup)
    (hx : ∀ x, y = some x → x.batch ∈ v.val) :
    order.entry v y ⦃ r => bytes r.val = partBytes (v.val.map (bytes ·.val)) (y.map nameId) ⦄ := by
  unfold order.entry
  cases y with
  | none => exact (spec_ok _).2 rfl
  | some x => exact entry_found v _ x v.len (by simp) hv nd (hx x rfl)

theorem put_listed (v : alloc.vec.Vec Dg) (out : alloc.vec.Vec U8) (n : Usize) (hn : n.val = v.val.length)
    (h : out.val.length + 64 * v.val.length ≤ Usize.max) :
    order.put_attempts_loop0 ⟨0#usize, n⟩ out v ⦃ x => bytes x.val = bytes out.val ++ (v.val.map (bytes ·.val)).flatten ⦄ := by
  unfold order.put_attempts_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = out.val.length + 64 * k ∧
    bytes x.val = bytes out.val ++ ((v.val.take k).map (bytes ·.val)).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [order.put_attempts_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have hl : s.val.length = 64 := by rw [hs]; simp
    step as ⟨y, hy⟩
    refine ⟨y, rfl, by rw [hy, List.length_append]; omega, ?_⟩
    rw [hy, bytes_append, h2, digests_loop _ _ _ (by omega), hs, ha, to_slice_val]
  · rintro it it' x e ⟨-, h2⟩
    simp only [order.put_attempts_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h2, hn, List.take_length]⟩

theorem put_inner (W : Words64) (v : Rows') (B : alloc.vec.Vec Dg)
    (out : alloc.vec.Vec U8) (k n : Usize) (hk : k.val < v.val.length) (hn : n.val = v.val[k.val].val.length)
    (hB : B.val.length ≤ 255) (nd : (B.val.map (bytes ·.val)).Nodup) (hx : ∀ x, some x ∈ v.val[k.val].val → x.batch ∈ B.val)
    (ho : out.val.length + 3 * n.val < 2 ^ 60) :
    order.put_attempts_loop1_loop0 ⟨0#usize, n⟩ out v B k
      ⦃ r => bytes r.val = bytes out.val ++ (rowOf v.val[k.val]).flatMap (partBytes (B.val.map (bytes ·.val))) ⦄ := by
  have hm := Put.usize_max W
  unfold order.put_attempts_loop1_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec U8) => bytes x.val =
    bytes out.val ++ ((rowOf v.val[k.val]).take i).flatMap (partBytes (B.val.map (bytes ·.val)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h1
    simp only [order.put_attempts_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    have ht : (rowOf v.val[k.val]).take (i.val + 1) = (rowOf v.val[k.val]).take i.val ++ [y.map nameId] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp [hy, ha]
    have hl := congrArg List.length h1
    simp only [List.length_append, bytes_length, parts_length, List.length_take, List.length_map] at hl
    step with entry_spec B.deref y (by simpa using hB) (by simpa using nd)
      (fun w e => by simpa using hx w (by rw [← ha, ← e, hy]; exact List.getElem_mem _)) as ⟨r, hr⟩
    step as ⟨s, hs⟩
    have : s.val.length = 3 := by rw [hs]; simp
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, bytes_append, h1, ht, hs, to_slice_val, hr]
    simp
  · rintro it it' x e h1
    simp only [order.put_attempts_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, hn, List.take_of_length_le (by simp)]⟩

theorem put_outer (W : Words64) (v : Rows') (B : alloc.vec.Vec Dg) (out : alloc.vec.Vec U8) (n : Usize)
    (hn : n.val = v.val.length) (h : v.val.length < 2 ^ 16) (h' : ∀ a ∈ partsOf v.val, a.length < 2 ^ 16)
    (hB : B.val.map (bytes ·.val) = batchesIn (partsOf v.val).flatten) (hb : B.val.length ≤ 255) (ho : out.val.length < 2 ^ 32) :
    order.put_attempts_loop1 ⟨0#usize, n⟩ out v B
      ⦃ r => bytes r.val = bytes out.val ++ (partsOf v.val).flatten.flatMap (partBytes (batchesIn (partsOf v.val).flatten)) ⦄ := by
  unfold order.put_attempts_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val =
    bytes out.val ++ ((partsOf v.val).take k).flatten.flatMap (partBytes (batchesIn (partsOf v.val).flatten))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e h1
    simp only [order.put_attempts_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have h2 := flatten_take_length (partsOf v.val) _ k.val h'
    have hmem : rowOf a ∈ partsOf v.val := by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _)
    have h3 := h' _ hmem
    have hl := congrArg List.length h1
    simp only [List.length_append, bytes_length, parts_length] at hl
    have hk' : k.val < v.val.length := by omega
    have inB : ∀ z, some z ∈ v.val[k.val].val → z.batch ∈ B.val := fun z hz => by
      rw [← List.mem_map_of_injective digest_inj, hB, batchesIn, mem_firsts]
      refine List.mem_map.2 ⟨nameId z, ?_, rfl⟩
      rw [List.reduceOption_mem_iff]
      exact List.mem_flatten.2 ⟨_, hmem, List.mem_map.2 ⟨some z, by rw [ha]; exact hz, rfl⟩⟩
    step with put_inner W v B x k a.len hk' (by simp [ha]) hb
      (by rw [hB]; exact nodup_firsts _) inB (by simp only [List.length_map, vec_len_val] at h3 ⊢; omega) as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, h1, hB, List.take_add_one, List.getElem?_eq_getElem (by simpa [partsOf] using hk')]
    simp [partsOf]
  · rintro it it' x e h1
    simp only [order.put_attempts_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h1, List.take_of_length_le (by simp [partsOf, hn])]⟩

/-- What follows the turn: the count of listed batches, their digests and the parts. -/
def listing (l : List (Option Ident)) : Bytes := le 1 (batchesIn l).length ++ (batchesIn l).flatten ++ l.flatMap (partBytes (batchesIn l))

theorem put_attempts_spec (W : Words64) (out : alloc.vec.Vec U8) (τ : Usize) (v : Rows') (h : v.val.length < 2 ^ 16)
    (h' : ∀ a ∈ partsOf v.val, a.length < 2 ^ 16) (hb : (batchesIn (partsOf v.val).flatten).length ≤ 255) (ho : out.val.length < 2 ^ 16) :
    order.put_attempts out τ v ⦃ r => bytes r.val = bytes out.val ++ (le 1 τ.val ++ listing (partsOf v.val).flatten) ⦄ := by
  have hm := Put.usize_max W
  unfold order.put_attempts
  step with batches_spec W v h h' as ⟨B, hB⟩
  have hBl : B.val.length = (batchesIn (partsOf v.val).flatten).length := by rw [← hB, List.length_map]
  step as ⟨i, hi⟩
  step as ⟨o1, e1⟩
  step as ⟨i2, hi2⟩
  have l1 : o1.val.length = out.val.length + 1 := by simp [e1]
  step as ⟨o2, e2⟩
  have l2 : o2.val.length = out.val.length + 2 := by simp [e2, e1]
  step with put_listed B o2 B.len (by simp) (by omega) as ⟨o3, e3⟩
  have l3 := congrArg List.length e3
  simp only [List.length_append, bytes_length, Naming.salts_length] at l3
  refine spec_mono (put_outer W v B o3 v.len (by simp) h h' hB (by omega) (by omega)) fun r e => ?_
  rw [e, e3, e2, e1, bytes_append, bytes_append, hB, listing, ← hBl, ← vec_len_val B, le_one_cast, le_one_cast, ← hi, ← hi2]
  simp [bytes]

theorem body_attempts (S : U32) (τ : Usize) (all : alloc.vec.Vec (alloc.vec.Vec (Option order.Name))) :
    body ⟨S, .Attempts τ all⟩ = le 1 0 ++ le 4 S.val ++ le 2 all.val.length ++ (le 1 τ.val ++ listing (partsOf all.val).flatten) := by
  simp only [body, listing, List.append_assoc]; rfl

@[step] theorem order_encode_spec (W : Words64) (o : order.Order) (h : (named o).length < 2 ^ 16) (h' : ∀ a ∈ named o, a.length < 2 ^ 16)
    (hb : (batchesOf o).length ≤ 255) : order.Order.encode o ⦃ r => bytes r.val = body o ⦄ := by
  have hm := Put.usize_max W
  unfold order.Order.encode
  have first : (match o.task with
      | order.Task.Attempts _ all => let i := alloc.vec.Vec.len all; ok (0#u8, i)
      | order.Task.Nonces count1 _ => ok (1#u8, count1)
      | order.Task.Kits count1 => ok (2#u8, count1) : Result (U8 × Usize)) ⦃ k c => k.val = kindOf o.task ∧ c.val = countOf o.task ⦄ := by
    cases o.task <;> simp [kindOf, countOf]
  step with first as ⟨k, c, hk, hc⟩
  step as ⟨y, hy⟩
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  have e0 : bytes (alloc.slice.Slice.into_vec y).val = le 1 (kindOf o.task) := by rw [← hk, le_one, hy]; rfl
  step with Naming.extend_known _ s e0 (b := le 4 o.signers.val) (by rw [hs, to_slice_val, Naming.le_four_of ha]) (by simp; omega) as ⟨o1, e1⟩
  step as ⟨i, hi⟩
  step as ⟨a1, ha1⟩
  step as ⟨s1, hs1⟩
  have two : bytes s1.val = le 2 (countOf o.task) := by
    rw [hs1, to_slice_val, ha1, toLE_bytes 2 i.bv, ← hc, hi]
    exact (congrArg (le 2) (UScalar.cast_val_eq ..)).trans (Naming.le_mod_pow 2 _)
  step with Naming.extend_known _ s1 e1 two (by simp; omega) as ⟨o2, e2⟩
  have l2 := congrArg List.length e2
  simp only [List.length_append, bytes_length, le_length] at l2
  obtain ⟨S, t⟩ := o
  cases t with
  | Attempts τ all =>
    refine spec_mono (put_attempts_spec W o2 τ all.deref (by simpa [named, partsOf] using h) (by simpa [named] using h')
      (by simpa [batchesOf, carried, named] using hb) (by omega)) fun r e => ?_
    rw [e, e2, body_attempts, deref_val]; rfl
  | Nonces n pool =>
    cases pool with
    | none => exact (spec_ok _).2 (by rw [e2]; simp [body])
    | some g =>
      step as ⟨s2, hs2⟩
      have : s2.val.length = 64 := by rw [hs2]; simp
      refine spec_mono (extend_spec o2 s2 (by omega)) fun r e => ?_
      rw [e, bytes_append, e2, hs2, to_slice_val]; rfl
  | Kits n => exact (spec_ok _).2 (by rw [e2]; simp [body])

end Refine.Serac.Proof
