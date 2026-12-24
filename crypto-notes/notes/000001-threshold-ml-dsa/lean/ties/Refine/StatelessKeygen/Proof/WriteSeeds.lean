import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
import Refine.StatelessKeygen.Proof.WriteBase
/-! # The writers of signatures, hellos, items, headers, lists, forwards, complaints and certificates -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow

theorem others_flatMap (a : ℕ) (f : ℕ → Bytes) :
    (others a a).flatMap f = (List.range 4).flatMap fun j => if j = a then [] else f j := by
  unfold others
  induction List.range 4 with
  | nil => rfl
  | cons x l ih => by_cases h : x = a <;> simp [h, ← ih]
/-- A loop over the four places whose turn j appends f j, apart from the turn a. -/
theorem Puts.others (a : Usize) (f : ℕ → Bytes)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (hs : ∀ (i : Usize) it it', i.val < 4 → i ≠ a → nextOf it = ok (some i, it') →
      PutsTo (fun o => cont (it', o)) (fun o => body (it, o)) (f i.val))
    (ha : ∀ it it' o, nextOf it = ok (some a, it') → body (it, o) = ok (cont (it', o)))
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (done o)) :
    Puts (fun o => Std.loop body (⟨0#usize, params.PARTIES⟩, o)) ((others a.val a.val).flatMap f) := by
  refine (Puts.range body (fun j => if j = a.val then [] else f j) _ (fun i it it' hi e => ?_) hd).of_eq
    (by rw [parties, others_flatMap])
  by_cases h : i = a
  · subst h
    simp only [ha _ _ _ e, if_true]
    exact .done _
  · rw [if_neg fun c => h (UScalar.eq_of_val_eq c)]
    exact hs i it it' (parties ▸ hi) h e
theorem map_at {α : Type} (f : α → Bytes) {l : List α} {i : ℕ} (h : i < l.length) : (l.map f)[i]! = f l[i] := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_map]
theorem into_vec_val {α : Type} (s : Slice α) : (alloc.slice.Slice.into_vec s).val = s.val := rfl
theorem Puts.bool (b : Bool) : Puts (alloc.vec.Vec.push · (UScalar.cast_fromBool .U8 b)) (bit b) :=
  (Puts.push _).of_eq (by cases b <;> rfl)
theorem Puts.fresh {f x} (h : Puts f x) (hx : x.length ≤ Usize.max) :
    f (alloc.vec.Vec.new U8) ⦃ r => bytes r.val = x ⦄ := by
  simpa using h (alloc.vec.Vec.new U8) (by simpa using hx)

theorem sigs_puts (s : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) : Puts (keygen.wire.put_sigs s) (toSigs s).bytes := by
  unfold keygen.wire.put_sigs keygen.wire.put_sigs_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.cast _).bind (Puts.each s.val (fun x => n1 x.1.val ++ bytes x.2.val) _ _ (by simp) ?_ ?_)).of_eq
    (by simp [Sigs.bytes, toSigs, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.wire.put_sigs_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi, lift]
    rcases s.val[i.val] with ⟨j, v⟩
    exact (Puts.cast j).bindTo (Puts.vec v).last
  · intro it it' o e; simp [keygen.wire.put_sigs_loop.body, e]
theorem certificate_puts (c : keygen.seeds.Certificate) : Puts (keygen.seeds.Certificate.put c) (toCertificate c).bytes := by
  unfold keygen.seeds.Certificate.put
  exact ((sigs_puts _).bind ((Puts.vec _).bind (Puts.vec _))).of_eq (by simp [Certificate.bytes, toCertificate])
theorem hello_body_bytes (d : U8) (keys : Std.Array (alloc.vec.Vec U8) 4#usize) (j : Usize)
    (h : 1 + (apart j.val (owned keys.val)).length ≤ Usize.max) :
    keygen.seeds.Hello.body d keys j ⦃ r => bytes r.val = n1 d.val ++ apart j.val (owned keys.val) ⦄ := by
  unfold keygen.seeds.Hello.body keygen.seeds.Hello.body_loop
  simp only [lift, bind_tc_ok]
  refine spec_mono (Puts.others j ((owned keys.val)[·]!) _ ?_ ?_ ?_ _ (by rw [into_vec_val]; exact h)) fun r e => ?_
  · intro i it it' hi ne e
    have li : i.val < keys.val.length := by simpa using hi
    simp only [keygen.seeds.Hello.body_loop.body, e, bind_tc_ok, uncurry_apply_pair, bne_iff_ne, ne_eq, ne, not_false_eq_true,
      if_true, array_at _ i li]
    exact (Puts.vec _).last.of_eq (by rw [owned, map_at _ li])
  · intro it it' o e; simp [keygen.seeds.Hello.body_loop.body, e]
  · intro it it' o e; simp [keygen.seeds.Hello.body_loop.body, e]
  · rw [e, one_byte, into_vec_val]; rfl
theorem hello_puts (h : keygen.seeds.Hello) : Puts (keygen.seeds.Hello.put h) (toHello h).bytes := fun o ho => by
  obtain ⟨v, ev, e⟩ := spec_imp_exists (hello_body_bytes h.draw h.keys h.from (by
    simp only [Hello.bytes, Hello.body, toHello, List.length_append, le_length] at ho; omega))
  unfold keygen.seeds.Hello.put
  simp only [lift, bind_tc_ok, ev]
  exact ((Puts.cast _).bind ((Puts.vec v).bind (Puts.vec _))).of_eq (by simp [Hello.bytes, Hello.body, toHello, e]) o ho
theorem item_puts (x : keygen.seeds.Item) : Puts (keygen.seeds.Item.put x) (toItem x).bytes := by
  unfold keygen.seeds.Item.put
  simp only [lift, bind_tc_ok]
  exact ((Puts.cast _).bind ((Puts.array _).bind ((Puts.vec _).bind (Puts.string _)))).of_eq (by simp [Item.bytes, toItem])
theorem header_puts (h : keygen.seeds.Header) : Puts (keygen.seeds.Header.put h) (toHeader h).bytes := by
  unfold keygen.seeds.Header.put keygen.seeds.Header.put_loop0 keygen.seeds.Header.put_loop1
  simp only [lift, bind_tc_ok]
  refine ((Puts.cast _).bind ((Puts.push _).bind ((Puts.others h.from ((strings h.table.val)[·]!) _ ?_ ?_ ?_).bind
    ((Puts.cast _).bind ((Puts.each h.hashes.val (bytes ·.val) _ _ (by simp) ?_ ?_).bind (Puts.vec _)))))).of_eq
    (by simp [Header.bytes, toHeader, counted, apart, strings, List.flatMap_map])
  · intro i it it' hi ne e
    have li : i.val < h.table.val.length := by simpa using hi
    simp only [keygen.seeds.Header.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair, bne_iff_ne, ne_eq, ne, not_false_eq_true,
      if_true, array_at _ i li, lift]
    exact (Puts.array _).last.of_eq (by rw [strings, map_at _ li])
  · intro it it' o e; simp [keygen.seeds.Header.put_loop0.body, e]
  · intro it it' o e; simp [keygen.seeds.Header.put_loop0.body, e]
  · intro i it it' hi e
    simp only [keygen.seeds.Header.put_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi, lift]
    exact (Puts.array _).last
  · intro it it' o e; simp [keygen.seeds.Header.put_loop1.body, e]
theorem list_puts (l : alloc.vec.Vec keygen.seeds.Header) : Puts (keygen.seeds.put_list l) (toList l).bytes := by
  unfold keygen.seeds.put_list keygen.seeds.put_list_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.cast _).bind (Puts.each l.val (fun x => (toHeader x).bytes) _ _ (by simp) ?_ ?_)).of_eq
    (by simp [Listed.bytes, toList, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.seeds.put_list_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi]
    exact (header_puts _).last
  · intro it it' o e; simp [keygen.seeds.put_list_loop.body, e]
theorem dealing_puts (d : keygen.seeds.Dealing) :
    Puts (keygen.seeds.Dealing.put d) ((toHeader d.header).bytes ++ counted Item.bytes (d.items.val.map toItem)) := by
  unfold keygen.seeds.Dealing.put keygen.seeds.Dealing.put_loop
  simp only [lift, bind_tc_ok]
  refine ((header_puts _).bind ((Puts.cast _).bind (Puts.each d.items.val (fun x => (toItem x).bytes) _ _ (by simp) ?_ ?_))).of_eq
    (by simp [counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.seeds.Dealing.put_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi]
    exact (item_puts _).last
  · intro it it' o e; simp [keygen.seeds.Dealing.put_loop.body, e]
theorem forward_puts (w : keygen.seeds.Forward) : Puts (keygen.seeds.Forward.put w) (toForward w).bytes := by
  unfold keygen.seeds.Forward.put
  simp only [lift, bind_tc_ok]
  exact ((Puts.cast _).bind ((Puts.array _).bind ((item_puts _).bind (Puts.vec _)))).of_eq (by simp [Forward.bytes, toForward])
theorem complaint_puts (c : keygen.seeds.Complaint) (h : c.header.isSome ∨ c.forward.isSome) :
    Puts (keygen.seeds.Complaint.put c) (toComplaint c).bytes := by
  unfold keygen.seeds.Complaint.put
  simp only [lift, bind_tc_ok]
  rcases c with ⟨j, i, _ | g, _ | s, x, seed⟩
  · simp at h
  · exact ((Puts.cast _).bind ((Puts.cast _).bind (((Puts.push 1#u8).bind (Puts.vec s)).bind
      ((item_puts _).bind (Puts.array _))))).of_eq (by simp [Complaint.bytes, toComplaint])
  all_goals exact ((Puts.cast _).bind ((Puts.cast _).bind (((Puts.push 0#u8).bind (header_puts g)).bind
      ((item_puts _).bind (Puts.array _))))).of_eq (by simp [Complaint.bytes, toComplaint])

/-! ## Lengths -/

theorem apart_le {i n : ℕ} {l : List Bytes} (h : ∀ j < 4, l[j]!.length ≤ n) : (apart i l).length ≤ 4 * n := by
  have := length_flatMap_le (l := others i i) (f := (l[·]!)) (n := n) fun j hj => h j (by simp [others] at hj; omega)
  have : (others i i).length ≤ 4 := (List.length_filter_le ..).trans (by simp)
  unfold apart; nlinarith
theorem Sigs.Fits.length_le {s : Sigs} (h : s.Fits) : s.bytes.length ≤ 13241 :=
  counted_le (n := 3310) h.1 fun x hx => by simp [(h.2 x hx).2]
theorem Certificate.Fits.length_le {c : Certificate} (h : c.Fits) : c.bytes.length ≤ 18502 := by
  have := h.1.length_le
  simp only [Certificate.bytes, List.length_append, h.2.1, h.2.2]; omega
theorem Hello.Fits.length_le {x : Hello} (h : x.Fits) : x.bytes.length ≤ 9583 := by
  have := apart_le (i := x.src) (n := 1568) fun j hj => by rw [h.2.1 j hj]; split <;> omega
  simp only [Hello.bytes, Hello.body, List.length_append, le_length, h.2.2]; omega
theorem item_le {x : keygen.seeds.Item} (h : (toItem x).Fits) : (toItem x).bytes.length ≤ 1893 := by
  have := h.2.1; have := h.2.2
  simp only [Item.bytes, str4, List.length_append, le_length] at *
  simp [toItem] at *; omega
theorem header_le {x : keygen.seeds.Header} (h : (toHeader x).Fits) : (toHeader x).bytes.length ≤ 3760 := by
  have := apart_le (i := (toHeader x).src) (l := (toHeader x).table) (n := 64) fun j hj => by
    simp only [toHeader, strings]; rw [map_at _ (show j < x.table.val.length by simpa using hj)]; simp
  have := counted_le (f := id) (n := 64) h.2.1 fun y hy => by
    simp only [toHeader, strings, List.mem_map] at hy; obtain ⟨a, -, rfl⟩ := hy; simp
  simp only [Header.bytes, List.length_append, le_length, h.2.2]; omega
theorem list_le {l : alloc.vec.Vec keygen.seeds.Header} (h : (toList l).Fits) : (toList l).bytes.length ≤ 15041 :=
  counted_le (n := 3760) h.1 fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact header_le (h.2 _ hx)
theorem forward_le {w : keygen.seeds.Forward} (h : (toForward w).Fits) : (toForward w).bytes.length ≤ 5267 := by
  have : (toForward w).item.bytes.length ≤ 1893 := item_le h.2.1
  have e : (toForward w).list.length = 64 := by simp [toForward]
  simp only [Forward.bytes, List.length_append, le_length, h.2.2, e]; omega
theorem complaint_le {c : keygen.seeds.Complaint} (h : GoodComplaint c) :
    (c.header.isSome ∨ c.forward.isSome) ∧ (toComplaint c).bytes.length ≤ 5720 := by
  rcases c with ⟨j, i, _ | g, _ | s, x, seed⟩ <;> obtain ⟨-, -, hx, h⟩ := h <;> have := item_le hx <;>
    simp only [Complaint.bytes, toComplaint, List.length_append, le_length, Option.elim, Sum.elim_inl, Sum.elim_inr,
      Function.comp, bytes_length] at *
  · simp; omega
  · have := header_le h; simp; omega

end Refine.StatelessKeygen
