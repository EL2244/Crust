import Rust.NunatakStatelessKeygen.Funs.KeygenWire
import Refine.StatelessKeygen.Proof.WriteSeeds
/-! # The writers of values, given tags and the parts of requests and replies -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp
theorem values_puts (v : Slice U32) (h : Low v.val) : Puts (keygen.wire.put_values v) (valueBytes (vals v.val)) := by
  unfold keygen.wire.put_values keygen.wire.put_values_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.number _).bind (Puts.each v.val (fun x => le 3 x.val) _ _ (by simp) ?_ ?_)).of_eq ?_
  · intro i it it' hi e
    obtain ⟨s, es, e3⟩ := low_three v.val[i.val]
    simp only [keygen.wire.put_values_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi, lift, es]
    exact (Puts.extend s).last.of_eq e3
  · intro it it' o e; simp [keygen.wire.put_values_loop.body, e]
  · simp only [valueBytes, vals, List.length_map, List.flatMap_map, Slice.len_val]
    congr 1
    exact List.flatMap_congr fun x hx => by rw [val_cast (h x hx)]
theorem vector_puts (v : alloc.vec.Vec U32) (h : Low v.val) :
    Puts (keygen.wire.put_values v.deref) (valueBytes (vals v.val)) :=
  (values_puts v.deref (by rwa [deref_val])).of_eq (by rw [deref_val])
theorem tags_puts (t : Std.Array (Std.Array U8 32#usize) 4#usize) : Puts (keygen.wire.put_tags t) (strings t.val).flatten := by
  unfold keygen.wire.put_tags keygen.wire.put_tags_loop
  refine (Puts.each t.val (bytes ·.val) _ _ (by simp [parties]) ?_ ?_).of_eq (by simp [strings, List.flatMap_def])
  · intro i it it' hi e
    simp only [keygen.wire.put_tags_loop.body, e, bind_tc_ok, uncurry_apply_pair, array_at _ i hi, lift]
    exact (Puts.array _).last
  · intro it it' o e; simp [keygen.wire.put_tags_loop.body, e]
theorem points_puts (p : Slice (alloc.vec.Vec U32)) (h : ∀ v ∈ p.val, Low v.val) :
    Puts (keygen.wire.put_points p) (counted valueBytes (vectors p.val)) := by
  unfold keygen.wire.put_points keygen.wire.put_points_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.cast _).bind (Puts.each p.val (fun x => valueBytes (vals x.val)) _ _ (by simp) ?_ ?_)).of_eq
    (by simp [vectors, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.wire.put_points_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi]
    exact (vector_puts _ (h _ (List.getElem_mem hi))).last
  · intro it it' o e; simp [keygen.wire.put_points_loop.body, e]
theorem given_puts (g : keygen.wire.Given) : Puts (keygen.wire.Given.put g) (toGiven g).bytes := by
  unfold keygen.wire.Given.put
  simp only [lift, bind_tc_ok]
  exact ((Puts.cast _).bind ((Puts.cast _).bind ((Puts.cast _).bind ((Puts.bool _).bind (Puts.string _))))).of_eq
    (by simp [Given.bytes, toGiven])
theorem givens_puts (g : Slice keygen.wire.Given) : Puts (keygen.wire.put_given g) (counted Given.bytes (g.val.map toGiven)) := by
  unfold keygen.wire.put_given keygen.wire.put_given_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.cast _).bind (Puts.each g.val (fun x => (toGiven x).bytes) _ _ (by simp) ?_ ?_)).of_eq
    (by simp [counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.wire.put_given_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi]
    exact (given_puts _).last
  · intro it it' o e; simp [keygen.wire.put_given_loop.body, e]
theorem maybe_certificate_puts (c : Option keygen.seeds.Certificate) :
    Puts (keygen.wire.put_certificate c) (flagged Certificate.bytes (c.map toCertificate)) := by
  unfold keygen.wire.put_certificate
  cases c with
  | none => exact Puts.push 0#u8
  | some c => exact (Puts.push 1#u8).bind (certificate_puts c)
theorem list_request_puts (k : U8) (L : alloc.vec.Vec keygen.seeds.Header) (d : Slice (keygen.seeds.Header × keygen.seeds.Item))
    (f : Slice keygen.seeds.Forward) (w : Slice engine.Window) : Puts (keygen.wire.encode_list k L d f w)
      (n1 k.val ++ listBytes (toList L) (toDeals d.val) (f.val.map toForward) (w.val.map toWindow)) := by
  unfold keygen.wire.encode_list keygen.wire.encode_list_loop0 keygen.wire.encode_list_loop1
  simp only [lift, bind_tc_ok]
  refine ((Puts.push _).bind ((list_puts _).bind ((Puts.cast _).bind
    ((Puts.each d.val (fun x => (toHeader x.1).bytes ++ (toItem x.2).bytes) _ _ (by simp) ?_ ?_).bind ((Puts.cast _).bind
    ((Puts.each f.val (fun x => (toForward x).bytes) _ _ (by simp) ?_ ?_).bind (windows_puts w))))))).of_eq
    (by simp [listBytes, toDeals, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.wire.encode_list_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi]
    rcases d.val[i.val] with ⟨h, x⟩
    exact (header_puts h).bindTo (item_puts x).last
  · intro it it' o e; simp [keygen.wire.encode_list_loop0.body, e]
  · intro i it it' hi e
    simp only [keygen.wire.encode_list_loop1.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi]
    exact (forward_puts _).last
  · intro it it' o e; simp [keygen.wire.encode_list_loop1.body, e]
theorem cubes_puts (c) (l : Slice (Usize × alloc.vec.Vec U32 × Std.Array U8 32#usize)) (h : ∀ x ∈ l.val, Low x.2.1.val) :
    Puts (keygen.wire.encode_cubes c l) (Step.cubes (toSigs c) (l.val.map toEnds)).bytes := by
  unfold keygen.wire.encode_cubes keygen.wire.encode_cubes_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.push 8#u8).bind ((sigs_puts _).bind ((Puts.cast _).bind
    (Puts.each l.val (fun x => n1 x.1.val ++ (valueBytes (vals x.2.1.val) ++ bytes x.2.2.val)) _ _ (by simp) ?_ ?_)))).of_eq
    (by simp [Step.bytes, toEnds, counted, List.flatMap_map])
  · intro i it it' hi e
    have low := h _ (List.getElem_mem hi)
    simp only [keygen.wire.encode_cubes_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi, lift]
    revert low
    rcases l.val[i.val] with ⟨j, v, a⟩
    exact fun low => (Puts.cast j).bindTo ((vector_puts v low).bindTo (Puts.array a).last)
  · intro it it' o e; simp [keygen.wire.encode_cubes_loop.body, e]
theorem ends_puts (l : Slice (Usize × engine.Proof × Std.Array U8 32#usize × Option (alloc.vec.Vec U8)))
    (h : ∀ x ∈ l.val, Low x.2.1.nu.val ∧ ∀ y ∈ x.2.1.rounds.val, Low y.val) :
    Puts (keygen.wire.encode_ends l) (Step.ends (l.val.map toShown)).bytes := by
  unfold keygen.wire.encode_ends keygen.wire.encode_ends_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.push 6#u8).bind ((Puts.cast _).bind (Puts.each l.val (fun x => n1 x.1.val ++ ((toProof x.2.1).bytes ++
    (bytes x.2.2.1.val ++ flagged id (x.2.2.2.map (bytes ·.val))))) _ _ (by simp) ?_ ?_))).of_eq
    (by simp [Step.bytes, toShown, counted, List.flatMap_map])
  · intro i it it' hi e
    have low := h _ (List.getElem_mem hi)
    simp only [keygen.wire.encode_ends_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi, lift]
    revert low
    rcases l.val[i.val] with ⟨j, p, a, _ | s⟩
    · exact fun low => (Puts.cast j).bindTo ((proof_puts p low.1 low.2).bindTo ((Puts.array a).bindTo (Puts.push 0#u8).last))
    · exact fun low => (Puts.cast j).bindTo ((proof_puts p low.1 low.2).bindTo ((Puts.array a).bindTo
        ((Puts.push 1#u8).bindTo (Puts.vec s).last)))
  · intro it it' o e; simp [keygen.wire.encode_ends_loop.body, e]
theorem opening_puts (k : U8) (v : Usize × alloc.vec.Vec U32) (t) (h : Low v.2.val) :
    Puts (keygen.wire.encode_opening k v t) (n1 k.val ++ n1 v.1.val ++ valueBytes (vals v.2.val) ++ (strings t.val).flatten) := by
  obtain ⟨j, v⟩ := v
  unfold keygen.wire.encode_opening
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  exact ((Puts.push _).bind ((Puts.cast _).bind ((vector_puts v h).bind (tags_puts t)))).of_eq (by simp)
theorem mark_puts (x : Option (alloc.vec.Vec keygen.seeds.Header × keygen.seeds.Certificate)) : Puts (keygen.wire.put_mark x)
    (flagged (fun y => y.1.bytes ++ y.2.bytes) (x.map fun y => (toList y.1, toCertificate y.2))) := by
  unfold keygen.wire.put_mark
  rcases x with _ | ⟨L, c⟩
  · exact Puts.push 0#u8
  · exact (Puts.push 1#u8).bind ((list_puts L).bind (certificate_puts c))
theorem shown_list_puts (x : Option (alloc.vec.Vec keygen.seeds.Header × alloc.vec.Vec (Usize × alloc.vec.Vec U8))) :
    Puts (keygen.wire.put_shown_list x) (flagged (fun y => y.1.bytes ++ y.2.bytes) (x.map fun y => (toList y.1, toSigs y.2))) := by
  unfold keygen.wire.put_shown_list
  rcases x with _ | ⟨L, c⟩
  · exact Puts.push 0#u8
  · exact (Puts.push 1#u8).bind ((list_puts L).bind (sigs_puts c))
theorem last_shown_puts (x : Option (alloc.vec.Vec keygen.seeds.Header × alloc.vec.Vec (alloc.vec.Vec U32) ×
    alloc.vec.Vec (Usize × alloc.vec.Vec U8))) (h : ∀ y ∈ x, ∀ v ∈ y.2.1.val, Low v.val) : Puts (keygen.wire.put_last x)
      (flagged (fun y => y.1.bytes ++ counted valueBytes y.2.1 ++ y.2.2.bytes)
        (x.map fun y => (toList y.1, vectors y.2.1.val, toSigs y.2.2))) := by
  unfold keygen.wire.put_last keygen.wire.put_last_loop
  rcases x with _ | ⟨L, r, c⟩
  · exact Puts.push 0#u8
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  refine ((Puts.push 1#u8).bind ((list_puts L).bind ((Puts.cast _).bind
    ((Puts.each r.val (fun x => valueBytes (vals x.val)) _ _ (by simp) ?_ ?_).bind (sigs_puts c))))).of_eq
    (by simp [flagged, vectors, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.wire.put_last_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi]
    exact (vector_puts _ (h _ rfl _ (List.getElem_mem hi))).last
  · intro it it' o e; simp [keygen.wire.put_last_loop.body, e]
theorem pairs_puts (k : U8) (m : Slice (Usize × Usize)) :
    Puts (keygen.wire.put_pairs k m) (n1 k.val ++ counted (fun x => n1 x.1 ++ n1 x.2) (toPairs m.val)) := by
  unfold keygen.wire.put_pairs keygen.wire.put_pairs_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.push _).bind ((Puts.cast _).bind (Puts.each m.val (fun x => n1 x.1.val ++ n1 x.2.val) _ _ (by simp) ?_ ?_))).of_eq
    (by simp [toPairs, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.wire.put_pairs_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi, lift]
    rcases m.val[i.val] with ⟨a, b⟩
    exact (Puts.cast a).bindTo (Puts.cast b).last
  · intro it it' o e; simp [keygen.wire.put_pairs_loop.body, e]
theorem provers_puts (p : Slice Usize) : Puts (keygen.wire.put_provers p) (n1 8 ++ counted n1 (nats p.val)) := by
  unfold keygen.wire.put_provers keygen.wire.put_provers_loop
  simp only [lift, bind_tc_ok]
  refine ((Puts.push 8#u8).bind ((Puts.cast _).bind (Puts.each p.val (fun x => n1 x.val) _ _ (by simp) ?_ ?_))).of_eq
    (by simp [nats, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [keygen.wire.put_provers_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i hi, lift]
    exact (Puts.cast _).last
  · intro it it' o e; simp [keygen.wire.put_provers_loop.body, e]
theorem tagged_vector_puts (k : U8) (v : alloc.vec.Vec U32) (t) (h : Low v.val) :
    Puts (keygen.wire.put_vector k v.deref t) (n1 k.val ++ valueBytes (vals v.val) ++ (strings t.val).flatten) := by
  unfold keygen.wire.put_vector
  exact ((Puts.push _).bind ((vector_puts v h).bind (tags_puts t))).of_eq (by simp)

/-! ## Lengths -/

theorem vector_le {v : alloc.vec.Vec U32} (h : GoodVector v) : (valueBytes (vals v.val)).length ≤ 49156 := by
  have := h.2; rw [valueBytes_length, vals_length]; omega
theorem vectors_le {p : List (alloc.vec.Vec U32)} {n : ℕ} (hl : p.length ≤ n) (h : ∀ v ∈ p, GoodVector v) :
    (counted valueBytes (vectors p)).length ≤ 1 + 49156 * n :=
  counted_le (by simpa [vectors] using hl) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact vector_le (h a ha)
theorem tags_length (t : Std.Array (Std.Array U8 32#usize) 4#usize) : (strings t.val).flatten.length = 128 := by
  simp [strings, List.length_flatten, Function.comp_def]
theorem Given.Fits.length_le {g : Given} (h : g.Fits) : g.bytes.length ≤ 131080 := by
  have := h.2.2.2; simp only [Given.bytes, bit, str4, List.length_append, le_length]; omega
theorem givens_le {g : List keygen.wire.Given} (h : GoodGiven g) : (counted Given.bytes (g.map toGiven)).length ≤ 1572961 :=
  counted_le (n := 131080) (m := 12) (by simpa using h.1) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (h.2 a ha).length_le
theorem proof_le {p : engine.Proof} (h : GoodProof p) : (toProof p).bytes.length ≤ 2449 := by
  have := h.2.1; rw [Proof.bytes_length]; simp [toProof]; omega

end Refine.StatelessKeygen
