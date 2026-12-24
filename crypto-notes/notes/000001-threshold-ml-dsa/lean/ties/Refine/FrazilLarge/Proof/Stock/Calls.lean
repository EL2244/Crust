import Refine.FrazilLarge.Statement.Stock
import Refine.Frazil.Proof.Stock
/-! # The calls on the stock -/
noncomputable section
namespace Refine.FrazilLarge.Stock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.stock (Held)
open Refine.Frazil.Shelf (index_eq index_eq' remove_eq succ_eq findIdx_take bytes_eq)

theorem begins_eq (d : Array U8 64#usize) (first : Slice U8) (h : first.val.length ≤ 64) :
    stock.begins d first = ok (decide (bytes first.val <+: bytes d.val)) := by
  refine (spec_imp_exists (m := stock.begins d first) (P := fun r => r = decide (bytes first.val <+: bytes d.val)) ?_).elim fun _ h => h.2 ▸ h.1
  unfold stock.begins
  step as ⟨s, hs⟩
  rw [slice_eq, spec_ok, decide_eq_decide, List.prefix_iff_eq_take, bytes_length, ← bytes_take, bytes_inj, hs, eq_comm]
  simp [List.slice]
@[step] theorem begins_spec (d : Digest) (first : Slice U8) (h : first.val.length ≤ 64) :
    stock.begins d first ⦃ r => (r = true ↔ bytes first.val <+: bytes d.val) ⦄ := by simp [begins_eq d first h]
theorem batch_lt {m : Store} {first b} (h : m.batch first = some b) : b < m.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
@[step] theorem batch_spec (s : stock.Stock) (first : Slice U8) (h : first.val.length ≤ 64) :
    stock.Stock.batch s first ⦃ r => r.map (·.val) = Store.batch s.val (bytes first.val) ⦄ := by
  unfold stock.Stock.batch stock.Stock.batch_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) = Store.batch (s.val.take k) (bytes first.val)) _ _ _ _ (by simp)
    (by simp [Store.batch]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < s.val.length := by simpa using hi
    simp only [stock.Stock.batch_loop.body, e, bind_tc_ok, begins_eq _ _ h, Store.batch] at ho ⊢
    rw [findIdx_take _ _ _ hi, ← ho]
    cases o with
    | some x => simp
    | none => by_cases c : bytes first.val <+: bytes s.val[i.val].digest.val <;> simp [c, index_eq' _ _ hi]
  · intro it it' o e ho
    simpa [stock.Stock.batch_loop.body, e] using ho

/-- A loop that adds one at place c for each item that meets p. -/
theorem count_loop {T : Type} (v : alloc.vec.Vec T) (p : T → Bool) (c : Usize) (hc : c.val < 2)
    (body : core.ops.range.Range Usize × Array Usize 2#usize → Result (ControlFlow (core.ops.range.Range Usize × Array Usize 2#usize) (Array Usize 2#usize)))
    (hb : ∀ it out, body (it, out) = do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (done out)
      | some i =>
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
        let i1 ← lift (UScalar.cast_fromBool .Usize (p x))
        let i2 ← Array.index_usize out c
        let i3 ← i2 + i1
        let a ← Array.update out c i3
        ok (cont (it', a)))
    (out : Array Usize 2#usize) (h0 : (nats out.val)[c.val]! = 0) :
    loop body (⟨0#usize, alloc.vec.Vec.len v⟩, out) ⦃ r => nats r.val = (nats out.val).set c.val (v.val.countP p) ⦄ := by
  have hl : (nats out.val).length = 2 := by simp
  refine index_loop _ (fun k (a : Array Usize 2#usize) => nats a.val = (nats out.val).set c.val ((v.val.take k).countP p)) _ _ _ _ (by simp)
    (by simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.countP_nil]; rw [← h0, getElem!_pos _ _ (by omega)]; simp) ?_ ?_
  · intro i it it' a hi e ha
    have hi : i.val < v.val.length := by simpa using hi
    have hv := v.property
    have hle : (v.val.take i.val).countP p ≤ i.val := List.countP_le_length.trans (by simp)
    have hac : (a.val[c.val]'(by simpa using hc)).val = (v.val.take i.val).countP p := by
      have := congrArg (·[c.val]?) ha
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show c.val < a.val.length by simpa using hc), Option.map_some] at this
      rw [List.getElem?_set_self (by simpa using hc)] at this
      exact Option.some.inj this
    simp only [hb, e, bind_tc_ok, lift]
    have hx : (UScalar.cast_fromBool .Usize (p v.val[i.val])).val = if p v.val[i.val] then 1 else 0 := by
      cases p v.val[i.val] <;> simp
    step as ⟨x, hx0⟩
    subst hx0
    step as ⟨i2, h2⟩
    have h2' : i2.val = (v.val.take i.val).countP p := by rw [h2]; simpa using hac
    have hs : i2.val + (UScalar.cast_fromBool .Usize (p v.val[i.val])).val ≤ Usize.max := by split at hx <;> omega
    step as ⟨i3, h3⟩
    step as ⟨a', h4⟩
    refine ⟨_, rfl, ?_⟩
    rw [h4, List.take_succ_eq_append_getElem hi, List.countP_append]
    simp only [nats, Array.set_val_eq, List.map_set] at ha ⊢
    rw [ha, List.set_set, h3, h2', hx]
    simp [List.countP_cons]
  · intro it it' a e ha
    simpa [hb, e] using ha

@[step] theorem count_spec (s : stock.Stock) (b : Usize) (hb : b.val < s.val.length) :
    stock.Stock.count s b ⦃ r => nats r.val = counts s.val[b.val] ⦄ := by
  unfold stock.Stock.count stock.Stock.count_loop0 stock.Stock.count_loop1
  simp only [index_eq _ _ hb, bind_tc_ok]
  refine spec_bind (count_loop _ (·.isSome) 0#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop0.body]; rfl) _ (by simp [nats])) fun a ha => ?_
  refine spec_mono (count_loop _ (·.isSome) 1#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop1.body]; rfl) _ (by rw [ha]; simp [nats])) fun r hr => ?_
  rw [hr, ha]
  simp [counts, nats]
theorem zeros_eq (a : Array Usize 2#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a (Array.repeat 2#usize 0#usize) =
    ok (decide (nats a.val = [0, 0])) := by
  obtain ⟨x, y, h⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  simp [core.array.equality.PartialEqArray.eq, h, nats, List.allM, UScalar.eq_equiv]
  by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> simp [hx, hy] <;> rfl
theorem lent_eq (lent : Slice Digest) (d : Digest) : core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) lent d =
    ok (decide (bytes d.val ∈ lent.val.map (bytes ·.val))) := by
  rw [contains_eq _ fun x y => (array_eq x y).trans (by congr)]
  simp only [List.mem_map, bytes_eq, exists_eq_right]
  congr
@[step] theorem sweep_spec (s : stock.Stock) (lent : Slice Digest) :
    stock.Stock.sweep s lent ⦃ r => r.val = Store.sweep s.val (lent.val.map (bytes ·.val)) ⦄ := by
  generalize hL : lent.val.map (bytes ·.val) = L
  unfold stock.Stock.sweep stock.Stock.sweep_loop
  refine spec_bind (Pₘ := fun r => r.val = Store.sweep s.val L) ?_ fun _ h => by simpa using h
  refine loop.spec_decr_nat (fun x => x.1.val.length - x.2.val) (fun x => x.2.val ≤ x.1.val.length ∧
    x.1.val.take x.2.val ++ Store.sweep (x.1.val.drop x.2.val) L = Store.sweep s.val L) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨q, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold stock.Stock.sweep_loop.body
  by_cases c : i.val < q.val.length
  · have c' : i < alloc.vec.Vec.len q := by scalar_tac
    obtain ⟨a, e, ha⟩ := spec_imp_exists (count_spec q i c)
    obtain ⟨w, ew, hw⟩ := remove_eq Global q i c
    obtain ⟨j, ej, hj⟩ := succ_eq i c q.property
    rw [List.drop_eq_getElem_cons c, Store.sweep, List.filter_cons] at h2
    simp only [if_pos c', e, bind_tc_ok, zeros_eq, ha, ew, ej, index_eq _ _ c, lent_eq, hL, decide_eq_true_eq, uncurry_apply_pair] at h2 ⊢
    have keep (z : counts q.val[i.val] ≠ [0, 0] ∨ bytes q.val[i.val].digest.val ∈ L) : j.val ≤ q.val.length ∧
        q.val.take j.val ++ Store.sweep (q.val.drop j.val) L = Store.sweep s.val L := by
      rw [if_pos (by exact z)] at h2
      rw [hj, List.take_succ_eq_append_getElem c, List.append_assoc]
      exact ⟨by omega, h2⟩
    split <;> rename_i z
    · split <;> rename_i y
      · exact (spec_ok _).2 ⟨keep (.inr y), by dsimp only; omega⟩
      · rw [if_neg (by simp [z, y])] at h2
        refine (spec_ok _).2 ?_
        simp only [hw]
        have hl := List.length_eraseIdx_of_lt c
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [List.eraseIdx_eq_take_drop_succ, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
        exact h2
    · exact (spec_ok _).2 ⟨keep (.inl z), by dsimp only; omega⟩
  · have c' : ¬ i < alloc.vec.Vec.len q := by scalar_tac
    simp only [if_neg c', spec_ok]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)] at h2
    simpa [Store.sweep] using h2
@[step] theorem default_spec : stock.Stock.Insts.CoreDefaultDefault.default ⦃ s => s.val = [] ⦄ := by
  simp [stock.Stock.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]

end Refine.FrazilLarge.Stock
