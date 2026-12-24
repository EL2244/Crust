import Refine.Frazil.Statement.Stock
import Rust.Std.Spec
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical
open frazil.stock (Held Ready Mark)

namespace Shelf
variable {T : Type}
theorem index_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e]
theorem index_mut_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index, e]
theorem index_eq' (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val] := by
  rw [← alloc.vec.Vec.index_slice_index, index_eq v i h]
theorem index_mut_eq' (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  rw [← alloc.vec.Vec.index_mut_slice_index, index_mut_eq v i h]
theorem slice_index_eq (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  exact e
theorem push_eq (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
theorem remove_eq (A : Type) (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    ∃ w, alloc.vec.Vec.remove A v i = ok (v.val[i.val], w) ∧ w.val = v.val.eraseIdx i.val := by
  refine ⟨_, by rw [alloc.vec.Vec.remove, List.getElem?_eq_getElem h], by simp⟩
theorem succ_eq (i : Usize) {n : ℕ} (h : i.val < n) (hn : n ≤ Usize.max) : ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, e, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j, e, by simpa using hj⟩
theorem vec_ext {a b : alloc.vec.Vec T} (h : a.val = b.val) : a = b := by
  exact alloc.vec.Vec.ext _ _ h
@[simp] theorem alter_val (v : alloc.vec.Vec T) (i : ℕ) (f : T → T) : (alter v i f).val = v.val.modify i f := by simp [alter]
theorem set_eq_alter (v : alloc.vec.Vec T) (i : Usize) (f : T → T) (h : i.val < v.val.length) : v.set i (f v.val[i.val]) = alter v i.val f :=
  vec_ext (by simp [List.modify_eq_set_get _ h])
theorem alter_out (v : alloc.vec.Vec T) (i : ℕ) (f : T → T) (h : v.val.length ≤ i) : alter v i f = v :=
  vec_ext (by simp [List.modify_eq_self h])
theorem bytes_eq {N : Usize} {a b : Array U8 N} : bytes a.val = bytes b.val ↔ a = b :=
  ⟨fun h => Aeneas.Std.Array.ext _ _ (bytes_injective h), fun h => h ▸ rfl⟩
theorem ident_inj {a b : view.Name} : ident a = ident b ↔ a = b := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  simp only [ident, Prod.mk.injEq, bytes_eq, view.Name.mk.injEq, UScalar.eq_equiv]
theorem mark_eq (a b : Mark) : stock.Mark.Insts.CoreCmpPartialEqMark.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [stock.Mark.Insts.CoreCmpPartialEqMark.eq, read_discriminant, stock.Mark.read_discriminant]
theorem mark_ne (a b : Mark) : core.cmp.PartialEq.ne.trait_default stock.Mark.Insts.CoreCmpPartialEqMark a b = ok (!decide (a = b)) :=
  ne_of_eq _ (mark_eq a b)
theorem begins_eq (d : Array U8 64#usize) (first : Slice U8) (h : first.val.length ≤ 64) :
    stock.begins d first = ok (decide (bytes first.val <+: bytes d.val)) := by
  refine (spec_imp_exists (m := stock.begins d first) (P := fun r => r = decide (bytes first.val <+: bytes d.val)) ?_).elim fun _ h => h.2 ▸ h.1
  unfold stock.begins
  step as ⟨s, hs⟩
  rw [slice_eq, spec_ok, decide_eq_decide, List.prefix_iff_eq_take, bytes_length, ← bytes_take, bytes_inj, hs, eq_comm]
  simp [List.slice]
theorem batch_lt {m : Store} {first b} (h : m.batch first = some b) : b < m.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem findIdx_take {α : Type} (p : α → Bool) (l : List α) (i : ℕ) (h : i < l.length) :
    (l.take (i + 1)).findIdx? p = ((l.take i).findIdx? p).or (if p l[i] then some i else none) := by
  rw [List.take_succ_eq_append_getElem h, List.findIdx?_append]
  simp [List.findIdx?_cons, Nat.min_eq_left h.le]
end Shelf
open Shelf

@[step] theorem batch_spec (s : stock.Stock) (first : Slice U8) (h : first.val.length ≤ 64) :
    stock.Stock.batch s first ⦃ r => r.map (·.val) = Store.batch s.val (bytes first.val) ⦄ := by
  unfold stock.Stock.batch stock.Stock.batch_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) = Store.batch (s.val.take k) (bytes first.val)) _ _ _ _ (by simp)
    (by simp [Store.batch]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < s.val.length := by simpa using hi
    simp only [stock.Stock.batch_loop.body, e, bind_tc_ok, index_eq _ _ hi, begins_eq _ _ h, Store.batch] at ho ⊢
    rw [findIdx_take _ _ _ hi, ← ho]
    cases o with
    | some x => simp
    | none => by_cases c : bytes first.val <+: bytes s.val[i.val].digest.val <;> simp [c, index_eq' _ _ hi]
  · intro it it' o e ho
    simpa [stock.Stock.batch_loop.body, e] using ho

theorem batch_name (s : stock.Stock) (x : view.Name) : ∃ o, stock.Stock.batch s x.batch.to_slice = ok o ∧
    o.map (·.val) = Store.batch s.val (ident x).1 := by
  simpa [ident] using spec_imp_exists (batch_spec s x.batch.to_slice (by simp))

theorem get_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) v.deref i = ok v.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get]

theorem attempt_eq (s : stock.Stock) (x : view.Name) : stock.Stock.attempt s x = ok (Store.attempt s.val (ident x)) := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.attempt Store.attempt Store.held
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp only [lift, e, bind_tc_ok, branch_some, index_eq _ _ hb, get_eq, Option.map_some, Option.bind_some, List.getElem?_eq_getElem hb, ident]
    rcases s.val[b.val].attempts.val[x.index.val]? with _ | _ | _ <;> simp
theorem kit_eq (s : stock.Stock) (x : view.Name) : stock.Stock.kit s x = ok (Store.kit s.val (ident x)) := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.kit Store.kit Store.held
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp only [lift, e, bind_tc_ok, branch_some, index_eq _ _ hb, get_eq, Option.map_some, Option.bind_some, List.getElem?_eq_getElem hb, ident]
    rcases s.val[b.val].kits.val[x.index.val]? with _ | _ | _ <;> simp
theorem kit_mark_eq (s : stock.Stock) (x : view.Name) : stock.Stock.kit_mark s x = ok (Store.kitMark s.val (ident x)) := by
  unfold stock.Stock.kit_mark Store.kitMark
  rw [kit_eq]
  rcases Store.kit s.val (ident x) with _ | ⟨⟨_, _⟩, _⟩ <;> simp
theorem marked_eq (o : Option Mark) (k : Mark) : stock.marked o k = ok (decide (o = some k)) := by
  cases o <;> simp [stock.marked, mark_eq]
@[step] theorem attempt_spec (s : stock.Stock) (x : view.Name) : stock.Stock.attempt s x ⦃ r => r = Store.attempt s.val (ident x) ⦄ := by
  simp [attempt_eq]
@[step] theorem kit_spec (s : stock.Stock) (x : view.Name) : stock.Stock.kit s x ⦃ r => r = Store.kit s.val (ident x) ⦄ := by simp [kit_eq]
@[step] theorem kit_mark_spec (s : stock.Stock) (x : view.Name) : stock.Stock.kit_mark s x ⦃ r => r = Store.kitMark s.val (ident x) ⦄ := by
  simp [kit_mark_eq]

theorem held_attempt_eq (h : Held) (i : Usize) (k : Option Mark) : stock.Held.mark_attempt h i k = ok (attemptTo k i.val h) := by
  unfold stock.Held.mark_attempt attemptTo
  by_cases c : i.val < h.attempts.val.length
  · have c' : i < alloc.vec.Vec.len h.attempts := by scalar_tac
    rw [← set_eq_alter _ _ _ c]
    cases k <;> simp only [if_pos c', index_mut_eq _ _ c, bind_tc_ok] <;> cases h.attempts.val[i.val] <;> simp [stock.remark_attempt]
  · have c' : ¬ i < alloc.vec.Vec.len h.attempts := by scalar_tac
    simp only [if_neg c', alter_out _ _ _ (not_lt.1 c)]
theorem held_kit_eq (h : Held) (i : Usize) (k : Option Mark) : stock.Held.mark_kit h i k = ok (kitTo k i.val h) := by
  unfold stock.Held.mark_kit kitTo
  by_cases c : i.val < h.kits.val.length
  · have c' : i < alloc.vec.Vec.len h.kits := by scalar_tac
    rw [← set_eq_alter _ _ _ c]
    cases k <;> simp only [if_pos c', index_mut_eq _ _ c, bind_tc_ok] <;> rcases h.kits.val[i.val] with _ | ⟨_, _⟩ <;> simp [stock.remark_kit]
  · have c' : ¬ i < alloc.vec.Vec.len h.kits := by scalar_tac
    simp only [if_neg c', alter_out _ _ _ (not_lt.1 c)]
theorem held_coin_eq (h : Held) (i : Usize) : stock.Held.spend_coin h i = ok (coinSpent i.val h) := by
  unfold stock.Held.spend_coin coinSpent
  by_cases c : i.val < h.coins.val.length
  · have c' : i < alloc.vec.Vec.len h.coins := by scalar_tac
    rw [← set_eq_alter _ _ _ c]
    simp only [if_pos c', index_mut_eq _ _ c, bind_tc_ok]; rfl
  · have c' : ¬ i < alloc.vec.Vec.len h.coins := by scalar_tac
    simp only [if_neg c', alter_out _ _ _ (not_lt.1 c)]

@[step] theorem mark_attempt_spec (s : stock.Stock) (x : view.Name) (k : Option Mark) :
    stock.Stock.mark_attempt s x k ⦃ r => r.val = Store.markAttempt s.val (ident x) k ⦄ := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.mark_attempt Store.markAttempt Store.change
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp [lift, e, index_mut_eq' _ _ hb, held_attempt_eq, ident, List.modify_eq_set_get _ hb]
@[step] theorem mark_kit_spec (s : stock.Stock) (x : view.Name) (k : Option Mark) :
    stock.Stock.mark_kit s x k ⦃ r => r.val = Store.markKit s.val (ident x) k ⦄ := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.mark_kit Store.markKit Store.change
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp [lift, e, index_mut_eq' _ _ hb, held_kit_eq, ident, List.modify_eq_set_get _ hb]
@[step] theorem spend_spec (s : stock.Stock) (b : Usize) (kind : U8) (i : Usize) (hb : b.val < s.val.length) :
    stock.Stock.spend s b kind i ⦃ r => r.val = Store.spend s.val b.val kind.val i.val ⦄ := by
  unfold stock.Stock.spend
  obtain ⟨w, e, hw⟩ := remove_eq Global s b hb
  split
  · simp [index_mut_eq' _ _ hb, held_attempt_eq, Store.spend, List.modify_eq_set_get _ hb]; rfl
  · simp [index_mut_eq' _ _ hb, held_kit_eq, Store.spend, List.modify_eq_set_get _ hb]; rfl
  · simp [index_mut_eq' _ _ hb, held_coin_eq, Store.spend, List.modify_eq_set_get _ hb]; rfl
  · rename_i h0 h1 h2
    have : ∃ n, kind.val = n + 3 := ⟨kind.val - 3, by
      have a0 : kind.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (h.trans rfl))
      have a1 : kind.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (h.trans rfl))
      have a2 : kind.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq (h.trans rfl))
      omega⟩
    obtain ⟨n, hn⟩ := this
    simp [e, hw, hn, Store.spend, core.mem.drop]

/-- A loop that adds one at place c for each item that meets p. -/
theorem count_loop {T : Type} (v : alloc.vec.Vec T) (p : T → Bool) (c : Usize) (hc : c.val < 3)
    (body : core.ops.range.Range Usize × Array Usize 3#usize → Result (ControlFlow (core.ops.range.Range Usize × Array Usize 3#usize) (Array Usize 3#usize)))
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
    (out : Array Usize 3#usize) (h0 : (nats out.val)[c.val]! = 0) :
    loop body (⟨0#usize, alloc.vec.Vec.len v⟩, out) ⦃ r => nats r.val = (nats out.val).set c.val (v.val.countP p) ⦄ := by
  have hl : (nats out.val).length = 3 := by simp
  refine index_loop _ (fun k (a : Array Usize 3#usize) => nats a.val = (nats out.val).set c.val ((v.val.take k).countP p)) _ _ _ _ (by simp)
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
    simp only [hb, e, bind_tc_ok, index_eq _ _ hi, lift]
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
  unfold stock.Stock.count stock.Stock.count_loop0 stock.Stock.count_loop1 stock.Stock.count_loop2
  simp only [index_eq _ _ hb, bind_tc_ok]
  refine spec_bind (count_loop _ (·.isSome) 0#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop0.body]; rfl) _ (by simp [nats])) fun a ha => ?_
  refine spec_bind (count_loop _ (·.isSome) 1#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop1.body]; rfl) _ (by rw [ha]; simp [nats])) fun a' ha' => ?_
  refine spec_mono (count_loop _ id 2#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop2.body]; rfl) _ (by rw [ha', ha]; simp [nats])) fun r hr => ?_
  rw [hr, ha', ha]
  simp [counts, nats, List.count_eq_countP]
  rfl

theorem zeros_eq (a : Array Usize 3#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a (Array.repeat 3#usize 0#usize) =
    ok (decide (nats a.val = [0, 0, 0])) := by
  obtain ⟨x, y, z, h⟩ := List.length_eq_three.1 (show a.val.length = 3 by simp)
  simp [core.array.equality.PartialEqArray.eq, h, nats, List.allM, UScalar.eq_equiv]
  by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> by_cases hz : z.val = 0 <;> simp [hx, hy, hz] <;> rfl

@[step] theorem sweep_spec (s : stock.Stock) : stock.Stock.sweep s ⦃ r => r.val = Store.sweep s.val ⦄ := by
  unfold stock.Stock.sweep stock.Stock.sweep_loop
  refine spec_bind (Pₘ := fun r => r.val = Store.sweep s.val) ?_ fun _ h => by simpa using h
  refine loop.spec_decr_nat (fun x => x.1.val.length - x.2.val) (fun x => x.2.val ≤ x.1.val.length ∧
    x.1.val.take x.2.val ++ Store.sweep (x.1.val.drop x.2.val) = Store.sweep s.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨q, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold stock.Stock.sweep_loop.body
  by_cases c : i.val < q.val.length
  · have c' : i < alloc.vec.Vec.len q := by scalar_tac
    obtain ⟨a, e, ha⟩ := spec_imp_exists (count_spec q i c)
    obtain ⟨w, ew, hw⟩ := remove_eq Global q i c
    obtain ⟨j, ej, hj⟩ := succ_eq i c q.property
    rw [List.drop_eq_getElem_cons c, Store.sweep, List.filter_cons] at h2
    simp only [if_pos c', e, bind_tc_ok, zeros_eq, ha, ew, ej]
    by_cases z : counts q.val[i.val] = [0, 0, 0]
    · rw [if_neg (by simp only [decide_eq_true_eq, ne_eq, not_not]; exact z)] at h2
      rw [if_pos (by simp only [decide_eq_true_eq]; exact z)]
      refine (spec_ok _).2 ?_
      simp only [hw]
      have hl := List.length_eraseIdx_of_lt c
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.eraseIdx_eq_take_drop_succ, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
      exact h2
    · rw [if_pos (by simp only [decide_eq_true_eq]; exact z)] at h2
      rw [if_neg (by simp only [decide_eq_true_eq]; exact z), spec_ok]
      dsimp only
      rw [hj]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.take_succ_eq_append_getElem c, List.append_assoc]
      exact h2
  · have c' : ¬ i < alloc.vec.Vec.len q := by scalar_tac
    simp only [if_neg c', spec_ok]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)] at h2
    simpa [Store.sweep] using h2

theorem serve_spec (s : stock.Stock) (l : Slice view.Name) (S : U32) : sealed.serve s l S ⦃ r => (r = true ↔ Store.Serve s.val (l.val.map ident) S.val) ⦄ := by
  unfold sealed.serve sealed.serve_loop
  refine index_loop _ (fun k (x : stock.Stock × Bool) => x.1 = s ∧ (x.2 = true ↔ Store.Serve s.val ((l.val.take k).map ident) S.val)) _ _ _ _ (by simp)
    (by simp [Store.Serve]) ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi e ⟨rfl, ho⟩
    have hi : i.val < l.val.length := by simpa using hi
    have next : Store.Serve s.val ((l.val.take (i.val + 1)).map ident) S.val ↔ o = true ∧
        ∀ h ∈ Store.held s.val (bytes l.val[i.val].batch.val), h.signers.val = 0 ∨ h.signers.val = S.val := by
      rw [ho, List.take_succ_eq_append_getElem hi, List.map_append]
      simp only [Store.Serve, List.mem_append, or_imp, forall_and, List.map_singleton, List.mem_singleton, forall_eq, ident]
    simp only [sealed.serve_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    rw [slice_index_eq l i hi, bind_tc_ok]
    refine spec_bind (batch_spec s l.val[i.val].batch.to_slice (by simp)) fun b hb => ?_
    rw [to_slice_val] at hb
    rcases b with _ | b
    · exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [next]; simp [Store.held, ← hb]⟩
    have lt : b.val < s.val.length := batch_lt hb.symm
    simp only [index_eq s b lt, bind_tc_ok]
    have held : Store.held s.val (bytes l.val[i.val].batch.val) = some s.val[b.val] := by simp [Store.held, ← hb, lt]
    rw [held] at next
    split <;> rw [bind_tc_ok] <;> refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩ <;> rw [next] <;> simp_all [UScalar.eq_equiv]
  · rintro it it' ⟨s, o⟩ e ⟨rfl, ho⟩
    simp only [sealed.serve_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩

variable [X : Ext] in
theorem stocks_holds : Stocks := by
  refine ⟨by simp [stock.Stock.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default], fun s => ⟨batch_spec s,
    fun x => ⟨attempt_spec s x, kit_spec s x, kit_mark_spec s x, fun k => ⟨mark_attempt_spec s x k, mark_kit_spec s x k⟩⟩, ?_, sweep_spec s, serve_spec s⟩⟩
  intro b h hh
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hh
  exact ⟨count_spec s b hb, fun kind i => spend_spec s b kind i hb⟩

end Refine.Frazil
