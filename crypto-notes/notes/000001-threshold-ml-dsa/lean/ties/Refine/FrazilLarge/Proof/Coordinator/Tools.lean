import Refine.FrazilLarge.Statement.Coordinator
import Refine.FrazilLarge.Proof.Sums.Entries
import Refine.FrazilLarge.Proof.Stock.Calls
/-! # Loops and small calls -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable {T σ α β : Type}

theorem bytes_eq {N : Usize} {a b : Array U8 N} : bytes a.val = bytes b.val ↔ a = b := Frazil.Shelf.bytes_eq
theorem digest_eq (a b : Digest) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  rw [array_eq]; simp only [bytes_eq]
theorem digest_ne (a b : Digest) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (!decide (bytes a.val = bytes b.val)) := by
  simp [core.array.equality.PartialEqArray.ne, digest_eq]
theorem unpair {γ : Type} (f : α → β → γ) (p : α × β) : Std.uncurry f p = f p.1 p.2 := rfl
theorem split_eq {A : Type} (k : core.clone.Clone A) (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    ∃ a b, alloc.vec.Vec.split_off k v n = ok (a, b) ∧ a.val = v.val.drop n.val ∧ b.val = v.val.take n.val :=
  ⟨_, _, by rw [alloc.vec.Vec.split_off, if_pos h], by simp [Slice.part, alloc.vec.Vec.val], by simp [Slice.part, alloc.vec.Vec.val]⟩
theorem index_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := Frazil.Shelf.index_eq v i h
theorem lend_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], v.set i) := Frazil.Shelf.index_mut_eq v i h
theorem slice_at (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] :=
  Frazil.Shelf.slice_index_eq v i h
theorem remove_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    ∃ w, alloc.vec.Vec.remove Global v i = ok (v.val[i.val], w) ∧ w.val = v.val.eraseIdx i.val := Frazil.Shelf.remove_eq _ v i h
theorem succ_eq (i : Usize) {n : ℕ} (h : i.val < n) (hn : n ≤ Usize.max) : ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  Frazil.Shelf.succ_eq i h hn
theorem push_eq (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Frazil.Shelf.push_eq v x h
theorem append_eq (v w : alloc.vec.Vec T) (h : v.val.length + w.val.length ≤ Usize.max) :
    ∃ u z, alloc.vec.Vec.append Global v w = ok (u, z) ∧ u.val = v.val ++ w.val :=
  ⟨_, _, by rw [alloc.vec.Vec.append, dif_pos (by simpa using h)], by simp⟩
theorem clone_eq (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone (BuiltinClone T) v = ok v := LargeEngine.Calls.vec_clone _ (fun _ => rfl) v
theorem clone_option (o : Option T) : core.option.Option.Insts.CoreCloneClone.clone (BuiltinClone T) o = ok o := by
  cases o
  · rfl
  · exact bind_tc_ok _ _
theorem copies (v : alloc.vec.Vec U8) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v n ⦃ r => r.val = List.replicate n.val v ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ v n (vec_clone v)) fun _ h => h.1
theorem clone_point (a : Array U64 8#usize) : core.array.CloneArray.clone core.clone.CloneU64 a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
  exact e
theorem map_range [Inhabited T] (l : List T) : (List.range l.length).map (l[·]!) = l := List.ext_getElem (by simp) fun i a _ => by
  rw [List.getElem_map, List.getElem_range, bang]
theorem lt_len {v : alloc.vec.Vec T} {i : Usize} : i < v.len ↔ i.val < v.val.length := by scalar_tac
theorem one_byte (x : U8) : bytes [x] = le 1 x.val := by rw [le_one]; simp [bytes, byte]
theorem flag_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = b.toNat := by cases b <;> simp
theorem cast64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (x.hBounds.trans_le (Nat.pow_le_pow_right two_pos ?_))
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
theorem add64 (x y : U64) (h : x.val + y.val < 2 ^ 64) : x + y ⦃ z => z.val = x.val + y.val ⦄ := U64.add_spec (by scalar_tac)
theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
theorem cut_range (v : alloc.vec.Vec U8) (a b : Usize) {len : ℕ} (e : b.val = a.val + len) (h : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨a, b⟩ ⦃ s => bytes s.val = cutAt (bytes v.val) a.val len ∧ s.val.length = len ⦄ := by
  step as ⟨s, hs, ls⟩
  exact ⟨by rw [hs, List.slice, bytes_take, bytes_drop, e, Nat.add_sub_cancel_left, cutAt], by simp at ls; omega⟩
theorem cut_from (v : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ s => s.val = v.val.drop a.val ⦄ := by
  step as ⟨s, hs, _⟩
  exact hs
theorem cut_to (v : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨a⟩ ⦃ s => s.val = v.val.take a.val ⦄ := by
  step as ⟨s, hs, _⟩
  simpa [List.slice] using hs
/-- The 32 bytes number j. -/
theorem key_at {γ : Type} (v : alloc.vec.Vec U8) (j : Usize) (h : 32 * (j.val + 1) ≤ v.val.length) (f : Slice U8 → Result γ) (post : γ → Prop)
    (k : ∀ s : Slice U8, bytes s.val = cutAt (bytes v.val) (32 * j.val) 32 → s.val.length = 32 → f s ⦃ post ⦄) : (do
      let a ← 32#usize * j
      let b ← j + 1#usize
      let d ← 32#usize * b
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨a, d⟩
      f s) ⦃ post ⦄ := by
  have := v.property
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun a ha => spec_bind (Usize.add_spec (by simp; omega)) fun b hb => ?_
  have ha : a.val = 32 * j.val := ha
  have hb : b.val = j.val + 1 := hb
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun d hd => ?_
  have hd : d.val = 32 * b.val := hd
  exact spec_bind (cut_range v a d (len := 32) (by omega) (by omega)) fun s hs => k s (ha ▸ hs.1) hs.2
theorem last_at {v w : alloc.vec.Vec T} {x : T} {i : Usize} (e : w.val = v.val ++ [x]) (h : v.val.length = i.val) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) w i = ok (x, w.set i) ∧ ∀ y, (w.set i y).val = v.val ++ [y] :=
  ⟨by rw [lend_eq w i (by simp [e, h])]; simp [e, ← h], fun y => by simp [e, ← h]⟩
@[simp] theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem owned_at {l : List (alloc.vec.Vec U8)} {j : ℕ} (h : j < l.length) : (owned l)[j]! = bytes l[j].val := by
  rw [bang (by simpa using h)]; simp [owned]
theorem nats_at {l : List Usize} {j : ℕ} (h : j < l.length) : (nats l)[j]! = l[j].val := by rw [bang (by simpa using h)]; simp [nats]
theorem take_succ (l : List T) {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := List.take_succ_eq_append_getElem h
theorem found (l : List T) (p : T → Bool) : (l.findIdx? p).bind (fun i => l[i]?.map (i, ·)) =
    if h : l.findIdx p < l.length then some (l.findIdx p, l[l.findIdx p]) else none := by
  split <;> rename_i h
  · rw [List.findIdx?_eq_some_iff_findIdx_eq.2 ⟨h, rfl⟩]; simp [h]
  · rw [List.findIdx?_eq_none_iff.2 (List.findIdx_eq_length.1 (le_antisymm List.findIdx_le_length (not_lt.1 h)))]; rfl

/-! ## Loops -/
/-- A loop that removes the items that fail keep. -/
theorem sweep_loop (val : σ → List T) (keep : T → Bool) (J : σ → Prop) (body : σ × Usize → Result (ControlFlow (σ × Usize) β))
    (post : β → Prop) (s : σ) (h0 : J s)
    (hs : ∀ x (i : Usize) (h : i.val < (val x).length), J x → body (x, i) ⦃ r => if keep (val x)[i.val] then
      ∃ j : Usize, r = cont (x, j) ∧ j.val = i.val + 1 else ∃ y, r = cont (y, i) ∧ val y = (val x).eraseIdx i.val ∧ J y ⦄)
    (hd : ∀ x (i : Usize), ¬ i.val < (val x).length → J x → val x = (val s).filter keep → body (x, i) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (s, 0#usize) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => (val x.1).length - x.2.val) (fun x => J x.1 ∧ x.2.val ≤ (val x.1).length ∧
    (val x.1).take x.2.val ++ ((val x.1).drop x.2.val).filter keep = (val s).filter keep) _ _ _ ?_ ⟨h0, by simp, by simp⟩
  rintro ⟨x, i⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases c : i.val < (val x).length
  · refine spec_mono (hs x i c h1) fun r hr => ?_
    rw [List.drop_eq_getElem_cons c, List.filter_cons] at h3
    split at hr <;> rename_i k
    · obtain ⟨j, rfl, hj⟩ := hr
      rw [if_pos k] at h3
      refine ⟨⟨h1, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [hj, take_succ _ c, List.append_assoc]; exact h3
    · obtain ⟨y, rfl, hy, hJ⟩ := hr
      rw [if_neg k] at h3
      have hl := List.length_eraseIdx_of_lt c
      refine ⟨⟨hJ, by dsimp only; rw [hy]; omega, ?_⟩, by dsimp only; rw [hy]; omega⟩
      dsimp only
      rw [hy, List.eraseIdx_eq_take_drop_succ, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]; exact h3
  · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.filter_nil, List.append_nil] at h3
    refine spec_mono (hd x i c h1 h3) ?_
    rintro _ ⟨y, rfl, hy⟩; exact hy
/-- A loop that seeks the first item that meets p. -/
theorem find_loop (l : List T) (p : T → Bool) (body : Usize → Result (ControlFlow Usize β)) (f : Usize → β)
    (hs : ∀ (i : Usize) (h : i.val < l.length), body i ⦃ r => if p l[i.val] then r = done (f i) else ∃ j : Usize, r = cont j ∧ j.val = i.val + 1 ⦄)
    (hd : ∀ i : Usize, ¬ i.val < l.length → body i ⦃ r => r = done (f i) ⦄) :
    loop body 0#usize ⦃ r => ∃ i : Usize, r = f i ∧ i.val = l.findIdx p ⦄ := by
  refine loop.spec_decr_nat (fun x => l.length - x.val) (fun x => x.val ≤ l.findIdx p) _ _ _ ?_ (by simp)
  intro i hi
  have le := List.findIdx_le_length (p := p) (xs := l)
  by_cases c : i.val < l.length
  · refine spec_mono (hs i c) fun r hr => ?_
    split at hr <;> rename_i k
    · subst hr
      exact ⟨i, rfl, le_antisymm hi (not_lt.1 fun u => by simpa [k] using List.not_of_lt_findIdx u)⟩
    · obtain ⟨j, rfl, hj⟩ := hr
      refine ⟨?_, by omega⟩
      have : i.val ≠ l.findIdx p := fun e => k (by simpa [e] using List.findIdx_getElem (w := e ▸ c))
      show j.val ≤ _
      omega
  · refine spec_mono (hd i c) ?_
    rintro _ rfl
    exact ⟨i, rfl, by omega⟩
/-- A loop that sets a flag where an item meets p. -/
theorem any_loop (l : List T) (p : T → Prop) (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (n : Usize) (hn : n.val = l.length)
    (s : Bool) (hs : ∀ (i : Usize) (h : i.val < l.length) it it' x, nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ y, r = cont (it', x || y) ∧ (y = true ↔ p l[i.val]) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => (r = true ↔ s = true ∨ ∃ x ∈ l, p x) ⦄ := by
  refine index_loop body (fun k x => x = true ↔ s = true ∨ ∃ y ∈ l.take k, p y) _ _ _ s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i (hn ▸ hi) it it' x e) ?_
    rintro _ ⟨y, rfl, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ _ (hn ▸ hi), Bool.or_eq_true, h, hy]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc]
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, by rwa [hn, List.take_length] at h⟩
/-- A loop that pushes one item at each turn. -/
theorem push_loop (abs : T → α) (g : ℕ → α) (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (n : Usize) (v : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → o.val.length = v.val.length + i.val →
      o.val.map abs = v.val.map abs ++ (List.range i.val).map g →
      body (it, o) ⦃ r => ∃ o' y, r = cont (it', o') ∧ o'.val = o.val ++ [y] ∧ abs y = g i.val ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = done o ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.val.map abs = v.val.map abs ++ (List.range n.val).map g ⦄ := by
  refine index_loop body (fun k o => o.val.map abs = v.val.map abs ++ (List.range k).map g) _ _ _ v (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    refine spec_mono (hs i it it' o hi e (by simpa using congrArg List.length h) h) ?_
    rintro _ ⟨o', y, rfl, h1, h2⟩
    exact ⟨_, rfl, by rw [h1, List.map_append, h, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, h2]; rfl⟩
  · intro it it' o e h
    exact spec_mono (hd it it' o e) fun _ r => ⟨o, r, h⟩
/-- A loop that appends up to L bytes at each turn. -/
theorem grow_loop (g : ℕ → Bytes) (L : ℕ) (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (n : Usize) (v : alloc.vec.Vec U8)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec U8), i.val < n.val → nextOf it = ok (some i, it') → o.val.length + L ≤ v.val.length + L * n.val →
      body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ bytes o'.val = bytes o.val ++ g i.val ∧ (g i.val).length ≤ L ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = done o ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => bytes r.val = bytes v.val ++ (List.range n.val).flatMap g ∧ r.val.length ≤ v.val.length + L * n.val ⦄ := by
  refine index_loop body (fun k o => bytes o.val = bytes v.val ++ (List.range k).flatMap g ∧ o.val.length ≤ v.val.length + L * k)
    _ _ _ v (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h, h'⟩
    have := Nat.mul_le_mul_left L (show i.val + 1 ≤ n.val from hi)
    refine spec_mono (hs i it it' o hi e (by rw [Nat.mul_succ] at this; omega)) ?_
    rintro _ ⟨o', rfl, h1, h2⟩
    have := congrArg List.length h1
    exact ⟨_, rfl, by rw [h1, h, List.range_succ, List.flatMap_append, List.append_assoc]; simp, by simp at this; rw [Nat.mul_succ]; omega⟩
  · intro it it' o e h
    exact spec_mono (hd it it' o e) fun _ r => ⟨o, r, h⟩

end Refine.FrazilLarge.Desk
