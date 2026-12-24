import Refine.ChainDesk.Statement
import Refine.ChainStreams.Proof.All
import Refine.ChainBoard.Proof.Boards
import Refine.ChainBoard.Proof.Posts
import Refine.ChainBoard.Proof.Keys
/-! # Names, keys, sets and loops -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

theorem bytes_dig (d : Digest) : bytes d.val = List.ofFn (dig d) := by
  have := d.property
  apply List.ext_getElem (by simp [this])
  intro i h1 h2
  have hi : i < d.val.length := by simpa using h1
  rw [List.getElem_ofFn]
  simp only [bytes, dig, List.getElem_map, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
theorem toName_named (k : U8) (d : Digest) : toName (k, d) = named k.val (dig d) := by simp [toName, named, bytes_dig]
@[simp] theorem nums_bytes (l : List U8) : nums (bytes l) = Rust.nats l := by simp [nums, bytes, Rust.nats]
@[simp] theorem kind_toName (n : RName) : (toName n).kind = n.1.val := rfl
@[simp] theorem digest_toName (n : RName) : (toName n).digest = bytes n.2.val := rfl
theorem as_toName (n : RName) (k : U8) : (toName n).as k.val = toName (k, n.2) := rfl
theorem named_inj {k k' : ℕ} {d d'} : named k d = named k' d' ↔ k = k' ∧ d = d' := by
  simp only [named, toLex_inj, Prod.mk.injEq, List.ofFn_inj]

theorem kinds : streams.HEAD.val = 0 ∧ streams.PART.val = 1 ∧ streams.BUNDLE.val = 2 ∧ streams.TABLE.val = 3 ∧
    streams.KEYS.val = 4 ∧ streams.BLOCK.val = 5 ∧ streams.SHARD.val = 8 := by
  simp [streams.HEAD, streams.PART, streams.BUNDLE, streams.TABLE, streams.KEYS, streams.BLOCK, streams.SHARD]
theorem recent : desk.RECENT.val = 64 := by simp [desk.RECENT]
theorem unshard (k : U8) : (k &&& ~~~streams.SHARD).val = k.val &&& 247 := by
  rw [UScalar.val_and]; congr 1; simp [streams.SHARD]; rfl
theorem shard_or (k : U8) : (k ||| streams.SHARD).val = k.val ||| 8 := by rw [UScalar.val_or, kinds.2.2.2.2.2.2]
theorem shard_and (k : U8) : (k &&& streams.SHARD).val = k.val &&& 8 := by rw [UScalar.val_and, kinds.2.2.2.2.2.2]
theorem piece_toName (k : U8) (d : Digest) : toName (k &&& ~~~streams.SHARD, d) = (toName (k, d)).piece := by
  simp only [toName, Name.piece, Name.as, Name.kind, unshard, ofLex_toLex]
theorem shard_toName (k : U8) (d : Digest) : toName (k ||| streams.SHARD, d) = (toName (k, d)).shard := by
  simp only [toName, Name.shard, Name.as, Name.kind, shard_or, ofLex_toLex]
theorem isShard_iff (k : U8) (d : Digest) : (toName (k, d)).IsShard ↔ k &&& streams.SHARD ≠ 0#u8 := by
  rw [Name.IsShard, kind_toName, ← shard_and, ne_eq, ne_eq, UScalar.eq_equiv]; rfl

abbrev keyOrd {ty : UScalarTy} (o : core.cmp.Ord (UScalar ty)) :=
  Pair.Insts.CoreCmpOrd o (Pair.Insts.CoreCmpOrd o (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
theorem reads_told : ChainStreams.Reads (keyOrd core.cmp.OrdU64) toKey := reads_pair reads_u64 (reads_pair reads_u64 (reads_array _))
theorem reads_shown : ChainStreams.Reads (keyOrd core.cmp.OrdU16) toKey := reads_pair reads_u16 (reads_pair reads_u16 (reads_array _))
theorem arr_inj {a b : Digest} : a = b ↔ a.val = b.val := ⟨congrArg _, Aeneas.Std.Array.ext _ _⟩
theorem digest_eq (a b : Digest) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
    ok (decide (bytes a.val = bytes b.val)) := by
  rw [Rust.array_eq]; simp [arr_inj]
theorem name_eq (a b : RName) : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU8
    (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8) a b = ok (decide (toName a = toName b)) := by
  obtain ⟨k, d⟩ := a; obtain ⟨k', d'⟩ := b
  have e : toName (k, d) = toName (k', d') ↔ k = k' ∧ bytes d.val = bytes d'.val := by
    simp [toName, UScalar.eq_equiv]
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq, digest_eq, e]
  by_cases c : k = k' <;> simp [c]
theorem name_ne (a b : RName) : Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU8
    (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8) a b = ok (decide (toName a ≠ toName b)) := by
  obtain ⟨k, d⟩ := a; obtain ⟨k', d'⟩ := b
  have e : toName (k, d) = toName (k', d') ↔ k = k' ∧ d.val = d'.val := by
    simp [toName, UScalar.eq_equiv]
  simp only [Pair.Insts.CoreCmpPartialEqPair.ne, Rust.array_ne, ne_eq, e]
  by_cases c : k = k' <;> simp [c, arr_inj]

/-- Two maps with rising keys and the same values are equal. -/
theorem rises_ext {K V : Type} [LinearOrder K] {a b : List (K × V)} (ha : Rises a) (hb : Rises b)
    (h : ∀ k, look a k = look b k) : a = b := by
  refine List.Pairwise.eq_of_mem_iff (r := fun x y : K × V => x.1 < y.1) ha hb fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact mem_of_look (h x.1 ▸ look_of_mem ha hx)
  · exact mem_of_look ((h x.1).symm ▸ look_of_mem hb hx)

/-- The change of a value through get_mut. -/
theorem change_eq {K V K' V' : Type} [LinearOrder K'] {o : core.cmp.Ord K} {f : K → K'} {g : V → V'} {m : BTreeMap K V Global}
    (h : ChainStreams.Reads o f) (hm : Rises (read f g m)) (k : K) : ∃ back,
    BTreeMap.get_mut core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket K) o o m k = ok (found f m k, back) ∧
      back none = m ∧ (found f m k).map g = look (read f g m) (f k) ∧
      ∀ v, (found f m k).isSome → read f g (back (some v)) = put (read f g m) (f k) (g v) := by
  obtain ⟨back, e, h1, h2⟩ := get_mut_eq core.core.clone.CloneGlobal o h hm k
  exact ⟨back, e, h1, (look_read k).symm, h2⟩

/-! ## Loops -/
section
variable {K V σ β α T : Type}
/-- A loop over the entries of a map that folds g, as read through abs. J n holds after n turns. -/
theorem iter_fold (body : Iter K V × σ → Result (ControlFlow (Iter K V × σ) β)) (abs : σ → α) (g : α → K × V → α)
    (J : ℕ → σ → Prop) (post : β → Prop) (l : List (K × V)) (x : σ) (h0 : J 0 x)
    (hs : ∀ y l' x n, y ∈ l → n < l.length → J n x →
      body (⟨y :: l'⟩, x) ⦃ r => ∃ x', r = .cont (⟨l'⟩, x') ∧ abs x' = g (abs x) y ∧ J (n + 1) x' ⦄)
    (hd : ∀ x', abs x' = l.foldl g (abs x) → J l.length x' → body (⟨[]⟩, x') ⦃ r => ∃ b, r = .done b ∧ post b ⦄) :
    loop body (⟨l⟩, x) ⦃ post ⦄ := by
  refine iter_loop body (fun r y => ∃ d, l = d ++ r ∧ abs y = d.foldl g (abs x) ∧ J d.length y) post l x ⟨[], rfl, rfl, h0⟩ ?_ ?_
  · rintro y r z ⟨d, e, h1, h2⟩
    refine spec_mono (hs y r z d.length (by simp [e]) (by simp [e]) h2) ?_
    rintro _ ⟨z', rfl, h3, h4⟩
    exact ⟨z', rfl, d ++ [y], by simp [e], by simp [h3, h1], by simpa using h4⟩
  · rintro z ⟨d, e, h1, h2⟩
    rw [List.append_nil] at e; subst e
    exact hd z h1 h2
/-- A loop over the places of a list l that folds g over its items with their places. -/
theorem index_fold (body : Rust.Span × σ → Result (ControlFlow (Rust.Span × σ) β)) (abs : σ → α) (g : α → T × ℕ → α)
    (J : ℕ → σ → Prop) (post : β → Prop) (l : List T) (b : Usize) (hb : b.val = l.length) (x : σ) (h0 : J 0 x)
    (hs : ∀ (i : Usize) it it' x (hi : i.val < l.length), Rust.nextOf it = ok (some i, it') → J i.val x →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ abs x' = g (abs x) (l[i.val], i.val) ∧ J (i.val + 1) x' ⦄)
    (hd : ∀ it it' x', Rust.nextOf it = ok (none, it') → abs x' = l.zipIdx.foldl g (abs x) → J l.length x' →
      body (it, x') ⦃ r => ∃ b, r = .done b ∧ post b ⦄) :
    loop body (⟨0#usize, b⟩, x) ⦃ post ⦄ := by
  refine Rust.index_loop body (fun k y => abs y = (l.zipIdx.take k).foldl g (abs x) ∧ J k y) post _ _ _ (by simp)
    ⟨by simp, h0⟩ ?_ ?_
  · rintro i it it' z hi e ⟨h1, h2⟩
    have hi : i.val < l.length := hb ▸ hi
    refine spec_mono (hs i it it' z hi e h2) ?_
    rintro _ ⟨z', rfl, h3, h4⟩
    refine ⟨z', rfl, ?_, h4⟩
    rw [List.take_add_one, List.foldl_append, ← h1, h3]
    simp [hi]
  · rintro it it' z e ⟨h1, h2⟩
    rw [hb] at h1 h2
    exact hd it it' z e (by rwa [List.take_of_length_le (by simp)] at h1) h2
/-- A loop over the parties 1 to 128 that folds g. -/
theorem party_fold (body : Rust.Stretch .U16 × σ → Result (ControlFlow (Rust.Stretch .U16 × σ) β)) (abs : σ → α)
    (g : α → ℕ → α) (J : ℕ → σ → Prop) (post : β → Prop) (b : U16) (hb : b.val = 129) (x : σ) (h0 : J 1 x)
    (hs : ∀ (j : U16) it it' x, Party j → core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (some j, it') →
      J j.val x → body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ abs x' = g (abs x) j.val ∧ J (j.val + 1) x' ⦄)
    (hd : ∀ it it' x', core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (none, it') →
      abs x' = (List.range' 1 128).foldl g (abs x) → J 129 x' → body (it, x') ⦃ r => ∃ b, r = .done b ∧ post b ⦄) :
    loop body (⟨1#u16, b⟩, x) ⦃ post ⦄ := by
  refine Rust.span_loop Rust.steps16 body (fun k y => abs y = (List.range' 1 (k - 1)).foldl g (abs x) ∧ J k y) post _ _ _
    ⟨by simp, h0⟩ ?_ ?_
  · rintro i it it' z h1 hi e ⟨h2, h3⟩
    have h1 : 1 ≤ i.val := h1
    refine spec_mono (hs i it it' z ⟨h1, by omega⟩ e h3) ?_
    rintro _ ⟨z', rfl, h4, h5⟩
    refine .inl ⟨z', rfl, ?_, h5⟩
    rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range'_concat, List.foldl_concat, ← h2, h4]
    congr 1; omega
  · rintro it it' z e ⟨h1, h2⟩
    have : max (1#u16).val b.val = 129 := by rw [hb]; rfl
    rw [this] at h1 h2
    exact hd it it' z e h1 h2
end

/-- The posts of a list, with their senders. -/
theorem placed_places (l : List (Option board.Place)) (h : l.length ≤ 128) :
    placed (places l) = l.zipIdx.filterMap fun x => x.1.map fun a => (x.2 + 1, ChainBoard.place a) := by
  have e : ∀ n, (List.range' 1 n).filterMap (fun j => (places l j).map (j, ·)) =
      (l.zipIdx.take n).filterMap fun x => x.1.map fun a => (x.2 + 1, ChainBoard.place a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range'_concat, List.filterMap_append, ih, List.take_add_one, List.filterMap_append]
      congr 1
      by_cases c : n < l.length
      · simp only [List.getElem?_zipIdx, List.getElem?_eq_getElem c, Option.map_some, Option.toList_some, List.filterMap_cons,
          List.filterMap_nil, Nat.one_mul, Nat.add_comm 1 n, ChainBoard.Proof.places_at c, Option.map_map, Nat.zero_add]
        rfl
      · simp [c, Nat.add_comm 1 n, ChainBoard.Proof.places_out (l := l) (j := n + 1) (.inr (by omega))]
  rw [placed, e, List.take_of_length_le (by simpa using h)]
theorem foldl_placed {α : Type} (l : List (Option board.Place)) (h : l.length ≤ 128) (g : α → ℕ × ChainBoard.Spec.Place → α) (x : α) :
    (placed (places l)).foldl g x =
      l.zipIdx.foldl (fun s y => (y.1.map fun a => g s (y.2 + 1, ChainBoard.place a)).getD s) x := by
  rw [placed_places l h, List.foldl_filterMap]
  congr 1; funext s y; cases y.1 <;> rfl

section
variable {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P}
theorem place_concat (l : List P) (x p : P) :
    place (l ++ [x]) p = (place l p).or (if x = p then some (l.length + 1) else none) := by
  simp only [place, List.findIdx?_append]
  generalize l.findIdx? _ = z
  cases z <;> by_cases q : x = p <;> simp [q]
theorem place_spec (hP : Peers c o) (names : Slice P) (p : P) (h : names.length ≤ 128) :
    desk.place o names p ⦃ r => r.map (·.val) = place names.val p ⦄ := by
  unfold desk.place desk.place_loop
  refine Rust.index_loop _ (fun k (x : Option U16) => x.map (·.val) = place (names.val.take k) p) _ _ _ _ (by simp)
    (by simp [place]) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < names.val.length := by simpa using hi
    have h : names.val.length ≤ 128 := h
    simp only [desk.place_loop.body, e, bind_tc_ok]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, place_concat, ← hx]
    cases x with
    | some k => simp
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨t, ht⟩
      rw [hP.eq, ← ht]
      by_cases q : t = p
      · simp only [q, decide_true, bind_tc_ok, if_true, lift]
        have : (UScalar.cast .U16 i).val = i.val := by scalar_tac
        step as ⟨j, hj⟩
        exact ⟨_, rfl, by simp [hj, this, le_of_lt hi]⟩
      · simp [q]
  · intro it it' x e hx
    simpa [desk.place_loop.body, e] using hx
theorem place_isSome {names : List P} {p : P} : (place names p).isSome ↔ p ∈ names := by simp [place]
theorem place_le {names : List P} {p : P} {k : ℕ} (h : place names p = some k) : 1 ≤ k ∧ k ≤ names.length := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  have := (List.findIdx?_eq_some_iff_getElem.1 hi).1
  omega
end
end Refine.ChainDesk
