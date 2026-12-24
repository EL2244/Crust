import Refine.ChainStreams.Statement
import Refine.ChainStreams.Proof.Maps
import Rust.Std.Spec
/-! # The models of BTreeMap, read through a map of keys that keeps their order -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
set_option linter.unusedSectionVars false

variable {K V K' V' : Type} [LinearOrder K']

/-- The order of Rust's keys is the order of their readings, and distinct keys have distinct readings. -/
structure Reads (o : core.cmp.Ord K) (f : K → K') : Prop where
  cmp : ∀ a b, o.cmp a b = ok (compare (f a) (f b))
  inj : Function.Injective f

theorem split_eq {o : core.cmp.Ord K} {f : K → K'} (h : Reads o f) (k : K) : ∀ l : List (K × V),
    l.Pairwise (fun a b => f a.1 < f b.1) → split (o.cmp k) l =
      ok (l.filter (fun x => f x.1 < f k), l.find? (fun x => f x.1 = f k), l.filter (fun x => f k < f x.1)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro hl
    have hx : ∀ y ∈ l, f x.1 < f y.1 := (List.pairwise_cons.1 hl).1
    have hr := (List.pairwise_cons.1 hl).2
    rcases lt_trichotomy (f k) (f x.1) with c | c | c
    · have h1 : l.filter (fun y => f y.1 < f k) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simpa using le_of_lt (lt_trans c (hx y hy))
      have h2 : l.find? (fun y => f y.1 = f k) = none :=
        List.find?_eq_none.2 fun y hy => by simpa using ne_of_gt (lt_trans c (hx y hy))
      have h3 : l.filter (fun y => f k < f y.1) = l := List.filter_eq_self.2 fun y hy => by simpa using lt_trans c (hx y hy)
      rw [split, h.cmp k x.1, compare_lt_iff_lt.2 c]
      simp [not_lt_of_gt c, ne_of_gt c, h1, h2, h3, c]
    · have h1 : l.filter (fun y => f y.1 < f k) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simpa using le_of_lt (c ▸ hx y hy)
      have h3 : l.filter (fun y => f k < f y.1) = l := List.filter_eq_self.2 fun y hy => by simpa using c ▸ hx y hy
      rw [split, h.cmp k x.1, compare_eq_iff_eq.2 c]
      simp [h1, h3, ← c]
    · rw [split, h.cmp k x.1, compare_gt_iff_gt.2 c]
      simp only [bind_tc_ok, ih hr]
      simp [c, ne_of_lt c, not_lt_of_gt c]

variable {o : core.cmp.Ord K} {f : K → K'} {g : V → V'} {m : BTreeMap K V Global}

theorem rises_read : Rises (read f g m) ↔ m.items.Pairwise fun a b => f a.1 < f b.1 := by
  simp [Rises, read, List.pairwise_map]
@[simp] theorem length_read : (read f g m).length = m.items.length := by simp [read]
@[simp] theorem read_nil : read f g (⟨[]⟩ : BTreeMap K V Global) = [] := rfl
theorem read_eq_nil : read f g m = [] ↔ m.items = [] := by simp [read]

/-- The value that the code finds at k. -/
def found (f : K → K') (m : BTreeMap K V Global) (k : K) : Option V := (m.items.find? fun x => f x.1 = f k).map (·.2)
theorem look_read (k : K) : look (read f g m) (f k) = (found f m k).map g := by
  simp [look, read, found, List.find?_map, Function.comp_def]
theorem found_mem (h : Reads o f) {k : K} {v : V} (e : found f m k = some v) : (k, v) ∈ m.items := by
  simp only [found, Option.map_eq_some_iff] at e
  obtain ⟨x, hx, rfl⟩ := e
  have h1 : x.1 = k := h.inj (by simpa using List.find?_some hx)
  exact h1 ▸ List.mem_of_find?_eq_some hx

theorem at_eq (h : Reads o f) (hm : Rises (read f g m)) (k : K) : m.at (core.borrow.Borrow.Blanket K) o k =
    ok (m.items.filter (fun x => f x.1 < f k), m.items.find? (fun x => f x.1 = f k), m.items.filter (fun x => f k < f x.1)) := by
  have e : (fun y => do let y ← (core.borrow.Borrow.Blanket K).borrow y; o.cmp k y) = o.cmp k :=
    funext fun y => by simp [core.borrow.Borrow.Blanket.borrow]
  simp only [BTreeMap.at, e]
  exact split_eq h k m.items (rises_read.1 hm)

theorem read_lo (k : K) : (m.items.filter fun x => f x.1 < f k).map (fun x => (f x.1, g x.2)) = (read f g m).filter (·.1 < f k) := by
  simp [read, List.filter_map, Function.comp_def]
theorem read_hi (k : K) : (m.items.filter fun x => f k < f x.1).map (fun x => (f x.1, g x.2)) = (read f g m).filter (f k < ·.1) := by
  simp [read, List.filter_map, Function.comp_def]

variable (c : core.clone.Clone Global) (o' : core.cmp.Ord K)

theorem get_eq (h : Reads o f) (hm : Rises (read f g m)) (k : K) :
    BTreeMap.get c (core.borrow.Borrow.Blanket K) o' o m k = ok (found f m k) := by
  simp [BTreeMap.get, at_eq h hm k, found]
theorem contains_eq (h : Reads o f) (hm : Rises (read f g m)) (k : K) :
    BTreeMap.contains_key c (core.borrow.Borrow.Blanket K) o' o m k = ok (look (read f g m) (f k)).isSome := by
  simp [BTreeMap.contains_key, at_eq h hm k, look_read, found]
theorem remove_eq (h : Reads o f) (hm : Rises (read f g m)) (k : K) : ∃ m',
    BTreeMap.remove c (core.borrow.Borrow.Blanket K) o' o m k = ok (found f m k, m') ∧ read f g m' = erase (read f g m) (f k) := by
  refine ⟨⟨m.items.filter (fun x => f x.1 < f k) ++ m.items.filter (fun x => f k < f x.1)⟩, ?_, ?_⟩
  · simp [BTreeMap.remove, at_eq h hm k, found]
  · rw [erase_eq hm, ← read_lo, ← read_hi]; simp [read]
theorem insert_eq (h : Reads o f) (hm : Rises (read f g m)) (k : K) (v : V) : ∃ old m',
    BTreeMap.insert c o m k v = ok (old, m') ∧ read f g m' = put (read f g m) (f k) (g v) := by
  have e := split_eq h k m.items (rises_read.1 hm)
  have key : ((m.items.find? fun x => f x.1 = f k).map (·.1)).getD k = k := by
    cases hf : m.items.find? fun x => f x.1 = f k with
    | none => rfl
    | some x => exact h.inj (by simpa using List.find?_some hf)
  refine ⟨found f m k, ⟨m.items.filter (fun x => f x.1 < f k) ++ (k, v) :: m.items.filter (fun x => f k < f x.1)⟩, ?_, ?_⟩
  · simp [BTreeMap.insert, e, key, found]
  · rw [put, ← read_lo, ← read_hi]; simp [read]
theorem get_mut_eq (h : Reads o f) (hm : Rises (read f g m)) (k : K) : ∃ back,
    BTreeMap.get_mut c (core.borrow.Borrow.Blanket K) o' o m k = ok (found f m k, back) ∧ back none = m ∧
      ∀ v, (found f m k).isSome → read f g (back (some v)) = put (read f g m) (f k) (g v) := by
  simp only [BTreeMap.get_mut, at_eq h hm k, bind_tc_ok]
  refine ⟨_, rfl, ?_, fun v hv => ?_⟩
  · cases m.items.find? fun x => f x.1 = f k <;> rfl
  · cases hf : m.items.find? fun x => f x.1 = f k with
    | none => simp [found, hf] at hv
    | some x =>
      have hk : f x.1 = f k := by simpa using List.find?_some hf
      rw [put, ← read_lo, ← read_hi]; simp [read, hk]

/-- A loop over the entries of a map, with a state. I l x holds when the entries l are left. -/
theorem iter_loop {σ β : Type} (body : Iter K V × σ → Result (ControlFlow (Iter K V × σ) β)) (I : List (K × V) → σ → Prop)
    (post : β → Prop) (l : List (K × V)) (x : σ) (h0 : I l x)
    (hs : ∀ y l x, I (y :: l) x → body (⟨y :: l⟩, x) ⦃ r => ∃ x', r = .cont (⟨l⟩, x') ∧ I l x' ⦄)
    (hd : ∀ x, I [] x → body (⟨[]⟩, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨l⟩, x) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun z => z.1.items.length) (fun z => I z.1.items z.2) _ _ _ ?_ h0
  rintro ⟨⟨l⟩, x⟩ h
  cases l with
  | nil => exact spec_mono (hd x h) (by rintro _ ⟨y, rfl, h⟩; exact h)
  | cons y l => exact spec_mono (hs y l x h) (by rintro _ ⟨x', rfl, h⟩; exact ⟨h, by simp⟩)
@[simp] theorem next_cons (y : K × V) (l : List (K × V)) :
    Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next ⟨y :: l⟩ = ok (some y, ⟨l⟩) := rfl
@[simp] theorem next_nil :
    Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next (⟨[]⟩ : Iter K V) = ok (none, ⟨[]⟩) := rfl

/-! ## The helpers of the module -/
theorem keys_spec (k : core.clone.Clone K) (hk : ∀ x, k.clone x = ok x) (m : BTreeMap K V Global)
    (hl : m.items.length ≤ Usize.max) : streams.keys k m ⦃ v => v.val = m.items.map (·.1) ⦄ := by
  unfold streams.keys streams.keys_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun l x => x.val ++ l.map (·.1) = m.items.map (·.1)) _ _ _ (by simp) ?_ ?_
  · intro y l x h
    have : x.val.length < Usize.max := by have := congrArg List.length h; simp at this; omega
    obtain ⟨a, b⟩ := y
    simp only [streams.keys_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, hk]
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simp [hv, ← h]⟩
  · intro x h
    simpa [streams.keys_loop.body] using h

theorem get_or_eq (h : Reads o f) (hm : Rises (read f g m)) (i : core.marker.Copy V) (k : K) (d : V) :
    ∃ v, streams.get_or o i m k d = ok v ∧ g v = (look (read f g m) (f k)).getD (g d) := by
  unfold streams.get_or
  rw [get_eq _ _ h hm, look_read]
  cases found f m k <;> simp

theorem remove_all_spec (h : Reads o f) (hm : Rises (read f g m)) (gone : Slice K) :
    streams.remove_all o m gone ⦃ m' => read f g m' = (gone.val.map f).foldl erase (read f g m) ⦄ := by
  unfold streams.remove_all streams.remove_all_loop
  refine Rust.index_loop _ (fun i x => Rises (read f g x) ∧ read f g x = ((gone.val.take i).map f).foldl erase (read f g m))
    _ _ _ _ (by simp) (by simpa using hm) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < gone.val.length := by simpa using hi
    simp only [streams.remove_all_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    obtain ⟨x', e', h'⟩ := remove_eq core.core.clone.CloneGlobal o h h1 t
    simp only [e', bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h' ▸ h1.erase _, ?_⟩
    rw [h', h2, List.take_add_one, List.map_append, List.foldl_append, ht]
    simp [hi]
  · rintro it it' x e ⟨-, h2⟩
    simp only [streams.remove_all_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h2⟩

/-! ## The orders of keys -/
theorem reads_unsigned {ty : UScalarTy} (o : core.cmp.Ord (UScalar ty)) (h : ∀ a b, o.cmp a b = ok (compare a.val b.val)) :
    Reads o (·.val) := ⟨h, fun _ _ e => UScalar.eq_of_val_eq e⟩
theorem reads_u8 : Reads core.cmp.OrdU8 (·.val) := reads_unsigned _ fun _ _ => rfl
theorem reads_u16 : Reads core.cmp.OrdU16 (·.val) := reads_unsigned _ fun _ _ => rfl
theorem reads_u32 : Reads core.cmp.OrdU32 (·.val) := reads_unsigned _ fun _ _ => rfl
theorem reads_u64 : Reads core.cmp.OrdU64 (·.val) := reads_unsigned _ fun _ _ => rfl
theorem reads_usize : Reads core.cmp.OrdUsize (·.val) := reads_unsigned _ fun _ _ => rfl

/-- The comparison of a linear order. -/
def ord {A : Type} [LinearOrder A] (a b : A) : Ordering := compare a b
theorem ord_lt {A : Type} [LinearOrder A] {a b : A} (h : a < b) : ord a b = .lt := compare_lt_iff_lt.2 h
theorem ord_self {A : Type} [LinearOrder A] (a : A) : ord a a = .eq := compare_eq_iff_eq.2 rfl
theorem ord_gt {A : Type} [LinearOrder A] {a b : A} (h : b < a) : ord a b = .gt := compare_gt_iff_gt.2 h

theorem ord_lex {A B : Type} [LinearOrder A] [LinearOrder B] (a a' : A) (b b' : B) :
    ord (toLex (a, b) : A ×ₗ B) (toLex (a', b')) = if ord a a' = .eq then ord b b' else ord a a' := by
  rcases lt_trichotomy a a' with c | rfl | c
  · rw [ord_lt c, ord_lt (Prod.Lex.toLex_lt_toLex.2 (.inl c))]; rfl
  · rw [ord_self, if_pos rfl]
    rcases lt_trichotomy b b' with d | rfl | d
    · rw [ord_lt d]; exact ord_lt (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, d⟩))
    · rw [ord_self, ord_self]
    · rw [ord_gt d]; exact ord_gt (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, d⟩))
  · rw [ord_gt c, ord_gt (Prod.Lex.toLex_lt_toLex.2 (.inl c))]; rfl

theorem reads_pair {A B A' B' : Type} [LinearOrder A'] [LinearOrder B'] {i : core.cmp.Ord A} {j : core.cmp.Ord B}
    {a : A → A'} {b : B → B'} (ha : Reads i a) (hb : Reads j b) :
    Reads (Pair.Insts.CoreCmpOrd i j) (fun x => (toLex (a x.1, b x.2) : A' ×ₗ B')) := by
  refine ⟨fun x y => ?_, fun x y e => ?_⟩
  · show Pair.Insts.CoreCmpOrd.cmp i j x y = ok (ord _ _)
    rw [ord_lex]
    simp only [Pair.Insts.CoreCmpOrd.cmp, ha.cmp, hb.cmp, bind_tc_ok, ord]
    split <;> simp [*]
  · have := Prod.mk.inj (toLex.injective e)
    exact Prod.ext (ha.inj this.1) (hb.inj this.2)

theorem ord_cons (x y : Fin 256) (a b : Common.Bytes) :
    ord (x :: a) (y :: b) = if ord x.val y.val = .eq then ord a b else ord x.val y.val := by
  rcases lt_trichotomy x y with c | rfl | c
  · rw [ord_lt (show x.val < y.val from c), ord_lt (List.cons_lt_cons_iff.2 (.inl c))]; rfl
  · rw [ord_self, if_pos rfl]
    rcases lt_trichotomy a b with d | rfl | d
    · rw [ord_lt d, ord_lt (List.cons_lt_cons_iff.2 (.inr ⟨rfl, d⟩))]
    · rw [ord_self, ord_self]
    · rw [ord_gt d, ord_gt (List.cons_lt_cons_iff.2 (.inr ⟨rfl, d⟩))]
  · rw [ord_gt (show y.val < x.val from c), ord_gt (List.cons_lt_cons_iff.2 (.inl c))]; rfl
theorem listCmp_bytes : ∀ a b : List U8, core.cmp.listCmp (fun x y => do let c ← core.cmp.OrdU8.cmp x y; ok (some c)) a b =
    ok (some (ord (Rust.bytes a) (Rust.bytes b)))
  | [], [] => by rw [core.cmp.listCmp, ord_self]
  | [], _ :: _ => by rw [core.cmp.listCmp, ord_lt (by simp)]
  | _ :: _, [] => by rw [core.cmp.listCmp, ord_gt (by simp)]
  | x :: a, y :: b => by
    rw [core.cmp.listCmp, reads_u8.cmp, listCmp_bytes a b, Rust.bytes_cons, Rust.bytes_cons, ord_cons]
    simp only [bind_tc_ok, Option.some.injEq, ord, Rust.byte_val]
    split <;> simp [*]
theorem reads_array (N : Usize) : Reads (Array.Insts.CoreCmpOrd N core.cmp.OrdU8) (Rust.bytes ·.val) := by
  refine ⟨fun a b => ?_, fun a b e => Aeneas.Std.Array.ext _ _ (Rust.bytes_injective e)⟩
  show Array.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b = _
  rw [Array.Insts.CoreCmpOrd.cmp, listCmp_bytes, bind_tc_ok]; rfl

abbrev nameOrd := Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)
theorem reads_name : Reads nameOrd toName := reads_pair reads_u8 (reads_array _)
section
variable {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P}
theorem Lawful.peer (h : Lawful c o) : Reads o id := ⟨h.cmp, Function.injective_id⟩
theorem Lawful.byLane (h : Lawful c o) : Reads (Pair.Insts.CoreCmpOrd o core.cmp.OrdU8) byLane := reads_pair h.peer reads_u8
theorem Lawful.byName (h : Lawful c o) : Reads (Pair.Insts.CoreCmpOrd o nameOrd) byName := reads_pair h.peer reads_name
end

/-! ## Sorting -/
theorem putSorted_eq (h : Reads o f) (x : K) : ∀ l : List K, ∃ r, core.slice.putSorted o x l = ok r ∧
    r.val.map f = (l.map f).orderedInsert (· ≤ ·) (f x)
  | [] => ⟨_, rfl, rfl⟩
  | y :: l => by
    obtain ⟨r, e, hr⟩ := putSorted_eq h x l
    rw [core.slice.putSorted, h.cmp, bind_tc_ok]
    by_cases c : f y < f x
    · rw [if_pos (compare_lt_iff_lt.2 c), e, bind_tc_ok]
      exact ⟨_, rfl, by simp [hr, not_le_of_gt c]⟩
    · rw [if_neg (fun d => c (compare_lt_iff_lt.1 d))]
      exact ⟨_, rfl, by simp [not_lt.1 c]⟩
theorem sorted_eq (h : Reads o f) : ∀ l : List K, ∃ r, core.slice.sorted o l = ok r ∧
    r.val.map f = (l.map f).insertionSort (· ≤ ·)
  | [] => ⟨_, rfl, rfl⟩
  | x :: l => by
    obtain ⟨r, e, hr⟩ := sorted_eq h l
    obtain ⟨t, e', ht⟩ := putSorted_eq h x r.val
    rw [core.slice.sorted, e, bind_tc_ok, e', bind_tc_ok]
    exact ⟨_, rfl, by simp [ht, hr]⟩
theorem sort_spec (h : Reads o f) (s : Slice K) :
    core.slice.Slice.sort_unstable o s ⦃ r => r.val.map f = (s.val.map f).insertionSort (· ≤ ·) ⦄ := by
  obtain ⟨r, e, hr⟩ := sorted_eq h s.val
  simp [core.slice.Slice.sort_unstable, e, hr]

/-! ## Constants -/
theorem chunk_eq : ∃ c : Usize, streams.CHUNK = ok c ∧ c.val = chunk := by
  have : streams.CHUNK ⦃ c => c.val = chunk ⦄ := by unfold streams.CHUNK; step as ⟨c, hc⟩; simpa [chunk] using hc
  exact spec_imp_exists this

theorem sat_sub {ty : UScalarTy} (x y : UScalar ty) : (UScalar.saturating_sub x y).val = x.val - y.val := by
  have := x.hBounds
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
theorem sat_add {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_add x y).val = min (x.val + y.val) (2 ^ ty.numBits - 1) := by
  have h : UScalar.max ty = 2 ^ ty.numBits - 1 := by simp [UScalar.max]
  have : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
theorem usize_sat_sub (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := sat_sub x y
theorem usize_sat_add (h : Words64) (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min (x.val + y.val) (2 ^ 64 - 1) := by
  have e : 2 ^ UScalarTy.Usize.numBits - 1 = 2 ^ 64 - 1 := by rw [← h]; simp [Usize.max, Usize.numBits]
  rw [← e]; exact sat_add x y
theorem u32_sat_add (x y : U32) : (core.num.U32.saturating_add x y).val = min (x.val + y.val) (2 ^ 32 - 1) := sat_add x y
theorem u8_sat_add (x y : U8) : (core.num.U8.saturating_add x y).val = min (x.val + y.val) 255 := sat_add x y

@[step] theorem chunk_spec : streams.CHUNK ⦃ c => c.val = chunk ⦄ := by
  obtain ⟨c, e, h⟩ := chunk_eq; simp [e, h]

/-- A loop over a vector by value. -/
theorem into_loop {T σ β : Type} (body : alloc.vec.into_iter.IntoIter T × σ → Result (ControlFlow (alloc.vec.into_iter.IntoIter T × σ) β))
    (I : List T → σ → Prop) (post : β → Prop) (v : alloc.vec.Vec T) (x : σ) (h0 : I v.val x)
    (hs : ∀ y l (it it' : alloc.vec.Vec T) x, alloc.vec.into_iter.IteratorIntoIter.next it = ok (some y, it') → I (y :: l) x →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ I l x' ⦄)
    (hd : ∀ (it it' : alloc.vec.Vec T) x, alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it') → I [] x →
      body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (v, x) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun z => (show alloc.vec.Vec T from z.1).val.length)
    (fun z => I (show alloc.vec.Vec T from z.1).val z.2) _ _ _ ?_ h0
  rintro ⟨it, x⟩ h
  have e : ∃ o, ∃ it' : alloc.vec.Vec T, alloc.vec.into_iter.IteratorIntoIter.next it = ok (o, it') ∧
      (show alloc.vec.Vec T from it).val = o.toList ++ it'.val ∧ (o = none → it'.val = []) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · exact ⟨_, _, rfl, by simp, fun _ => by assumption⟩
    · exact ⟨_, _, rfl, by simp [*], by simp⟩
  obtain ⟨o, it', e, e1, e2⟩ := e
  dsimp only at h
  cases o with
  | none =>
    rw [e1, e2 rfl] at h
    exact spec_mono (hd it it' x e h) (by rintro _ ⟨y, rfl, h⟩; exact h)
  | some y =>
    rw [e1] at h
    exact spec_mono (hs y _ it it' x e h) (by rintro _ ⟨x', rfl, h⟩; exact ⟨h, by simp [e1]⟩)

theorem address_spec {P : Type} {c : core.clone.Clone P} (hc : ∀ p, c.clone p = ok p) (out : alloc.vec.Vec (P × streams.Message))
    (p : P) (v : alloc.vec.Vec streams.Message) (hl : out.val.length + v.val.length ≤ Usize.max) :
    streams.address c out p v ⦃ r => r.val = out.val ++ v.val.map (p, ·) ⦄ := by
  unfold streams.address streams.address_loop
  rw [alloc.vec.IntoIteratorVec.into_iter]
  erw [bind_tc_ok]
  refine into_loop _ (fun l (x : alloc.vec.Vec (P × streams.Message)) => x.val ++ l.map (p, ·) = out.val ++ v.val.map (p, ·)) _ _ _ rfl ?_ ?_
  · intro y l it it' x e h
    have : x.val.length < Usize.max := by have := congrArg List.length h; simp at this; omega
    simp only [streams.address_loop.body, e]
    erw [bind_tc_ok, uncurry_apply_pair]
    simp only [hc, bind_tc_ok]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by simp [hw, ← h]⟩
  · intro it it' x e h
    simp only [streams.address_loop.body, e]
    erw [bind_tc_ok, uncurry_apply_pair]
    simpa using h

theorem Says.nil : Says (alloc.vec.Vec.new streams.Message) [] := by simp [Says]
theorem Says.length {v l} (h : Says v l) : v.val.length = l.length := by simpa using congrArg List.length h

end Refine.ChainStreams
