import Refine.Yedoma.Proof.Orders.Parse
import Refine.Yedoma.Proof.Orders.Fits
/-! # The decoder of orders -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)

theorem byteAt_bytes (b : Slice U8) {i : ℕ} (h : i < b.val.length) : byteAt (bytes b.val) i = b.val[i].val := bytes_getD h
theorem take_new_spec (b : Slice U8) (a n : Usize) (h : a.val + 2 * n.val ≤ b.val.length) :
    items.take_new b a n ⦃ r => r.val.map New.of = readNews (bytes b.val) a.val n.val ⦄ := by
  have := b.property
  unfold items.take_new items.take_new_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec items.New) => r.val.map New.of = readNews (bytes b.val) a.val k) _ _ _ _ (by simp)
    (by simp [readNews]) ?_ ?_
  · intro i it it' r hi e hr
    have hl : r.val.length = i.val := by simpa [readNews] using congrArg List.length hr
    simp only [items.take_new_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨o, eo⟩
    refine ⟨o, rfl, ?_⟩
    rw [eo, List.map_append, hr, readNews, readNews, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, readNew, New.of, U8.cast_Usize_val_eq]
    rw [byteAt_bytes b (by omega), byteAt_bytes b (by omega), e3, e8]
    simp only [e2, e1, e7, e6, e5]
  · intro it it' r e hr
    simp only [items.take_new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩
theorem take_named_spec (b : Slice U8) (a n : Usize) (h : a.val + 3 ≤ b.val.length) (h9 : 9 + 64 * byteAt (bytes b.val) 8 ≤ b.val.length) :
    items.take_named b a n ⦃ x g => Named.of x = readNamed (bytes b.val) a.val ∧ (g = true ↔ GoodNamed (bytes b.val) a.val n.val) ⦄ := by
  have := b.property
  have := usize_big
  unfold items.take_named
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have l2 : i2.val < 256 := i2.hBounds
  have l5 : i5.val < 256 := i5.hBounds
  have l0 : i.val < 256 := i.hBounds
  have c2 := U8.cast_Usize_val_eq i2
  have c5 := U8.cast_Usize_val_eq i5
  have c0 := U8.cast_Usize_val_eq i
  step as ⟨i7, e7⟩
  step as ⟨ix, ex⟩
  step as ⟨i8, e8⟩
  have c8 := U8.cast_Usize_val_eq i8
  have b0 : byteAt (bytes b.val) a.val = i.val := by rw [byteAt_bytes b (by omega), ei]
  have b8 : byteAt (bytes b.val) 8 = i8.val := by rw [byteAt_bytes b (by omega), e8]
  have bx : indexAt (bytes b.val) a.val = ix.val := by
    rw [indexAt, byteAt_bytes b (by omega), byteAt_bytes b (by omega), ex, e7, c2, c5, e2, e5]
    simp only [e1, e4]
  simp only [readNamed, GoodNamed, b0, b8, bx]
  split <;> rename_i u
  · have u : i.val = 0 := by rw [← c0, u]; rfl
    simp [u, Named.of]
  · have u : i.val ≠ 0 := fun v => u (UScalar.eq_of_val_eq (by rw [c0, v]; rfl))
    split <;> rename_i w
    · have w : i8.val < i.val := by scalar_tac
      simp [u, w, Named.of]
    · have w : ¬ i8.val < i.val := by scalar_tac
      show ((UScalar.cast .Usize i - 1#usize : Result Usize) >>= _) ⦃ _ ⦄
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      step as ⟨i12, e12⟩
      step as ⟨i13, e13⟩
      step as ⟨s1, es1, el1⟩
      step as ⟨s2, es2⟩
      · simp [el1]; omega
      have m : profile.MOST.val = 64 := by simp [profile.MOST]
      step as ⟨i14, e14⟩
      rw [if_neg (by omega), if_neg (by omega)]
      refine ⟨?_, by simp [e14, m]⟩
      simp only [Named.of, Name.of, Named.carried.injEq, Name.mk.injEq, and_true]
      refine Aeneas.Std.Array.ext _ _ (bytes_injective (Eq.trans ?_ (bytes_arr 64#usize _).symm))
      have l : s2.val.length = 64 := by rw [es2]; exact el1.trans (by omega)
      have v : ((Array.repeat 64#usize 0#u8).from_slice s2).val = s2.val := by simp [Array.from_slice, l]
      refine (congrArg bytes v).trans ((ofFn_fix 64 (bytes s2.val) (by simpa using l)).symm.trans
        (congrArg List.ofFn (funext fun j : Fin 64 => ?_)))
      have hj := j.isLt
      simp only [fix, es2, es1, List.slice, bytes_take, bytes_drop, List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega), show i11.val = 9 + 64 * (i.val - 1) by omega]
theorem take_attempts_spec (b : Slice U8) (a n k f : Usize) (h : a.val + 6 * n.val ≤ b.val.length)
    (h9 : 9 + 64 * byteAt (bytes b.val) 8 ≤ b.val.length) :
    items.take_attempts b a n (Array.make 2#usize [k, f]) ⦃ r g =>
      r.val.map (fun x => (Named.of x.val[0]!, Named.of x.val[1]!)) =
        (List.range n.val).map (fun i => (readNamed (bytes b.val) (a.val + 6 * i), readNamed (bytes b.val) (a.val + 6 * i + 3))) ∧
      (g = true ↔ ∀ i < n.val, GoodNamed (bytes b.val) (a.val + 6 * i) k.val ∧ GoodNamed (bytes b.val) (a.val + 6 * i + 3) f.val) ⦄ := by
  have := b.property
  unfold items.take_attempts items.take_attempts_loop
  refine index_loop _ (fun m (r : alloc.vec.Vec (Array items.Named 2#usize) × Bool) =>
    r.1.val.map (fun x => (Named.of x.val[0]!, Named.of x.val[1]!)) =
        (List.range m).map (fun i => (readNamed (bytes b.val) (a.val + 6 * i), readNamed (bytes b.val) (a.val + 6 * i + 3))) ∧
      (r.2 = true ↔ ∀ i < m, GoodNamed (bytes b.val) (a.val + 6 * i) k.val ∧ GoodNamed (bytes b.val) (a.val + 6 * i + 3) f.val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨r, g⟩ hi e ⟨hr, hg⟩
    dsimp only at hr hg
    have hl : r.val.length = i.val := by simpa using congrArg List.length hr
    simp only [items.take_attempts_loop.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (take_named_spec b i1 i2 (by omega) h9) ?_
    rintro ⟨x, gx⟩ ⟨hx, hgx⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (take_named_spec b i5 i6 (by omega) h9) ?_
    rintro ⟨y, gy⟩ ⟨hy, hgy⟩
    have k2 : i2 = k := by simpa using e2
    have k6 : i6 = f := by simpa using e6
    rw [k2, show i1.val = a.val + 6 * i.val by omega] at hgx
    rw [k6, show i5.val = a.val + 6 * i.val + 3 by omega] at hgy
    rw [show i1.val = a.val + 6 * i.val by omega] at hx
    rw [show i5.val = a.val + 6 * i.val + 3 by omega] at hy
    cases gx
    all_goals
      simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok]
      step as ⟨o, eo⟩
      refine ⟨_, rfl, by dsimp only; rw [eo, List.map_append, hr, List.range_succ, List.map_append]; simp [hx, hy], ?_⟩
      simp only [Nat.forall_lt_succ_right, ← hg, ← hgx, ← hgy]
      simp
  · rintro it it' ⟨r, g⟩ e hr
    simp only [items.take_attempts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem twice_spec (x : items.Order) (h : (Order.of x).Small) : items.Order.twice x ⦃ r => (r = true ↔ ¬ (Order.of x).Once) ⦄ := by
  have := small_lengths x h
  have := usize_big
  have hn := (Order.of x).named_length
  have ha : (Order.of x).attempts.length = x.attempts.val.length := by simp [Order.of]
  unfold items.Order.twice items.Order.twice_loop0
  step as ⟨n, en⟩
  have en : n.val = 2 * x.attempts.val.length := by simpa using en
  let C (i k : ℕ) : Prop := ∃ a ∈ (Order.of x).named[i]?, ∃ b ∈ (Order.of x).named[k]?, Clash a b
  refine index_loop _ (fun m (r : Bool) => r = true ↔ ∃ i < m, ∃ k < i, C i k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    simp only [items.Order.twice_loop0.body, e, bind_tc_ok]
    have inner : items.Order.twice_loop0_loop0 ⟨0#usize, i⟩ x.attempts r i ⦃ s => (s = true ↔ r = true ∨ ∃ k < i.val, C i.val k) ⦄ := by
      unfold items.Order.twice_loop0_loop0
      refine index_loop _ (fun m (s : Bool) => s = true ↔ r = true ∨ ∃ k < m, C i.val k) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro k it it' s hk e hs
        simp only [items.Order.twice_loop0_loop0.body, e, bind_tc_ok]
        refine read_named x i (by omega) (fun _ n => _) _ fun _ a _ ea => ?_
        refine read_named x k (by omega) (fun _ n => _) _ fun _ b _ eb => ?_
        step as ⟨c, ec⟩
        have key (t : Bool) (ht : t = true ↔ C i.val k.val) : (s || t) = true ↔ r = true ∨ ∃ j < k.val + 1, C i.val j := by
          rw [Nat.exists_lt_succ_right, Bool.or_eq_true, hs, ht, or_assoc]
        have hC : C i.val k.val ↔ Clash (Named.of a, sideKind i.val) (Named.of b, sideKind k.val) := by simp [C, ea, eb]
        have sk : sideKind i.val = sideKind k.val ↔ i.val % 2 = k.val % 2 := by
          rcases Nat.mod_two_eq_zero_or_one i.val with u | u <;> rcases Nat.mod_two_eq_zero_or_one k.val with v | v <;>
            simp [sideKind, u, v]
        split <;> rename_i u
        · step as ⟨i5, e5⟩
          step as ⟨i6, e6⟩
          split <;> rename_i v
          · simp only [bind_tc_ok]
            exact (spec_ok _).2 ⟨_, rfl, key _ (by simpa [hC, Clash, ec.1 u] using .inl (sk.2 (by rw [← e5, ← e6, v])))⟩
          · have v : ¬ sideKind i.val = sideKind k.val := fun w => v (UScalar.eq_of_val_eq (by rw [e5, e6, sk.1 w]))
            cases a <;> simp only [bind_tc_ok]
            · exact (spec_ok _).2 ⟨_, rfl, key _ (by simp [hC, Clash, v, Named.of])⟩
            · exact (spec_ok _).2 ⟨_, rfl, key _ (by simpa [hC, Clash, Named.of] using ec.1 u)⟩
        · simp only [bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, key _ (by simp [hC, Clash, mt ec.2 u])⟩
      · intro it it' s e hs
        simp only [items.Order.twice_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hs⟩
    exact spec_bind inner fun s hs => (spec_ok _).2 ⟨_, rfl, by rw [Nat.exists_lt_succ_right, hs, hr]⟩
  · intro it it' r e hr
    simp only [items.Order.twice_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, once_iff, List.pairwise_iff_getElem]
    push Not
    refine ⟨fun ⟨i, hi, k, hk, a, ea, b, eb, c⟩ => ?_, fun ⟨k, i, hk, hi, lt, c⟩ =>
      ⟨i, by omega, k, lt, _, List.getElem?_eq_getElem hi, _, List.getElem?_eq_getElem hk, c⟩⟩
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ea
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 eb
    exact ⟨k, i, ‹_›, ‹_›, hk, c⟩
theorem vec_ne (v : alloc.vec.Vec U8) (s : Slice U8) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne Global core.cmp.PartialEqU8 v s = ok (decide (bytes v.val ≠ bytes s.val)) := by
  have l (a b : List U8) (h : a.length = b.length) : core.cmp.listEq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
    induction a generalizing b with
    | nil => cases b <;> simp_all [core.cmp.listEq]
    | cons x a ih =>
      cases b with
      | nil => cases h
      | cons y b => by_cases e : x = y <;> simp [core.cmp.listEq, e, ih b (by simpa using h)]
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne core.cmp.sameList
  simp only [ne_eq, bytes_injective.eq_iff]
  split <;> rename_i h
  · rw [l _ _ h]; simp [Functor.map]
  · have : v.val ≠ s.val := fun e => h (by rw [e])
    simp [this, Functor.map]
@[step] theorem order_decode_spec (c : profile.Profile) (U : U32) (b : Slice U8) :
    items.Order.decode c U b ⦃ r => Matches (Order.of · = ·) r (Order.decode (.of c) U (bytes b.val)) ⦄ := by
  have := usize_big
  have m : profile.MOST.val = 64 := by simp [profile.MOST]
  rw [decode_eq]
  unfold items.Order.decode
  dsimp only
  split <;> rename_i u
  · have u : b.val.length < 9 := by scalar_tac
    rw [if_neg fun h => by have := h.1.2.2.2.2.2; rw [bytes_length, namedFrom] at this; omega]
    simp [Matches]
  have u : 9 ≤ b.val.length := by scalar_tac
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have r (j : ℕ) (x : U8) (hj : j < b.val.length) (e : x = b.val[j]) : (UScalar.cast .Usize x).val = byteAt (bytes b.val) j := by
    rw [U8.cast_Usize_val_eq, byteAt_bytes b hj, e]
  have b4 := r 4 i1 (by omega) e1
  have b5 := r 5 i2 (by omega) e2
  have b6 := r 6 i3 (by omega) e3
  have b7 := r 7 i4 (by omega) e4
  have b8 := r 8 i5 (by omega) e5
  generalize UScalar.cast .Usize i1 = kept at *
  generalize UScalar.cast .Usize i2 = fresh at *
  generalize UScalar.cast .Usize i3 = count at *
  generalize UScalar.cast .Usize i4 = gates at *
  generalize UScalar.cast .Usize i5 = listed at *
  have l4 := byteAt_lt (bytes b.val) 4
  have l5 := byteAt_lt (bytes b.val) 5
  have l6 := byteAt_lt (bytes b.val) 6
  have l7 := byteAt_lt (bytes b.val) 7
  have l8 := byteAt_lt (bytes b.val) 8
  step as ⟨i6, e6⟩
  step as ⟨parts, ep⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨named, en⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  have nf : named.val = namedFrom (bytes b.val) := by rw [namedFrom]; omega
  split <;> rename_i v
  · rw [if_neg fun h => ?_]
    · simp [Matches]
    · obtain ⟨a4, a5, a6, a7, a0, al⟩ := h.1
      rw [bytes_length] at al
      simp [UScalar.eq_equiv, UScalar.le_equiv] at v
      omega
  have sz : BodySized (bytes b.val) := by
    simp [UScalar.eq_equiv, UScalar.le_equiv] at v
    rw [BodySized, bytes_length]
    omega
  obtain ⟨a4, a5, a6, a7, a0, al⟩ := id sz
  rw [bytes_length] at al
  step as ⟨j0, f0⟩
  step as ⟨j1, f1⟩
  step as ⟨j2, f2⟩
  step as ⟨j3, f3⟩
  refine spec_bind (take_attempts_spec b named count kept fresh (by omega) (by omega)) ?_
  rintro ⟨attempts, good⟩ ⟨ha, hg⟩
  step as ⟨i21, e21⟩
  step as ⟨i22, e22⟩
  refine spec_bind (take_new_spec b i22 fresh (by omega)) fun fr hf => spec_bind (take_new_spec b parts kept (by omega)) fun ke hk => ?_
  have on : core.num.U32.from_le_bytes (Array.make 4#usize [j0, j1, j2, j3]) = word32 (number ((bytes b.val).take 4)) := by
    rw [← word32_of_val (core.num.U32.from_le_bytes _), u32_from_le, ← bytes_take]
    congr 3
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have : i < 4 := by simpa using h1
    interval_cases i <;> simp [f0, f1, f2, f3]
  generalize hx : (⟨core.num.U32.from_le_bytes (Array.make 4#usize [j0, j1, j2, j3]), ke, fr, attempts, gates⟩ : items.Order) = x
  have ex : Order.of x = parse (bytes b.val) := by
    rw [← hx, Order.of, parse, on, hk, hf, ha, b7, nf, b6, b5, b4, show parts.val = 9 + 64 * byteAt (bytes b.val) 8 by omega,
      show i22.val = 9 + 64 * byteAt (bytes b.val) 8 + 2 * byteAt (bytes b.val) 4 by omega]
  have sm : (Order.of x).Small := by
    rw [ex]; simp only [Order.Small, parse, readNews, List.length_map, List.length_range, lanes]; omega
  have gd : good = true ↔ AllGood (bytes b.val) := by rw [hg, AllGood, nf, b6, b5, b4]
  refine spec_bind (twice_spec x sm) fun t ht => spec_bind (order_encode_spec x sm) fun w hw => ?_
  rw [vec_ne, bind_tc_ok, hw]
  rw [ex] at ht ⊢
  split <;> rename_i z
  · rw [if_neg fun h => by simp [gd.2 h.2.1, ht, h.2.2.1, h.2.2.2] at z]
    simp [Matches]
  · simp [gd, ht] at z
    rw [if_pos ⟨sz, z⟩]
    refine spec_bind (sets_spec c U _) fun s hs => ?_
    have : (parse (bytes b.val)).online = core.num.U32.from_le_bytes (Array.make 4#usize [j0, j1, j2, j3]) := on.symm
    rw [this]
    split <;> rename_i y
    · rw [if_pos (hs.1 y)]; simpa [Matches] using ex
    · rw [if_neg (mt hs.2 y)]; simp [Matches]

end Refine.Yedoma
