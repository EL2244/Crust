import Refine.Seed.Statement.Table
import Refine.Seed.Proof.Vectors
import Refine.Seed.Proof.Pack
import Refine.Seed.Proof.Tree

/-! # Reading any table: the test of a field, and the seed -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Rust Result ControlFlow Finset

/-! ## Places, sets, keys and equality -/

@[step] theorem place_spec (l : Slice U16) (x : U16) :
    setup.place l x ⦃ r => r.map (·.val) = l.val.idxOf? x ⦄ := by
  unfold setup.place setup.place_loop
  refine span_scan stepsSize _ (fun k => ∀ j, (h : j < l.val.length) → j < k → l.val[j] ≠ x) _ _ _ (by simp) ?_ ?_
  · rintro i it it' - hi e h
    unfold setup.place_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < l.val.length := by scalar_tac
    step as ⟨a, ha⟩
    split
    · simp only [spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      symm
      rw [Option.map_some, List.idxOf?_eq_some_iff]
      exact ⟨hi', by rw [← ha]; assumption, fun j hj => h j (by omega) hj⟩
    · simp only [spec_ok]
      refine .inl ⟨trivial, fun j hj hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · exact h j hj c
      · rw [← ha]; assumption
  · rintro it it' e h
    unfold setup.place_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    symm
    rw [Option.map_none, List.idxOf?_eq_none_iff]
    intro hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact h j hj (by simp; omega) rfl

@[step] theorem key_at_spec (b : Slice U8) (a : Usize) (h : a.val + 32 ≤ b.length) :
    wire.key_at b a ⦃ r => key r = keyAt b.val a.val ⦄ := by
  have hK : wire.KEY.val = 32 := by unfold wire.KEY; rfl
  unfold wire.key_at
  step*
  · simp only [Slice.length, s_post, Array.repeat_val, List.length_replicate]; scalar_tac
  · have hl : s2.val.length = (32#usize : Usize).val := by rw [s2_post]; scalar_tac
    funext k
    have hk := k.isLt
    have hb : a.val + k.val < b.val.length := by scalar_tac
    unfold key keyAt
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ hl, s2_post, s1_post]
    congr 1
    simp [List.slice, i_post, hK, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hb]

theorem or_zero (a b : U16) : (a ||| b) = 0#u16 ↔ a = 0#u16 ∧ b = 0#u16 := by
  simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_or]
  exact BitVec.or_eq_zero_iff
theorem xor_zero (a b : U16) : (a ^^^ b) = 0#u16 ↔ a = b := by
  simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_xor]
  exact BitVec.xor_eq_zero_iff

@[step] theorem equal_spec (a b : Slice U16) : field.equal a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold field.equal field.equal_loop
  dsimp only
  split
  · exact (spec_ok _).2 ⟨by simp, fun e => absurd (congrArg List.length e) (by scalar_tac)⟩
  have h : a.val.length = b.val.length := by scalar_tac
  apply spec_bind (index_loop _ (fun k (d : U16) => (d = 0#u16 ↔ ∀ i < k, a.val[i]! = b.val[i]!))
    (fun d : U16 => (d = 0#u16 ↔ ∀ i < a.length, a.val[i]! = b.val[i]!)) _ _ _ (by simp) (by simp) ?_ ?_)
  · intro d hd
    rw [spec_ok, decide_eq_true_iff, hd]
    refine ⟨fun c => List.ext_getElem h fun i h1 h2 => ?_, fun c i _ => by rw [c]⟩
    have := c i h1
    rwa [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this
  · rintro i it it' d hi e h1
    unfold field.equal_loop.body
    simp only [e, bind_tc_ok]
    step*
    have hi' : i.val < a.val.length := by scalar_tac
    have e3 : i3 = i1 ^^^ i2 := by scalar_tac
    have e4 : difference1 = d ||| i3 := by scalar_tac
    refine ⟨_, rfl, ?_⟩
    rw [e4, or_zero, e3, xor_zero, h1, i1_post, i2_post, Nat.forall_lt_succ_right, getElem!_pos a.val i.val hi',
      getElem!_pos b.val i.val (by scalar_tac)]
  · rintro it it' d e h1
    unfold field.equal_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h1⟩

/-- The wipe of a slice returns. -/
theorem wipes (s : Slice U16) :
    Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes s ⦃ _ => True ⦄ := by
  have each (inst : zeroize.DefaultIsZeroes U16) (d : U16) (hd : inst.coredefaultDefaultInst.default = ok d) (l : List U16) :
      zeroize.each (zeroize.Zeroize.Blanket.zeroize inst) l = ok ⟨List.replicate l.length d, by simp⟩ := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [zeroize.each, zeroize.Zeroize.Blanket.zeroize, hd, ih, List.replicate_succ]
  unfold Slice.Insts.ZeroizeZeroize.zeroize
  rw [each _ 0#u16 rfl]
  simp

/-- The parties of the first k bits. -/
def setBelow (b : List U8) (a k : ℕ) : List ℕ := (List.range k).filterMap fun i =>
  if (b.getD (a + i / 8) 0#u8).val.testBit (i % 8) then some (i + 1) else none

@[step] theorem set_of_spec (b : Slice U8) (a n : Usize) (h : a.val + 16 ≤ b.length) :
    setup.set_of b a n ⦃ r => r.map (fun v => nats v.val) =
      if ∀ x ∈ setOf b.val a.val, x ≤ n.val then some (setOf b.val a.val) else none ⦄ := by
  have hM : setup.MAX_PARTIES.val = 128 := by unfold setup.MAX_PARTIES; rfl
  unfold setup.set_of setup.set_of_loop
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec U16) => nats v.val = setBelow b.val a.val k ∧
    ∀ x ∈ setBelow b.val a.val k, x ≤ n.val) _ _ _ _ (by simp [setBelow, nats]) ?_ ?_
  · rintro k it it' v - hk e ⟨h1, h2⟩
    unfold setup.set_of_loop.body
    simp only [e, bind_tc_ok]
    have hl : v.val.length ≤ k.val := by
      have := congrArg List.length h1
      have := List.length_filterMap_le (fun i => if (b.val.getD (a.val + i / 8) 0#u8).val.testBit (i % 8) then some (i + 1) else none)
        (List.range k.val)
      simp only [nats, setBelow, List.length_map, List.length_range] at *
      omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have bit : i5 = 1#u8 ↔ (b.val.getD (a.val + k.val / 8) 0#u8).val.testBit (k.val % 8) = true := by
      have e2 : b.val.getD (a.val + k.val / 8) 0#u8 = i2 := by
        rw [hi2, List.getD_eq_getElem _ _ (by scalar_tac)]; congr 1; omega
      have e5 : i5.val = i2.val >>> (k.val % 8) &&& 1 := by rw [hi5, UScalar.val_and, hi4, hi3]; rfl
      rw [e2, Nat.testBit, Nat.and_comm, ← e5, UScalar.eq_equiv]
      have : i5.val ≤ 1 := by rw [e5]; exact Nat.and_le_right
      simp; omega
    have next : setBelow b.val a.val (k.val + 1) = setBelow b.val a.val k.val ++
        if i5 = 1#u8 then [k.val + 1] else [] := by
      unfold setBelow
      rw [List.range_succ, List.filterMap_append]
      congr 1
      by_cases c : i5 = 1#u8
      · rw [if_pos c, List.filterMap_cons_some (by rw [if_pos (bit.1 c)])]; rfl
      · rw [if_neg c, List.filterMap_cons_none (by rw [if_neg (mt bit.2 c)])]; rfl
    rw [next]
    split
    · split
      · simp only [spec_ok]
        refine .inr ⟨_, rfl, (if_neg fun hn => ?_).symm⟩
        have := hn (k.val + 1) (List.mem_filterMap.2 ⟨k.val, List.mem_range.2 (by omega), by rw [if_pos (bit.1 ‹_›)]⟩)
        scalar_tac
      · step as ⟨i6, hi6⟩
        have e6 : i6.val = k.val := by rw [hi6]; scalar_tac
        step as ⟨i7, hi7⟩
        step as ⟨v1, hv1⟩
        refine .inl ⟨_, rfl, by rw [hv1, ← h1, ← e6, ← hi7]; simp [nats], ?_⟩
        rw [List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨h2, by scalar_tac⟩
    · simp only [spec_ok]
      exact .inl ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · rintro it it' v e ⟨h1, h2⟩
    unfold setup.set_of_loop.body
    simp only [e, bind_tc_ok]
    rw [show max (0#usize : Usize).val setup.MAX_PARTIES.val = 128 by rw [hM]; rfl] at h1 h2
    exact ⟨_, rfl, by rw [Option.map_some, h1]; exact (if_pos h2).symm⟩

/-! ## The plan -/

@[step] theorem keyed_below_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) :
    setup.Plan.keyed_below p u ⦃ r => r.val = keyedBelow p u.val ⦄ := by
  obtain ⟨-, -, -, -, -, -, h1, -⟩ := h
  unfold setup.Plan.keyed_below keyedBelow
  step*
  have := Nat.div_le_self i1.val p.every.val
  scalar_tac

@[step] theorem rank_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) :
    setup.Plan.rank p u ⦃ r => r.map (·.val) = rankOf p u.val ⦄ := by
  unfold setup.Plan.rank setup.Plan.keyed rankOf
  step as ⟨below, hb⟩
  obtain ⟨-, -, -, h1, -, h2, -, h3, -⟩ := h
  have := usize_big
  split
  · have : below.val * p.every.val ≤ 2 ^ 14 * 2 ^ 16 := Nat.mul_le_mul (by scalar_tac) h3
    step*
    · rw [if_pos ⟨hb ▸ ‹below < p.count›, by rw [← hb, ← x_post, ← i_post, ‹i = u›]⟩, ← hb]; rfl
    · rw [if_neg (fun c => ‹¬ i = u› (UScalar.eq_of_val_eq (by rw [i_post, x_post, hb]; exact c.2)))]; rfl
  · simp only [spec_ok]
    rw [if_neg (by rw [← hb]; scalar_tac)]; rfl

@[step] theorem pad_len_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) :
    setup.Plan.pad_len p u ⦃ r => r.val = padLen p u.val ⦄ := by
  have hW : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
  have hT : setup.TAIL.val = 205 := by unfold setup.TAIL; rfl
  unfold setup.Plan.pad_len padLen
  step as ⟨o, ho⟩
  rw [← ho, Option.isSome_map]
  step*

theorem padLen_cases (p : setup.Plan) (u : ℕ) : padLen p u = 21 ∨ padLen p u = 226 := by
  unfold padLen; split <;> simp

@[step] theorem own_len_spec (hd : table.Head) (st : setup.Setup) (u : Usize) (h : PlanOk st.plan)
    (ht : st.t.val ≤ hd.dealers.length)
    (hm : 21 * hd.dealers.length + padLen st.plan u.val * (hd.dealers.length - st.t.val) ≤ Usize.max) :
    table.Head.own_len hd st u ⦃ r =>
      r.val = 21 * hd.dealers.length + padLen st.plan u.val * (hd.dealers.length - st.t.val) ⦄ := by
  have hW : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
  unfold table.Head.own_len
  step*

/-! ## Tags and the test of a key -/

@[step] theorem tag_spec (g x y : Slice U16) (hg : 21 + x.length ≤ g.length + 1) (rg : Reduced g.val)
    (rx : Reduced x.val) (hy : 21 ≤ y.length) :
    table.tag g x y ⦃ r => Reduced r.val ∧ fvs r.val = tagOf (fvs g.val) (fvs x.val) (fvs y.val) ⦄ := by
  unfold table.tag
  apply spec_bind (hankel_at 21#usize g x (by simpa using hg) rg rx)
  intro out hout
  step*
  have hl : s1.val.length = 21 := by
    have := congrArg List.length s1_post1
    simp only [fvs, List.length_map, List.length_zipWith, s_post] at this
    scalar_tac
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simpa using hl)]
  refine ⟨s1_post, ?_⟩
  rw [s1_post1, s_post]
  have ho : out.val.length = 21 := by simp
  apply List.ext_getElem (by simp only [fvs, tagOf, List.length_map, List.length_zipWith, List.length_ofFn]; scalar_tac)
  intro i h1 h2
  have hi : i < 21 := by simpa [tagOf] using h2
  simp only [tagOf, List.getElem_ofFn, List.getElem_zipWith]
  rw [add_comm, List.getD_eq_getElem _ _ (by simp only [fvs, List.length_map]; scalar_tac)]
  congr 1
  have := hout i (by simpa using hi)
  rw [getElem!_pos out.val i (by omega)] at this
  simp only [fvs, List.getElem_map, fv, this, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_range]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun k => ?_
  have hk : k.val < x.val.length := k.isLt
  have hk' : i + k.val < g.val.length := by scalar_tac
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', fv]

theorem pair_spec [varve.Ext] {pl : setup.Plan} {run : Std.Array U8 48#usize} {pd : ℕ → ℕ → ℕ → Key → List F}
    (hp : PadIs pl run pd) (u : Usize) (j h : U16) (m : Usize) (κ : Std.Array U8 32#usize) (hu : u.val < 2 ^ 32)
    (hj : j.val < 256) (hh : h.val < 256) (hm : m.val = padLen pl u.val) :
    table.pair run u j h m κ ⦃ e => e.length = m.val + 21 ∧ Reduced e.val ∧ fvs e.val = pd u.val j.val h.val (key κ) ⦄ := by
  have hW : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
  have := padLen_cases pl u.val
  have := usize_big
  unfold table.pair
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  apply spec_bind (Usize.add_spec (x := m) (y := setup.WIDTH) (by omega))
  intro i3 hi3
  have e : i.val = u.val := by rw [hi]; scalar_tac
  have e1 : i1.val = j.val := by rw [hi1]; scalar_tac
  have e2 : i2.val = h.val := by rw [hi2]; scalar_tac
  refine spec_mono (hp i i1 i2 κ i3 (by rw [e]; omega)) fun r ⟨a, b, c⟩ => ⟨by omega, b, by rw [c, e, e1, e2]⟩

theorem fvs_inj {a b : List U16} (ha : Reduced a) (hb : Reduced b) (h : fvs a = fvs b) : a = b := by
  have hl : a.length = b.length := by simpa [fvs] using congrArg List.length h
  apply List.ext_getElem hl
  intro i h1 h2
  have e : fv a[i] = fv b[i] := by simpa [fvs] using List.getElem_of_eq h (i := i) (by simpa [fvs] using h1)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rw [Nat.mod_eq_of_lt (ha _ (List.getElem_mem h1)), Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))] at this
  exact UScalar.eq_of_val_eq this

theorem zip_zeros : ∀ (A : List F) (m : ℕ), A.length ≤ m → List.zipWith (· + ·) A (List.replicate m 0) = A
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | a :: A, m + 1, h => by simp [List.replicate_succ, zip_zeros A m (by simpa using h)]

theorem Reduced.take {l : List U16} (h : Reduced l) (n : ℕ) : Reduced (l.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem Reduced.drop {l : List U16} (h : Reduced l) (n : ℕ) : Reduced (l.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem fvs_take (l : List U16) (n : ℕ) : fvs (l.take n) = (fvs l).take n := List.map_take
theorem fvs_drop (l : List U16) (n : ℕ) : fvs (l.drop n) = (fvs l).drop n := List.map_drop
theorem fvs_length (l : List U16) : (fvs l).length = l.length := List.length_map _
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem gives_spec [varve.Ext] {pl : setup.Plan} {hd : table.Head} {pd : ℕ → ℕ → ℕ → Key → List F}
    (hp : PadIs pl hd.run pd) (hc : hd.coin.length = 246) (rc : Reduced hd.coin.val)
    (u : Usize) (j h : U16) (m : Usize) (κ : Std.Array U8 32#usize) (off e : Slice U16) (hu : u.val < 2 ^ 32)
    (hj : j.val < 256) (hh : h.val < 256) (hm : m.val = padLen pl u.val) (ho : off.length ≤ m.val)
    (he : e.length = 21) (re : Reduced e.val) :
    table.gives hd u j h m κ off e ⦃ r => (∀ y ∈ r, Reduced y.val ∧ y.length = m.val) ∧ r.map (fun y => fvs y.val) =
      givesAny pd (fvs hd.coin.val) m.val u.val j.val h.val (key κ) (fvs off.val) (fvs e.val) ⦄ := by
  have := padLen_cases pl u.val
  unfold table.gives
  apply spec_bind (pair_spec hp u j h m κ hu hj hh hm)
  rintro both ⟨b1, b2, b3⟩
  step as ⟨s1, hs1, l1⟩
  step as ⟨s2, hs2, l2⟩
  have hs1' : s1.val = both.val.take m.val := by simpa [List.slice] using hs1
  apply spec_bind (tag_spec _ s1 s2 (by simp only [Slice.length, deref_val]; scalar_tac) (by rwa [deref_val])
    (hs1' ▸ Reduced.take b2 _) (by scalar_tac))
  rintro found ⟨f1, f2⟩
  rw [deref_val, hs1', hs2, fvs_take, fvs_drop, b3] at f2
  step as ⟨s3, hs3⟩
  have e3 : s3.val = found.val := by rw [hs3]; simp
  have l3 : found.val.length = 21 := by simp
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  subst hb1
  have same : b1 = true ↔ fvs found.val = fvs e.val := by
    rw [hb, e3]
    exact ⟨fun c => by rw [c], fvs_inj f1 re⟩
  unfold givesAny
  dsimp only
  rw [← f2]
  split
  · step as ⟨s0, back0, w1, w2, w3⟩
    (try dsimp only); refine spec_bind (wipes s0) fun s0' _ => ?_
    step as ⟨both1, t1⟩
    replace t1 : both1.val = both.val.take m.val := by
      rw [t1, w3, List.setSlice!, List.append_assoc, List.take_left' (by simp; scalar_tac)]
    have lb : both1.val.length = m.val := by rw [t1, List.length_take]; scalar_tac
    step as ⟨s4, back, t4, l4, t5⟩
    step as ⟨s5, r5, t6⟩
    have l5 : s5.val.length = off.val.length := by
      have := congrArg List.length t6
      simp only [fvs_length, List.length_zipWith] at this
      scalar_tac
    have eb : (back s5).val = s5.val ++ both1.val.drop off.val.length := by
      rw [t5, List.setSlice!]
      simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add]
      rw [min_eq_left (by scalar_tac), List.take_length, l5]
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain rfl : back s5 = y := by simpa using hy
      refine ⟨?_, by simp only [alloc.vec.Vec.length, eb, List.length_append, List.length_drop]; scalar_tac⟩
      rw [eb, t1]
      exact List.forall_mem_append.2 ⟨r5, Reduced.drop (Reduced.take b2 _) _⟩
    · rw [if_pos (same.1 ‹_›), Option.map_some, eb, ← b3, ← fvs_take, ← t1]
      congr 1
      conv_rhs => rw [← List.take_append_drop off.val.length both1.val]
      unfold fvs at t6 ⊢
      rw [List.map_append, List.map_append, List.zipWith_append (by simp; scalar_tac), zip_zeros _ _ (by simp; omega), t6, t4]
      simp [List.slice]
  · simp only [zeroize.Zeroizing.new, bind_tc_ok, spec_ok]
    exact ⟨by simp, by rw [if_neg (mt same.2 ‹_›)]; rfl⟩

theorem slice_val (l : List U16) (a b : ℕ) : fvs (List.slice a b l) = ((fvs l).drop a).take (b - a) := by
  rw [List.slice, fvs_take, fvs_drop]
theorem Reduced.slice {l : List U16} (h : Reduced l) (a b : ℕ) : Reduced (List.slice a b l) := Reduced.take (Reduced.drop h _) _

/-- What the proofs below take from the premises on setup, head and row. -/
structure Fine [varve.Ext] (st : setup.Setup) (hd : table.Head) (rw : table.Row) (pd : ℕ → ℕ → ℕ → Key → List F) : Prop where
  plan : PlanOk st.plan
  pad : PadIs st.plan hd.run pd
  coin : hd.coin.length = 246
  coinRed : Reduced hd.coin.val
  row : rw.u.val < 2 ^ 32
  red : Reduced rw.values.val
  base : st.t.val ≤ hd.dealers.length
  len : rw.values.length = 21 * hd.dealers.length + padLen st.plan rw.u.val * (hd.dealers.length - st.t.val) +
    (padLen st.plan rw.u.val + 21) * hd.missing.length * hd.helpers.length
  dealers : ∀ j ∈ hd.dealers.val, j.val < 256
  missing : ∀ j ∈ hd.missing.val, j.val < 256
  helpers : ∀ j ∈ hd.helpers.val, j.val < 256

variable [varve.Ext] {st : setup.Setup} {hd : table.Head} {rw : table.Row} {pd : ℕ → ℕ → ℕ → Key → List F}

theorem own_spec (H : Fine st hd rw pd) (k : Usize) (κ : Std.Array U8 32#usize) (hk : k.val < hd.dealers.val.length) :
    table.Row.own rw st hd k κ ⦃ r => (∀ y ∈ r, Reduced y.val ∧ y.length = padLen st.plan rw.u.val) ∧
      r.map (fun y => fvs y.val) = givesAny pd (fvs hd.coin.val) (padLen st.plan rw.u.val) rw.u.val hd.dealers.val[k.val].val 0 (key κ)
        (if k.val < st.t.val then [] else ((fvs rw.values.val).drop (21 * hd.dealers.length +
          padLen st.plan rw.u.val * (k.val - st.t.val))).take (padLen st.plan rw.u.val))
        (((fvs rw.values.val).drop (21 * k.val)).take 21) ⦄ := by
  have hW : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
  have hp := H.plan
  have hl := H.len
  have hmax : rw.values.length ≤ Usize.max := by scalar_tac
  unfold table.Row.own
  step as ⟨m, hm⟩
  rw [← hm] at hl ⊢
  have range : (if k >= st.t then (do
      let i1 ← setup.WIDTH * alloc.vec.Vec.len hd.dealers
      let i2 ← k - st.t
      let i3 ← m * i2
      let from1 ← i1 + i3
      let to1 ← from1 + m
      ok (hd, from1, to1)) else ok (hd, 0#usize, 0#usize) : Result (table.Head × Usize × Usize)) ⦃ r => r.1 = hd ∧
      r.2.1.val ≤ r.2.2.val ∧ r.2.2.val ≤ rw.values.length ∧ r.2.2.val - r.2.1.val ≤ m.val ∧
      ((fvs rw.values.val).drop r.2.1.val).take (r.2.2.val - r.2.1.val) = if k.val < st.t.val then [] else
        ((fvs rw.values.val).drop (21 * hd.dealers.length + m.val * (k.val - st.t.val))).take m.val ⦄ := by
    split
    · have h1 : m.val * (k.val - st.t.val) + m.val ≤ m.val * (hd.dealers.length - st.t.val) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by scalar_tac)
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      have ea' : a.val = 21 * hd.dealers.length + m.val * (k.val - st.t.val) := by rw [ea, e1, e3, e2, hW]; simp
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [if_neg (by scalar_tac), ea', show b.val - _ = m.val by omega]
    · simp only [spec_ok]
      refine ⟨trivial, by simp, by simp, by simp, ?_⟩
      rw [if_pos (by scalar_tac)]; simp
  apply spec_bind range
  rintro ⟨hd', a, b⟩ ⟨r0, r1, r2, r3, r4⟩
  dsimp only at r0 r1 r2 r3 r4 ⊢
  subst hd'
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  step as ⟨en, e1, e2⟩
  step as ⟨j, ej⟩
  step as ⟨off, o1, o2⟩
  have hj : j = hd.dealers.val[k.val] := ej
  refine spec_mono (gives_spec H.pad H.coin H.coinRed rw.u j 0#u16 m κ off en H.row
    (H.dealers _ (hj ▸ List.getElem_mem hk)) (by simp) hm (by omega) (by scalar_tac) (e1 ▸ Reduced.slice H.red _ _)) ?_
  rintro r ⟨p1, p2⟩
  refine ⟨p1, ?_⟩
  rw [p2, o1, e1, slice_val, slice_val, r4, hj, ei, ei2, ei1, hW, show 21 * (k.val + 1) - 21 * k.val = 21 by omega]
  rfl

theorem helped_spec (H : Fine st hd rw pd) (k i : Usize) (κ : Std.Array U8 32#usize) (hk : k.val < hd.missing.val.length)
    (hi : i.val < hd.helpers.val.length) :
    table.Row.helped rw st hd k i κ ⦃ r => (∀ y ∈ r, Reduced y.val ∧ y.length = padLen st.plan rw.u.val) ∧
      r.map (fun y => fvs y.val) =
        let m := padLen st.plan rw.u.val
        let a := 21 * hd.dealers.length + m * (hd.dealers.length - st.t.val) + (m + 21) * (k.val * hd.helpers.length + i.val)
        givesAny pd (fvs hd.coin.val) m rw.u.val hd.missing.val[k.val].val hd.helpers.val[i.val].val (key κ)
          (((fvs rw.values.val).drop a).take m) (((fvs rw.values.val).drop (a + m)).take 21) ⦄ := by
  have hW : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
  have hp := H.plan
  have hl := H.len
  have hb := H.base
  have hmax : rw.values.length ≤ Usize.max := by scalar_tac
  have h1 : k.val * hd.helpers.length + i.val + 1 ≤ hd.missing.length * hd.helpers.length :=
    calc _ ≤ (k.val + 1) * hd.helpers.length := by rw [Nat.succ_mul]; scalar_tac
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have h2 := Nat.mul_le_mul_left (padLen st.plan rw.u.val + 21) h1
  rw [← Nat.mul_assoc, Nat.mul_succ] at h2
  have h3 : k.val * hd.helpers.length + i.val ≤ (padLen st.plan rw.u.val + 21) * (k.val * hd.helpers.length + i.val) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold table.Row.helped
  step as ⟨m, hm⟩
  step as ⟨o, ho⟩
  rw [← ho] at hl ⊢
  rw [← hm] at hl h2 h3 ⊢
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  have e3' : i3.val = k.val * hd.helpers.length := by rw [e3]; simp
  step as ⟨i4, e4⟩
  have e5' : i1.val * i4.val = (m.val + 21) * (k.val * hd.helpers.length + i.val) := by rw [e1, e4, e3', hW]
  step as ⟨i5, e5⟩
  rw [e5'] at e5
  rw [← e5] at h2 ⊢
  step as ⟨a, ea⟩
  step as ⟨i6, e6⟩
  step as ⟨off, o1, o2⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨en, n1, n2⟩
  step as ⟨j, ej⟩
  step as ⟨h, eh⟩
  have hj : j = hd.missing.val[k.val] := ej
  have hh : h = hd.helpers.val[i.val] := eh
  refine spec_mono (gives_spec H.pad H.coin H.coinRed rw.u j h m κ off en H.row
    (H.missing _ (hj ▸ List.getElem_mem hk)) (H.helpers _ (hh ▸ List.getElem_mem hi)) hm (by omega) (by omega)
    (n1 ▸ Reduced.slice H.red _ _)) ?_
  rintro r ⟨p1, p2⟩
  refine ⟨p1, ?_⟩
  rw [p2, o1, n1, slice_val, slice_val, hj, hh, show i6.val - a.val = m.val by omega, show i9.val - i7.val = 21 by omega,
    e7, ea]

/-- The sum of rows under weights, on n places. -/
def mix (w : List F) (ys : List (List F)) (n : ℕ) : List F :=
  List.ofFn fun i : Fin n => ∑ c : Fin ys.length, w.getD c.val 0 * ys[c].getD i.val 0

omit [varve.Ext] in
theorem through_spec (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (n : Usize) (x : U16) (hx : Reduced xs.val)
    (hk : xs.length ≤ 387) (hr : rows.length = xs.length) (hrow : ∀ y ∈ rows.val, Reduced y.val ∧ y.length = n.val) :
    field.through xs rows n x ⦃ r => Reduced r.val ∧ fvs r.val =
      mix (lagrange (fvs xs.val) (fv x)) (rows.val.map fun y => fvs y.val) n.val ⦄ := by
  unfold field.through mix
  step as ⟨w, w1, w2⟩
  have lw : w.val.length = xs.length := by
    have := congrArg List.length w2
    simpa [fvs, lagrange] using this
  step as ⟨v, hv⟩
  have lv : v.val.length = xs.length := by simpa using congrArg List.length hv
  have at' : ∀ k (h : k < v.val.length), v.val[k].val = k := fun k h => by
    have := List.getElem_of_eq hv (i := k) (by simpa using h)
    simpa using this
  have at2 : ∀ k < xs.length, (alloc.vec.Vec.deref v).val[k]!.val = k := fun k h => by
    rw [deref_val, getElem!_pos v.val k (by omega), at']
  refine spec_mono (combine_at _ rows _ 0#usize n (by simp only [Slice.length, deref_val]; omega)
    (by simp only [Slice.length, deref_val]; omega) (by rwa [deref_val]) (by scalar_tac) fun k hk' => ?_) ?_
  · have hk2 : k < xs.length := by simp only [Slice.length, deref_val] at hk'; omega
    have hk3 : k < rows.val.length := by scalar_tac
    rw [at2 k hk2, getElem!_pos rows.val k hk3]
    obtain ⟨a, b⟩ := hrow _ (List.getElem_mem hk3)
    exact ⟨hk3, by simpa using b.ge, fun i _ => Reduced.at a _⟩
  · rintro r ⟨r1, r2⟩
    refine ⟨reduced_of _ fun j hj => by rw [r2 j (by scalar_tac)]; exact Nat.mod_lt _ (by norm_num), ?_⟩
    apply List.ext_getElem (by rw [fvs_length, List.length_ofFn]; exact r1)
    intro i h1 h2
    have hi : i < n.val := by simpa using h2
    have := r2 i hi
    rw [getElem!_pos r.val i (by simpa [fvs] using h1)] at this
    simp only [fvs, List.getElem_map, List.getElem_ofFn] at h1 ⊢
    rw [fv, this, ZMod.natCast_mod, Nat.cast_sum, Finset.sum_range]
    refine Fintype.sum_equiv (finCongr (by simp only [Slice.length, deref_val, List.length_map]; exact lv.trans hr.symm)) _ _ fun k => ?_
    have hk2 : k.val < xs.length := by have := k.isLt; simp only [Slice.length, deref_val] at this; omega
    have hk3 : k.val < rows.val.length := by scalar_tac
    have hi' : i < rows.val[k.val].val.length := by have := (hrow _ (List.getElem_mem hk3)).2; scalar_tac
    unfold term
    rw [at2 _ hk2, deref_val, getElem!_pos rows.val _ hk3, getElem!_pos w.val _ (by omega)]
    unfold fvs at w2
    rw [← w2]
    simp [fv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (show k.val < w.val.length by omega)]

omit [varve.Ext] in
theorem allSome_map {α : Type} : ∀ l : List α, (l.map some).allSome = some l
  | [] => rfl
  | a :: l => by
    have := allSome_map l
    simp only [List.allSome] at this ⊢
    simp [List.mapM_cons, this]

omit [varve.Ext] in
theorem allSome_none {α : Type} : ∀ l : List (Option α), none ∈ l → l.allSome = none
  | none :: l, _ => by simp [List.allSome, List.mapM_cons]
  | some a :: l, h => by
    have := allSome_none l (by simpa using h)
    simp only [List.allSome] at this ⊢
    simp [List.mapM_cons, this]

omit [varve.Ext] in
theorem nats_idx (l : List U16) (x : U16) : (nats l).idxOf? x.val = l.idxOf? x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [nats, List.map_cons, List.idxOf?_cons] at ih ⊢
    rw [ih]
    by_cases c : a = x
    · simp [c]
    · have : a.val ≠ x.val := fun e => c (UScalar.eq_of_val_eq e)
      simp [c, this]

/-- The points that the named helpers' keys give, one for each. -/
def helpedAll (st : setup.Setup) (hd : table.Head) (pd : ℕ → ℕ → ℕ → Key → List F) (u : ℕ) (values : List F) (j k : ℕ)
    (named : List ℕ) (b : List U8) : List (Option (List F)) :=
  let m := padLen st.plan u
  named.mapIdx fun c x => (nats hd.helpers.val).idxOf? x |>.bind fun i =>
    let a := 21 * hd.dealers.length + m * (hd.dealers.length - st.t.val) + (m + 21) * (k * hd.helpers.length + i)
    givesAny pd (fvs hd.coin.val) m u j x (keyAt b (16 + 32 * c)) ((values.drop a).take m) ((values.drop (a + m)).take 21)

theorem all_helped_spec (H : Fine st hd rw pd) (k : Usize) (nm : Slice U16) (b : Slice U8)
    (hk : k.val < hd.missing.val.length) (hb : 16 + 32 * nm.length ≤ b.length) :
    table.Row.all_helped rw st hd k nm b ⦃ r =>
      (∀ v ∈ r, v.val.length = nm.length ∧ ∀ y ∈ v.val.val, Reduced y.val ∧ y.length = padLen st.plan rw.u.val) ∧
      r.map (fun v => v.val.val.map fun y => fvs y.val) = (helpedAll st hd pd rw.u.val (fvs rw.values.val)
        hd.missing.val[k.val].val k.val (nats nm.val) b.val).allSome ⦄ := by
  have hK : wire.KEY.val = 32 := by unfold wire.KEY; rfl
  have hmax : b.length ≤ Usize.max := by scalar_tac
  generalize hL : helpedAll st hd pd rw.u.val (fvs rw.values.val) hd.missing.val[k.val].val k.val (nats nm.val) b.val = L
  have lL : L.length = nm.val.length := by rw [← hL]; simp [helpedAll, nats]
  unfold table.Row.all_helped table.Row.all_helped_loop
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine span_loop stepsSize _ (fun c (v : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U16))) => v.val.length = c ∧
    (∀ y ∈ v.val.val, Reduced y.val ∧ y.length = padLen st.plan rw.u.val) ∧
    (v.val.val.map fun y => fvs y.val).map some = L.take c) _ _ _ _ (by simp) ?_ ?_
  · rintro c it it' v - hc e ⟨h1, h2, h3⟩
    have hc' : c.val < nm.val.length := by scalar_tac
    unfold table.Row.all_helped_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨o, ho⟩
    rw [deref_val, ← nats_idx] at ho
    have hLc : L[c.val] = (o.map (·.val)).bind fun i =>
        let m := padLen st.plan rw.u.val
        let a := 21 * hd.dealers.length + m * (hd.dealers.length - st.t.val) + (m + 21) * (k.val * hd.helpers.length + i)
        givesAny pd (fvs hd.coin.val) m rw.u.val hd.missing.val[k.val].val x.val (keyAt b.val (16 + 32 * c.val))
          (((fvs rw.values.val).drop a).take m) (((fvs rw.values.val).drop (a + m)).take 21) := by
      subst hL
      simp only [helpedAll, List.getElem_mapIdx, ho, hx, nats, List.getElem_map]
    have stop : L[c.val] = none → L.allSome = none := fun z => allSome_none L (z ▸ List.getElem_mem _)
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
      exact .inr ⟨_, rfl, by simp, (stop hLc).symm⟩
    | some i =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      rw [nats_idx, Option.map_some, eq_comm, List.idxOf?_eq_some_iff] at ho
      obtain ⟨hi, hxi, -⟩ := ho
      have : 32 * (c.val + 1) ≤ 32 * nm.length := Nat.mul_le_mul_left _ hc'
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨κ, hκ⟩
      apply spec_bind (helped_spec H k i κ hk hi)
      rintro o2 ⟨p1, p2⟩
      rw [hκ, hxi, e2, e1, hK] at p2
      replace hLc : L[c.val] = o2.map fun y => fvs y.val := hLc.trans p2.symm
      cases o2 with
      | none =>
        simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
        exact .inr ⟨_, rfl, by simp, (stop hLc).symm⟩
      | some y =>
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
        step as ⟨v1, hv1⟩
        refine .inl ⟨_, rfl, by simp only [alloc.vec.Vec.length, hv1, List.length_append]; scalar_tac, ?_, ?_⟩
        · rw [hv1, List.forall_mem_append, List.forall_mem_singleton]
          exact ⟨h2, p1 y rfl⟩
        · rw [hv1, List.take_succ_eq_append_getElem (by omega), hLc, ← h3]; simp
  · rintro it it' v e ⟨h1, h2, h3⟩
    unfold table.Row.all_helped_loop.body
    simp only [e, bind_tc_ok]
    have hm : max (0#usize : Usize).val (Slice.len nm).val = nm.val.length := by simp
    rw [hm] at h1 h3
    refine ⟨_, rfl, fun w hw => ?_, ?_⟩
    · obtain rfl : v = w := by simpa using hw
      exact ⟨h1, h2⟩
    · rw [← lL, List.take_length] at h3
      rw [← h3, allSome_map]; rfl

omit [varve.Ext] in
theorem setOf_le (b : List U8) (a : ℕ) : (setOf b a).length ≤ 128 := by
  simpa [setOf] using List.length_filterMap_le
    (fun i => if (b.getD (a + i / 8) 0#u8).val.testBit (i % 8) then some (i + 1) else none) (List.range 128)

theorem point_spec (H : Fine st hd rw pd) (hn : st.n.val ≤ 128) (hf : st.f.val ≤ 128) (j : U16) (b : Slice U8) :
    table.Row.point rw st hd j b ⦃ r => (∀ y ∈ r, Reduced y.val ∧ y.length = padLen st.plan rw.u.val) ∧
      r.map (fun y => fvs y.val) = readAny st hd pd rw.u.val (fvs rw.values.val) j b.val ⦄ := by
  have hK : wire.KEY.val = 32 := by unfold wire.KEY; rfl
  have hp := H.plan
  have := usize_big
  unfold table.Row.point readAny
  step as ⟨o, ho⟩
  rw [deref_val] at ho
  rw [← ho]
  cases o with
  | some k =>
    rw [Option.map_some, eq_comm, List.idxOf?_eq_some_iff] at ho
    obtain ⟨hk, hj, -⟩ := ho
    dsimp only [Option.map_some]
    split
    · simp only [spec_ok]
      exact ⟨by simp, (if_neg (by scalar_tac)).symm⟩
    · have hb : b.val.length = 32 := by scalar_tac
      step as ⟨κ, hκ⟩
      refine spec_mono (own_spec H k κ hk) fun r ⟨p1, p2⟩ => ⟨p1, ?_⟩
      rw [p2, if_pos hb, hκ, hj]
  | none =>
    dsimp only [Option.map_none]
    step as ⟨o1, ho1⟩
    rw [deref_val] at ho1
    rw [← ho1]
    cases o1 with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
      exact ⟨by simp, rfl⟩
    | some k =>
      rw [Option.map_some, eq_comm, List.idxOf?_eq_some_iff] at ho1
      obtain ⟨hk, hj, -⟩ := ho1
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, Option.map_some]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      split
      · simp only [spec_ok]
        exact ⟨by simp, (if_neg fun c => by have := c.1; scalar_tac).symm⟩
      have hb : b.val.length = 16 + 32 * (st.f.val + 1) := by scalar_tac
      step as ⟨o2, ho2⟩
      cases o2 with
      | none =>
        simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
        refine ⟨by simp, (if_neg fun c => ?_).symm⟩
        rw [if_pos c.2.1] at ho2; cases ho2
      | some nm =>
        split at ho2
        swap
        · cases ho2
        rename_i small
        have hnm : nats nm.val = setOf b.val 0 := by simpa using ho2
        have lnm : nm.val.length = (setOf b.val 0).length := by rw [← hnm]; simp [nats]
        simp only [bind_tc_ok]
        step as ⟨i5, e5⟩
        split
        · simp only [spec_ok]
          exact ⟨by simp, (if_neg fun c => by have := c.2.2; scalar_tac).symm⟩
        have l1 : nm.val.length = st.f.val + 1 := by scalar_tac
        rw [if_pos ⟨hb, small, lnm ▸ l1⟩]
        apply spec_bind (all_helped_spec H k _ b hk (by simp only [Slice.length, deref_val]; omega))
        rintro o3 ⟨p1, p2⟩
        rw [deref_val, hnm, hj] at p2
        unfold helpedAll at p2
        dsimp only at p2
        rw [← p2]
        cases o3 with
        | none =>
          simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
          exact ⟨by simp, rfl⟩
        | some rows =>
          obtain ⟨q1, q2⟩ := p1 rows rfl
          simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
          step as ⟨m, hm⟩
          have red : Reduced nm.val := fun x hx => by
            have := small x.val (hnm ▸ List.mem_map_of_mem hx); omega
          apply spec_bind (through_spec _ _ m 0#u16 (by rwa [deref_val]) (by simp only [Slice.length, deref_val]; omega)
            (by simpa [deref_val] using q1) (by rw [deref_val, hm]; exact q2))
          rintro y ⟨y1, y2⟩
          simp only [spec_ok]
          refine ⟨fun z hz => ?_, ?_⟩
          · obtain rfl : y = z := by simpa using hz
            refine ⟨y1, ?_⟩
            have := congrArg List.length y2
            rwa [fvs_length, mix, List.length_ofFn, hm] at this
          · have e0 : fvs nm.val = (setOf b.val 0).map fun x => (x : F) := by
              rw [← hnm]; simp [fvs, nats, fv, ← List.map_eq_flatMap]
            rw [deref_val nm, e0, deref_val rows.val, show fv 0#u16 = 0 by simp [fv]] at y2
            rw [Option.map_some, Option.map_some, y2, ← hm]
            rfl

omit [varve.Ext] in
theorem same_digest {n} (a b : Std.Array U8 n) : wire.same a.to_slice b.to_slice = ok (decide (a = b)) := by
  obtain ⟨y, e, h⟩ := spec_imp_exists (show wire.same a.to_slice b.to_slice ⦃ r => r = true ↔ a.val = b.val ⦄ by
    unfold wire.same; rw [slice_eq]; simp)
  rw [e]
  exact congrArg ok (Bool.eq_iff_iff.2 (by rw [h, decide_eq_true_iff]; exact ⟨Std.Array.ext _ _, fun e => e ▸ rfl⟩))
theorem serves_not {view} (h : hd.sid ≠ st.sid ∨ ∃ d, table.head_id hd = .ok d ∧ d ≠ rw.head) :
    table.Row.serves rw st hd view = ok false := by
  unfold table.Row.serves
  rcases h with h | ⟨d, e, h⟩
  · simp [lift, same_digest, h]
  · simp [lift, same_digest, e, h]
omit [varve.Ext] in
theorem ok_of_bind {α β : Type} {m : Result α} {k : α → Result β} {d} (h : (m >>= k) = .ok d) : ∃ a, m = .ok a ∧ k a = .ok d := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | _ => simp at h
/-- A row that serves is bound to the head. -/
theorem bound_of {view} {α : Type} {f : Bool → Result (Option α)} {y} (h0 : f false = ok none)
    (h : table.Row.serves rw st hd view >>= f = ok (some y)) : OfHead st hd rw := by
  have no : table.Row.serves rw st hd view ≠ ok false := fun e => by rw [e, bind_tc_ok, h0] at h; simp at h
  have s : hd.sid = st.sid := by_contra fun c => no (serves_not (.inl c))
  obtain ⟨z, e, -⟩ := ok_of_bind h
  simp only [table.Row.serves, lift, bind_tc_ok, same_digest, s, decide_true, if_true] at e
  obtain ⟨d, ed, -⟩ := ok_of_bind e
  exact ⟨s, ed.trans (congrArg ok (by_contra fun c => no (serves_not (.inr ⟨d, ed, c⟩))))⟩
theorem serves_spec (rw : table.Row) (st : setup.Setup) (view : U64) (hp : PlanOk st.plan) (hb : OfHead st hd rw) :
    table.Row.serves rw st hd view ⦃ b => (b = true ↔ rowOfView st.plan view.val = some rw.u.val) ⦄ := by
  unfold table.Row.serves
  simp only [lift, bind_tc_ok, same_digest, hb.1, hb.2, decide_true, if_true]
  apply spec_bind (Trees.row_spec st.plan view hp)
  rintro o ho
  cases o with
  | none => simp only [spec_ok]; simp only [Option.map_none] at ho; rw [← ho]; simp
  | some u =>
    simp only [spec_ok]
    simp only [Option.map_some] at ho
    rw [← ho]
    constructor
    · intro h; simp at h; rw [h]
    · intro h; simp only [Option.some.injEq] at h; simp [UScalar.eq_of_val_eq h]

theorem check_spec (H : Fine st hd rw pd) (hb : OfHead st hd rw) (hn : st.n.val ≤ 128) (hf : st.f.val ≤ 128) (view : U64) (j : U16)
    (b : Slice U8) :
    table.Row.check rw st hd view j b ⦃ r => (∀ y ∈ r, Reduced y.val ∧ y.length = padLen st.plan rw.u.val) ∧
      r.map (fun y => fvs y.val) = if rowOfView st.plan view.val = some rw.u.val then
        readAny st hd pd rw.u.val (fvs rw.values.val) j b.val else none ⦄ := by
  unfold table.Row.check
  apply spec_bind (serves_spec rw st view H.plan hb)
  rintro s hs
  split
  · rename_i hv
    rw [if_pos (hs.1 hv)]
    exact point_spec H hn hf j b
  · rename_i hv
    simp only [spec_ok]
    refine ⟨by simp, ?_⟩
    rw [if_neg (fun c => hv (hs.2 c))]; rfl

omit [varve.Ext] in
theorem small_of {n : ℕ} (hn : n ≤ 128) {l : List U16} (h : ∀ j ∈ l, 1 ≤ j.val ∧ j.val ≤ n) : ∀ j ∈ l, j.val < 256 :=
  fun j hj => by have := h j hj; omega

/-- The premises of the claims give what the proofs take. -/
theorem fine (hs : SetupOk st) (hh : HeadOk st hd) (hr : RowOk st hd rw) (hp : PadIs st.plan hd.run pd) : Fine st hd rw pd := by
  obtain ⟨-, hn, -, -, hpl⟩ := hs
  obtain ⟨-, d, m, -, h, t, -, c, cr⟩ := hh
  obtain ⟨-, u, red, len⟩ := hr
  refine ⟨hpl, hp, c, cr, ?_, red, t, len, small_of hn d, fun j hj => ?_, small_of hn h⟩
  · obtain ⟨-, a, b, -⟩ := hpl
    unfold rowsOf at u; omega
  · have : j.val ∈ nats hd.missing.val := List.mem_map_of_mem hj
    rw [m, List.mem_filter, List.mem_range'_1] at this
    omega

theorem checks_any : ChecksAny := fun _ _ _ view j b _ hs hh hr hb hp =>
  spec_mono (check_spec (fine hs hh hr hp) hb hs.2.1 (by have := hs.2.1; have := hs.2.2.1; omega) view j b)
    fun _ h => ⟨fun y hy => (h.1 y hy).1, h.2⟩

theorem hashed : Hashed := by
  refine ⟨fun hd d e => by simp [table.HashedHead.new, e], fun st h rw view j b => ⟨fun e => ?_, fun e => ?_⟩⟩
  · unfold table.Row.check_hashed table.Row.check table.Row.serves
    simp only [lift, bind_tc_ok, same_digest, e]
    by_cases a : h.head.sid = st.sid <;> by_cases c : h.id = rw.head <;> simp only [a, c, decide_true, decide_false, if_true,
      Bool.false_eq_true, if_false, bind_tc_ok, bind_assoc]
    congr 1
    funext o
    rcases o with _ | u <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqUsize,
      core.cmp.impls.PartialEqUsize.eq]
  · unfold table.Row.check_hashed
    rcases e with e | e <;> simp [lift, same_digest, e]

theorem unbound : Unbound := fun st hd rw view h => by
  have e := serves_not (view := view) h
  have o (vs fs) : table.Row.open rw st hd view vs fs = ok none := by simp [table.Row.open, e]
  refine ⟨fun j b => by simp [table.Row.check, e], fun vt => ?_, fun vs fs => ⟨o vs fs, by simp [table.Row.open_seed, o]⟩⟩
  unfold table.Voter.field
  simp only [lift, bind_tc_ok, same_digest]
  by_cases a : st.sid = vt.sid <;> by_cases b : hd.sid = vt.sid <;> by_cases c : hd.run = vt.run <;> simp [a, b, c, e]

omit [varve.Ext] in
@[step] theorem packed_spec (v : Slice U16) (hv : ∀ x ∈ v.val, x.val < 4096) (hl : packedLen v.length ≤ Usize.max) :
    open.packed v ⦃ r => nats r.val = pack12 (nats v.val) ⦄ := by
  unfold open.packed
  step as ⟨n, hn⟩
  refine spec_mono (pack_spec v _ hv (by simpa [alloc.vec.Vec.with_capacity] using hl)) fun r h => ?_
  simpa [alloc.vec.Vec.with_capacity, nats] using h

theorem seeds : Seeds := by
  rintro st r view value S run ω s ⟨-, -, -, hs⟩ hl hr
  have hW : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
  have := usize_big
  unfold table.seed
  step as ⟨v, hv, lv⟩
  have rv : Reduced v.val := hv ▸ Reduced.slice hr _ _
  apply spec_bind (packed_spec v (fun x hx => by have := rv x hx; omega) (by rw [lv, hW]; unfold packedLen; omega))
  intro p hp
  refine hs view _ _ ?_
  rw [deref_val, hp]
  congr 1
  apply List.ext_getElem (by simp only [nats, List.length_map, List.length_ofFn]; scalar_tac)
  intro i h1 h2
  have hi : i < 21 := by simpa using h2
  have hi' : i < value.val.length := by scalar_tac
  have := hr _ (List.getElem_mem hi')
  simp only [nats, List.getElem_map, List.getElem_ofFn, fv, ZMod.val_natCast, getElem!_pos value.val i hi',
    Nat.mod_eq_of_lt this]
  simp [hv, List.slice]

end Refine.Seed.Proof
