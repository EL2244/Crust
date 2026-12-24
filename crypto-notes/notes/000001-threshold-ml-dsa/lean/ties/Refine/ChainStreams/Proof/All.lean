import Refine.ChainStreams.Proof.Each
/-! # The calls of Streams -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

variable {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P}
set_option linter.unusedSectionVars false

/-! ## Kinds -/
theorem bits : ∀ x : BitVec 8, (x &&& ~~~8#8).toNat = x.toNat &&& 247 ∧ (x &&& ~~~128#8).toNat = x.toNat % 128 ∧
    ((x &&& 128#8) ≠ 0#8 ↔ 128 ≤ x.toNat) ∧ (x ||| 128#8).toNat = x.toNat ||| 128 := by decide
theorem unshard (k : U8) : (k &&& ~~~streams.SHARD).val = k.val &&& 247 := by unfold streams.SHARD; exact (bits k.bv).1
theorem unmark (k : U8) : (k &&& ~~~streams.AGAIN).val = k.val % 128 := by unfold streams.AGAIN; exact (bits k.bv).2.1
theorem has_mark (k : U8) : ((k &&& streams.AGAIN) != 0#u8) = decide (128 ≤ k.val) := by
  have := (bits k.bv).2.2.1
  unfold streams.AGAIN
  by_cases h : 128 ≤ k.val
  · simp only [h, decide_true, bne_iff_ne]; exact fun e => this.2 h (congrArg UScalar.bv e)
  · simp only [h, decide_false, bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (not_not.1 fun e => h (this.1 e)))
theorem remark (k : U8) : (k ||| streams.AGAIN).val = k.val ||| 128 := by unfold streams.AGAIN; exact (bits k.bv).2.2.2

theorem lane_spec (n : RName) : streams.lane n ⦃ k => k.val = (toName n).lane ⦄ := by
  obtain ⟨kind, d⟩ := n
  unfold streams.lane
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_mono (core.cmp.Ord.max.trait_default_U8.spec _ _) ?_
  rintro _ rfl
  rw [core.cmp.impls.OrdU8.max_val, unshard]
  simp [streams.BUNDLE, Name.lane, Name.piece, Name.kind, Name.as, toName]

/-! ## Waiting requests -/
theorem toAsked_inj {a b : RAsked} (h : toAsked a = toAsked b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [toAsked, Asked.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2]

theorem join_spec (w : Words64) (waiting : Option RAsked) (new : RAsked) :
    streams.join waiting new ⦃ r => toAsked r = join (waiting.map toAsked) (toAsked new) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have c64 : chunk = 65536 := rfl
  unfold streams.join
  rcases waiting with _ | ⟨a, n, g⟩
  · simp [join]
  obtain ⟨a', n', g'⟩ := new
  simp only [uncurry_apply_pair, lift, bind_tc_ok, Option.map_some, join, toAsked]
  split
  · rename_i h
    have h : 0 < n'.val := h
    step as ⟨i, hi⟩
    have e1 : (core.convert.num.FromUsizeU8.from n).val = n.val := by simp
    have e2 : (UScalar.cast .Usize a).val = a.val := by scalar_tac
    have e3 : (UScalar.cast .Usize a').val = a'.val := by scalar_tac
    have : n.val * i.val ≤ 255 * 65536 := Nat.mul_le_mul (by scalar_tac) (by omega)
    have : a.val < 2 ^ 32 := a.hBounds
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    rw [e2, hj, e1, hi] at hk
    split
    · rename_i e
      have e : a.val + n.val * chunk = a'.val := by rw [← hk, e, e3]
      simp [h, e, u8_sat_add]
    · rename_i e
      have e : ¬ a.val + n.val * chunk = a'.val := fun z => e (UScalar.eq_of_val_eq (by rw [hk, z, e3]))
      simp [e]
  · rename_i h
    have h : ¬ 0 < n'.val := h
    simp [h]

theorem waits_spec (w : Words64) (waiting : Option RAsked) (new : RAsked) (drew : Bool) :
    streams.waits waiting new drew ⦃ r => r.map toAsked = waits (waiting.map toAsked) (toAsked new) drew ⦄ := by
  unfold streams.waits waits
  refine spec_bind (join_spec w waiting new) fun j hj => ?_
  rw [← hj]
  cases drew with
  | false => exact (spec_ok _).2 rfl
  | true =>
    rcases waiting with _ | ⟨a, n, g⟩
    · simp
    have ne : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU32 core.cmp.PartialEqU8 core.cmp.PartialEqU8 j new =
        ok (decide (toAsked j ≠ toAsked new)) := by
      obtain ⟨j1, j2, j3⟩ := j
      obtain ⟨n1, n2, n3⟩ := new
      have v : ∀ {ty} (x y : UScalar ty), x.val = y.val ↔ x = y := fun x y => ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩
      by_cases a : j1 = n1 <;> by_cases b : j2 = n2 <;> by_cases d : j3 = n3 <;>
        simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne, toAsked, v, a, b, d]
    simp only [if_true, ne, bind_tc_ok]
    by_cases e : toAsked j = toAsked new
    · simp [e]
    · by_cases z : g > 0#u8
      · have z' : 0 < (toAsked (a, n, g)).again := z
        have z'' : 0 < g.val := z
        simp [e, Option.filter, z', z'']
      · have z' : ¬ 0 < (toAsked (a, n, g)).again := z
        have z'' : ¬ 0 < g.val := z
        simp [e, Option.filter, z', z'']

/-! ## The holder -/
theorem mark_spec (hP : Lawful c o) (s : streams.Streams P) (h : Rises (toStreams s).served) (p : P) (n : RName) :
    streams.Streams.mark c o s p n ⦃ r => r.val = (toStreams s).mark p (toName n) ⦄ := by
  unfold streams.Streams.mark
  obtain ⟨v, e, hv⟩ := get_or_eq (g := fun x : Usize => x.val) hP.byName h core.marker.CopyUsize (p, n) 0#usize
  simp only [hP.clone, bind_tc_ok]
  erw [e]
  exact (spec_ok _).2 hv

theorem due_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : Rises (toStreams s).served) (p : P) (n : RName)
    (waiting : Option RAsked) (new : RAsked) : streams.Streams.due c o s p n waiting new ⦃ r =>
      toAsked r = (toStreams s).due p (toName n) (waiting.map toAsked) (toAsked new) ⦄ := by
  unfold streams.Streams.due Streams.due
  rcases waiting with _ | ⟨a, k, g⟩
  · simp [join]
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (mark_spec hP s h p n) fun m hm => ?_
  have e : (UScalar.cast .Usize a).val = a.val := by scalar_tac
  split
  · rename_i z
    have z : (toStreams s).mark p (toName n) ≤ a.val := by rw [← hm, ← e]; exact z
    refine spec_mono (join_spec w _ _) fun r hr => ?_
    simpa [Option.filter, toAsked, z] using hr
  · rename_i z
    have z : ¬ (toStreams s).mark p (toName n) ≤ a.val := by rw [← hm, ← e]; exact z
    simp [Option.filter, toAsked, z, join]

theorem earned_spec (w : Words64) (s : streams.Streams P) (h : s.ticks.val < 2 ^ 40) :
    streams.Streams.earned c o s ⦃ r => r.val = (toStreams s).earned ∧ r.val < 2 ^ 56 ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have c64 : chunk = 65536 := rfl
  unfold streams.Streams.earned streams.WINDOW streams.REFILL
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok]
  have e : (UScalar.cast .U64 j).val = 16 * 65536 := by rw [Rust.usize_cast_u64, hj, hi]; rfl
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  rw [hm, hk, e]
  exact ⟨rfl, by omega⟩

theorem slice_spec (d : Slice U8) (a b : Usize) (h : a.val ≤ b.val) (h' : b.val ≤ d.val.length) :
    bytes.bytes.Bytes.slice (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Usize) d ⟨a, b⟩ ⦃ r =>
      r.val = (d.val.drop a.val).take (b.val - a.val) ⦄ := by
  simp [bytes.bytes.Bytes.slice, core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, bytes.bytes.Bytes.first, bytes.bytes.Bytes.past, h, h']

theorem saved_spec : streams.SAVED ⦃ r => r.val = saved ⦄ := by
  have c64 : chunk = 65536 := rfl
  unfold streams.SAVED
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have e : (UScalar.cast .U64 i).val = 65536 := by rw [Rust.usize_cast_u64, hi]; rfl
  step as ⟨k, hk⟩
  rw [hk, e]; rfl

theorem draw_spec (w : Words64) (n : RName) (d : Slice U8) (hd : d.val.length < 2 ^ 32) (earned : U64) (he : earned.val < 2 ^ 56)
    (again : U8) (mark : Usize) (spent : U64) (place left : Usize) (hs : spent.val ≤ earned.val + saved) (hl : left.val ≤ 16) :
    streams.Streams.serve_loop n d again earned mark spent (alloc.vec.Vec.new _) place left ⦃ r =>
      let x := Streams.draw (toName n) (Rust.bytes d.val) (earned.val + saved) left.val place.val again.val mark.val spent.val
      r.1 = n ∧ r.2.1.val = x.2.1 ∧ r.2.2.1.val = x.2.2 ∧ Says r.2.2.2 x.1 ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have c64 : chunk = 65536 := rfl
  have sv : saved = 4194304 := rfl
  unfold streams.Streams.serve_loop
  generalize hx : Streams.draw (toName n) (Rust.bytes d.val) (earned.val + saved) left.val place.val again.val mark.val spent.val = x
  refine loop.spec_decr_nat (fun (_, _, _, _, _, _, left) => left.val)
    (fun (n', again, mark, spent, out, place, left) => n' = n ∧ spent.val ≤ earned.val + saved ∧ out.val.length + left.val ≤ 16 ∧
      ∃ l, Says out l ∧
        let y := Streams.draw (toName n) (Rust.bytes d.val) (earned.val + saved) left.val place.val again.val mark.val spent.val
        x = (l ++ y.1, y.2)) _ _ _ ?_ ⟨rfl, hs, by simpa using hl, [], Says.nil, by simp [hx]⟩
  rintro ⟨n', again, mark, spent, out, place, left⟩ ⟨hn, hs, hl, l, hsays, hy⟩
  obtain rfl : n = n' := hn.symm
  dsimp only at hs hl hy ⊢
  unfold streams.Streams.serve_loop.body
  simp only [bytes.bytes.Bytes.len, bind_tc_ok, lift]
  split
  swap
  · rename_i z
    have z : left.val = 0 := by have : ¬ 0 < left.val := z; omega
    simp [hy, z, Streams.draw, hsays]
  rename_i z
  obtain ⟨k, hk⟩ : ∃ k, left.val = k + 1 := ⟨left.val - 1, by have : 0 < left.val := z; omega⟩
  rw [hk, Streams.draw, Rust.bytes_length] at hy
  split
  swap
  · rename_i z
    have z : d.val.length ≤ place.val := by simpa using z
    simp [hy, z, hsays]
  rename_i z
  have z : place.val < d.val.length := by simpa using z
  rw [if_neg (by omega)] at hy
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨up, hto⟩
  have hto : up.val = min d.val.length (place.val + chunk) := by simpa [h3, h2] using hto
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  generalize hb : ((Rust.bytes d.val).drop place.val).take chunk = b at hy
  have bl : b.length = up.val - place.val := by rw [← hb]; simp; omega
  have cost : (UScalar.cast .U64 i5).val = Streams.cost b := by rw [Rust.usize_cast_u64, h5, h4, Streams.cost, bl]
  have cle : Streams.cost b ≤ 65536 := by unfold Streams.cost; omega
  have cut : ∀ r : Slice U8, r.val = (d.val.drop place.val).take (up.val - place.val) → Rust.bytes r.val = b := by
    intro r hr
    rw [hr, ← hb, Rust.bytes_take, Rust.bytes_drop, List.take_eq_take_iff]; simp; omega
  have e1 : (UScalar.cast .U32 (Slice.len d)).val = d.val.length := by scalar_tac
  have e2 : (UScalar.cast .U32 place).val = place.val := by scalar_tac
  refine spec_bind (Pₘ := fun (n', again, mark, spent, out') => n' = n ∧ spent.val ≤ earned.val + saved ∧
    out'.val.length ≤ out.val.length + 1 ∧ ∃ l, Says out' l ∧
      let y := Streams.draw (toName n) (Rust.bytes d.val) (earned.val + saved) k (place.val + chunk) again.val mark.val spent.val
      x = (l ++ y.1, y.2)) ?_ ?_
  · split
    · rename_i f
      have f : mark.val ≤ place.val := f
      rw [if_pos f] at hy
      step as ⟨m, hm⟩
      refine spec_bind (slice_spec d place up (by omega) (by omega)) fun r hr => ?_
      step as ⟨v, hv⟩
      refine ⟨hs, by simp [hv], l ++ [.chunk (toName n) d.val.length place.val b], ?_, ?_⟩
      · have := hsays; unfold Says at this ⊢; simp [hv, this, toMessage, e1, e2, cut r hr]
      · rw [hy, hm, bl, show place.val + (up.val - place.val) = up.val by omega]; simp
    rename_i f
    have f : ¬ mark.val ≤ place.val := f
    rw [if_neg f] at hy
    split
    swap
    · rename_i g
      have g : ¬ 0 < again.val := g
      rw [if_neg (fun z => g z.1)] at hy
      exact (spec_ok _).2 ⟨rfl, hs, by simp, l, hsays, hy⟩
    rename_i g
    have g : 0 < again.val := g
    step as ⟨i6, h6⟩
    refine spec_bind saved_spec fun i7 h7 => ?_
    step as ⟨i8, h8⟩
    split
    swap
    · rename_i q
      have q : ¬ spent.val + Streams.cost b ≤ earned.val + saved := by rw [← cost, ← h6, ← h7, ← h8]; exact q
      rw [if_neg (fun z => q z.2)] at hy
      exact (spec_ok _).2 ⟨rfl, hs, by simp, l, hsays, hy⟩
    rename_i q
    have q : spent.val + Streams.cost b ≤ earned.val + saved := by rw [← cost, ← h6, ← h7, ← h8]; exact q
    rw [if_pos ⟨g, q⟩] at hy
    obtain ⟨kind, dg⟩ := n
    simp only [uncurry_apply_pair]
    step as ⟨a2, ha⟩
    step as ⟨s2, hs2⟩
    step as ⟨m, hm⟩
    refine spec_bind (slice_spec d place up (by omega) (by omega)) fun r hr => ?_
    step as ⟨v, hv⟩
    refine ⟨by rw [hs2, cost]; exact q, by simp [hv],
      l ++ [.chunk ((toName (kind, dg)).as ((toName (kind, dg)).kind ||| 128)) d.val.length place.val b], ?_, ?_⟩
    · have := hsays; unfold Says at this ⊢
      simp [hv, this, toMessage, e1, e2, cut r hr, toName, Name.as, Name.kind, streams.AGAIN]
    · rw [hy, hm, bl, show place.val + (up.val - place.val) = up.val by omega, hs2, cost, ha]; simp
  rintro ⟨n', again, mark, spent, out'⟩ ⟨hn, hs, ho, l, hsays, hy⟩
  obtain rfl : n = n' := hn.symm
  simp only [uncurry_apply_pair]
  step as ⟨i6, h6⟩
  step as ⟨p1, hp1⟩
  step as ⟨l1, hl1⟩
  have : l1.val = k := by omega
  exact ⟨hs, by omega, ⟨l, hsays, by rw [this, hp1, h6]; exact hy⟩, by omega⟩

theorem serve_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B) (ht : s.ticks.val < 2 ^ 40)
    (p : P) (n : RName) (d : Slice U8) (hd : d.val.length < 2 ^ 32) (a : RAsked) :
    streams.Streams.serve c o s p n d a ⦃ r => toStreams r.2 = ((toStreams s).serve p (toName n) (Rust.bytes d.val) (toAsked a)).1 ∧
      Says r.1 ((toStreams s).serve p (toName n) (Rust.bytes d.val) (toAsked a)).2 ⦄ := by
  obtain ⟨place, count, again⟩ := a
  unfold streams.Streams.serve streams.WINDOW
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (earned_spec w s ht) fun earned ⟨he, he'⟩ => ?_
  refine spec_bind (mark_spec hP s h.maps.1 p n) fun mark hm => ?_
  obtain ⟨v, e, hv⟩ := get_or_eq (g := fun x : U64 => x.val) hP.peer h.maps.2.1 core.marker.CopyU64 p 0#u64
  rw [e, bind_tc_ok]
  step as ⟨spent, hs⟩
  have hs : spent.val = (toStreams s).debt p := by rw [hs, he, hv]; rfl
  step as ⟨left, hl⟩
  have hl : left.val = min 16 count.val := by simpa using hl
  have e2 : (UScalar.cast .Usize place).val = place.val := by scalar_tac
  refine spec_bind (draw_spec w n d hd earned he' again mark spent _ left (by rw [hs, he]; exact Streams.debt_le h p)
    (by omega)) ?_
  rintro ⟨n', mark', spent', out⟩ ⟨hn, h1, h2, h3⟩
  obtain rfl : n = n' := hn.symm
  rw [he, hl, e2, hm, hs] at h1 h2 h3
  obtain ⟨_, m1, e1, r1⟩ := insert_eq (g := fun x : Usize => x.val) core.core.clone.CloneGlobal hP.byName h.maps.1 (p, n) mark'
  obtain ⟨_, m2, e2, r2⟩ := insert_eq (g := fun x : U64 => x.val) core.core.clone.CloneGlobal hP.peer h.maps.2.1 p spent'
  simp only [uncurry_apply_pair, hP.clone, bind_tc_ok]
  erw [e1]
  simp only [uncurry_apply_pair, bind_tc_ok, e2, spec_ok]
  refine ⟨?_, h3⟩
  simp only [toStreams, r1, r2, Streams.serve]
  dsimp only at h1 h2
  rw [h1, h2]; rfl

/-- A loop that collects the keys of the entries that fail q. -/
theorem collect {K V : Type} (body : Iter K V × alloc.vec.Vec K → Result (ControlFlow (Iter K V × alloc.vec.Vec K) (alloc.vec.Vec K)))
    (q : K × V → Bool) (l : List (K × V)) (hl : l.length ≤ Usize.max)
    (hs : ∀ y l x, body (⟨y :: l⟩, x) = if q y then ok (ControlFlow.cont (Iter.mk l, x)) else do let x ← x.push y.1; ok (ControlFlow.cont (Iter.mk l, x)))
    (hd : ∀ x, body (⟨[]⟩, x) = ok (.done x)) :
    loop body (⟨l⟩, alloc.vec.Vec.new K) ⦃ v => v.val = (l.filter fun y => !q y).map (·.1) ⦄ := by
  refine iter_loop body (fun rest x => x.val.length + rest.length ≤ l.length ∧
    x.val ++ (rest.filter fun y => !q y).map (·.1) = (l.filter fun y => !q y).map (·.1)) _ _ _ (by simp) ?_ ?_
  · rintro y rest x ⟨h1, h2⟩
    rw [hs]
    simp only [List.length_cons] at h1
    split
    · rename_i z
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa [z] using h2⟩
    · rename_i z
      step as ⟨v, hv⟩
      exact ⟨_, rfl, by simp [hv]; omega, by simpa [z, hv] using h2⟩
  · rintro x ⟨-, h⟩
    rw [hd]; exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem remove_failing {K V K' V' : Type} [LinearOrder K'] {o : core.cmp.Ord K} {f : K → K'} {g : V → V'} (h : Reads o f)
    {m : BTreeMap K V Global} (hm : Rises (read f g m)) (q : K' × V' → Bool) (v : alloc.vec.Vec K)
    (hv : v.val = (m.items.filter fun y => !q (f y.1, g y.2)).map (·.1)) :
    streams.remove_all o m (alloc.vec.Vec.deref v) ⦃ m' => read f g m' = (read f g m).filter q ⦄ := by
  refine spec_mono (remove_all_spec h hm _) fun m' e => ?_
  rw [e, ← erase_failing hm q]
  simp [alloc.vec.Vec.deref, hv, read, List.filter_map, Function.comp_def]

theorem forget_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B)
    (hn : (toStreams s).entries < 2 ^ 60) (F : Type) (inst : core.ops.function.Fn F RName Bool) (f : F) (held : Name → Bool)
    (hf : ∀ n, inst.call f n = ok (held (toName n))) :
    streams.Streams.forget c o inst s f ⦃ r => toStreams r = (toStreams s).forget held ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have : s.served.items.length ≤ (toStreams s).entries := by simp [Streams.entries, toStreams]; omega
  unfold streams.Streams.forget streams.Streams.forget_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine spec_bind (collect _ (fun y => held (toName y.1.2).piece) _ (by omega) ?_ ?_) fun v hv => ?_
  · rintro ⟨⟨p, k, d⟩, m⟩ l x
    have : toName (k &&& ~~~streams.SHARD, d) = (toName (k, d)).piece := by
      simp only [toName, unshard]; rfl
    simp [streams.Streams.forget_loop.body, lift, hf, hP.clone, this]
  · intro x; simp [streams.Streams.forget_loop.body]
  refine spec_bind (remove_failing (g := fun x : Usize => x.val) hP.byName h.maps.1 (fun x => held (ofLex x.1).2.piece) v hv)
    fun m hm => ?_
  simp [toStreams, hm, Streams.forget]

theorem name_eq (a b : RName) : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU8
    (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8) a b = ok (decide (toName a = toName b)) := by
  have e : toName a = toName b ↔ a.1 = b.1 ∧ a.2.val = b.2.val := by
    rw [reads_name.inj.eq_iff, Prod.ext_iff, Aeneas.Std.Array.ext_iff]
  by_cases z : a.1 = b.1 <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, Rust.array_eq, e, z, Aeneas.Std.Array.ext_iff]

theorem renew_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B)
    (hn : (toStreams s).entries < 2 ^ 60) (n : RName) :
    streams.Streams.renew c o s n ⦃ r => toStreams r = (toStreams s).renew (toName n) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have : s.served.items.length ≤ (toStreams s).entries := by simp [Streams.entries, toStreams]; omega
  unfold streams.Streams.renew streams.Streams.renew_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine spec_bind (collect _ (fun y => decide (toName y.1.2 ≠ toName n)) _ (by omega) ?_ ?_) fun v hv => ?_
  · rintro ⟨⟨p, k⟩, m⟩ l x
    by_cases z : toName k = toName n <;> simp [streams.Streams.renew_loop.body, name_eq, hP.clone, z]
  · intro x; simp [streams.Streams.renew_loop.body]
  refine spec_bind (remove_failing (g := fun x : Usize => x.val) hP.byName h.maps.1 (fun x => decide ((ofLex x.1).2 ≠ toName n)) v hv)
    fun m hm => ?_
  simp [toStreams, hm, Streams.renew]

theorem close_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B)
    (hn : (toStreams s).entries < 2 ^ 60) (ht : s.ticks.val < 2 ^ 40) :
    streams.Streams.close c o s ⦃ r => toStreams r = (toStreams s).close ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have : s.lanes.items.length + s.spent.items.length ≤ (toStreams s).entries := by simp [Streams.entries, toStreams]; omega
  unfold streams.Streams.close streams.Streams.close_loop0 streams.Streams.close_loop1
  simp only [BTreeMap.iter, BTreeMap.clear, bind_tc_ok]
  refine spec_bind (collect _ (fun y => decide ((toLane y.2).streams ≠ [])) _ (by omega) ?_ ?_) fun v hv => ?_
  · rintro ⟨⟨p, k⟩, m⟩ l x
    by_cases z : m.streams.items = [] <;>
      simp [streams.Streams.close_loop0.body, BTreeMap.is_empty, hP.clone, z, toLane, read_eq_nil]
  · intro x; simp [streams.Streams.close_loop0.body]
  refine spec_bind (remove_failing (g := toLane) hP.byLane h.lanes.1 (fun x => decide (x.2.streams ≠ [])) v hv) fun m hm => ?_
  refine spec_bind (earned_spec w _ ht) fun earned ⟨he, _⟩ => ?_
  have he : earned.val = (toStreams s).earned := he
  refine spec_bind (collect _ (fun y => decide ((toStreams s).earned < y.2.val)) _ (by omega) ?_ ?_) fun v hv => ?_
  · rintro ⟨p, m⟩ l x
    by_cases z : m ≤ earned
    · have z' : ¬ (toStreams s).earned < m.val := by rw [← he]; exact not_lt.2 z
      simp only [streams.Streams.close_loop1.body, next_cons, bind_tc_ok, uncurry_apply_pair, hP.clone, z, z']; simp
    · have z' : (toStreams s).earned < m.val := by rw [← he]; exact not_le.1 z
      simp only [streams.Streams.close_loop1.body, next_cons, bind_tc_ok, uncurry_apply_pair, z, z']; simp
  · intro x; simp [streams.Streams.close_loop1.body]
  refine spec_bind (remove_failing (g := fun x : U64 => x.val) hP.peer h.maps.2.1 (fun x => decide ((toStreams s).earned < x.2)) v hv)
    fun m' hm' => ?_
  simp only [spec_ok, toStreams, hm, hm', Streams.close]
  rfl

/-! ## The reader -/
theorem new_spec : streams.Streams.new c o ⦃ s => toStreams s = {} ⦄ := by
  have := Rust.usize_big
  have c64 : chunk = 65536 := rfl
  unfold streams.Streams.new streams.WINDOW
  simp only [BTreeMapKVGlobal.new, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp [toStreams, hj, hi]

theorem lane_size {S : Streams P} {k} {l : streams.Lane} (hm : (k, toLane l) ∈ S.lanes) (hn : S.entries < 2 ^ 62) :
    l.streams.items.length < 2 ^ 62 := by
  have := streams_le hm
  simp only [toLane, length_read] at this; omega

theorem fields {s : streams.Streams P} {S : Streams P} (h : toStreams s = { S with lanes := (toStreams s).lanes }) :
    s.ticks.val = S.ticks ∧ s.window.val = S.window ∧ (toStreams s).busy = S.busy :=
  ⟨congrArg Streams.ticks h, congrArg Streams.window h, by rw [h]⟩
theorem with_lanes {s : streams.Streams P} {S : Streams P} (h : toStreams s = { S with lanes := (toStreams s).lanes })
    (m : BTreeMap (P × U8) streams.Lane Global) : toStreams { s with lanes := m } = { S with lanes := read byLane toLane m } := by
  have : toStreams { s with lanes := m } = { toStreams s with lanes := read byLane toLane m } := rfl
  rw [this, h]

theorem prune_steps (hP : Lawful c o) (w : Words64) {S : Streams P} (h : S.Good B) (hn : S.entries < 2 ^ 62)
    (hz : ∀ x ∈ S.lanes, x.2.stale.length ≤ 2 ^ 60)
    (wanted : BTreeMap (P × RName) (U64 × Usize) Global) (hw : Rises (toWanted wanted)) :
    Steps1 S (fun p l => l.prune S.ticks fun n => (look (toWanted wanted) (toLex (p, n))).isSome)
      fun s key => streams.Streams.prune c o s key wanted := by
  intro s key l hs hr hm hf
  obtain ⟨back, e, -, hb⟩ := get_mut_eq (g := toLane) core.core.clone.CloneGlobal
    (Pair.Insts.CoreCmpOrd o core.cmp.OrdU8) hP.byLane hr key
  obtain ⟨p, k⟩ := key
  simp only [streams.Streams.prune, e, hf, bind_tc_ok, uncurry_apply_pair]
  have f1 := (fields hs).1
  refine spec_bind (lane_prune hP w l s.ticks (f1 ▸ h.lanes.2 _ hm) (lane_size hm hn) (hz _ hm) p wanted hw) ?_
  rintro ⟨v, l'⟩ ⟨h1, h2⟩
  rw [f1] at h1 h2
  refine (spec_ok _).2 ⟨?_, h2⟩
  rw [with_lanes hs, hb l' (by simp [hf]), h1]; rfl

theorem fill_steps (hP : Lawful c o) (w : Words64) (hB : B < 2 ^ 32) {S : Streams P} (h : S.Good B) (hn : S.entries < 2 ^ 62) :
    Steps1 S (fun _ l => l.fill S.ticks S.window chunk) (streams.Streams.fill c o) := by
  intro s key l hs hr hm hf
  obtain ⟨back, e, -, hb⟩ := get_mut_eq (g := toLane) core.core.clone.CloneGlobal
    (Pair.Insts.CoreCmpOrd o core.cmp.OrdU8) hP.byLane hr key
  obtain ⟨f1, f2, -⟩ := fields hs
  simp only [streams.Streams.fill, e, hf, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  refine spec_bind (lane_fill w hB l s.ticks s.window i (f1 ▸ h.lanes.2 _ hm) (lane_size hm hn) (f2 ▸ h.window.2)
    (by rw [hi]; decide)) ?_
  rintro ⟨v, l'⟩ ⟨h1, h2⟩
  rw [f1, f2, hi] at h1 h2
  refine (spec_ok _).2 ⟨?_, h2⟩
  rw [with_lanes hs, hb l' (by simp [hf]), h1]; rfl

theorem repeat_steps (hP : Lawful c o) (w : Words64) (hB : B < 2 ^ 32) {S : Streams P} (h : S.Good B) (hn : S.entries < 2 ^ 62)
    (hz : ∀ x ∈ S.lanes, x.2.stale.length ≤ 2 ^ 60) (ht : S.ticks ≤ 2 ^ 40) :
    Steps1 S (fun p l => l.tick S.ticks S.window ((look S.busy p).getD 0)) (streams.Streams.repeat c o) := by
  intro s key l hs hr hm hf
  obtain ⟨back, e, -, hb⟩ := get_mut_eq (g := toLane) core.core.clone.CloneGlobal
    (Pair.Insts.CoreCmpOrd o core.cmp.OrdU8) hP.byLane hr key
  obtain ⟨f1, f2, f3⟩ := fields hs
  obtain ⟨p, k⟩ := key
  obtain ⟨busy, eb, hbusy⟩ := get_or_eq (g := fun x : U64 => x.val) (m := s.busy) hP.peer (f3 ▸ h.maps.2.2 :) core.marker.CopyU64 p 0#u64
  have hbusy : busy.val = (look S.busy p).getD 0 := f3 ▸ hbusy
  simp only [streams.Streams.repeat, e, eb, hf, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (lane_tick w hB l s.ticks s.window busy (f1 ▸ h.lanes.2 _ hm) (lane_size hm hn) (hz _ hm) (f2 ▸ h.window.2)
    (f1 ▸ ht)) ?_
  rintro ⟨v, l'⟩ ⟨h1, h2⟩
  rw [f1, f2, hbusy] at h1 h2
  refine (spec_ok _).2 ⟨?_, h2⟩
  rw [with_lanes hs, hb l' (by simp [hf]), h1]; rfl

theorem want_spec (hP : Lawful c o) (s : streams.Streams P) (h : (toStreams s).Good B) (p : P) (n : RName) (order : U64)
    (most : Usize) : streams.Streams.want c o s p n order most ⦃ r =>
      toStreams r = (toStreams s).want (byName (p, n), order.val, most.val) ⦄ := by
  unfold streams.Streams.want
  refine spec_bind (lane_spec n) fun k hk => ?_
  obtain ⟨m, e, hm⟩ := remove_eq (g := toLane) core.core.clone.CloneGlobal
    (Pair.Insts.CoreCmpOrd o core.cmp.OrdU8) hP.byLane h.lanes.1 (p, k)
  have lk := look_read (f := byLane) (g := toLane) (m := s.lanes) (p, k)
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun l => toLane l = (look (toStreams s).lanes (byLane (p, k))).getD {} ∧ Rises (toLane l).streams) ?_ ?_
  · cases hf : found byLane s.lanes (p, k) with
    | none =>
      refine spec_mono lane_new fun l hl => ?_
      rw [hf] at lk
      erw [lk, hl]; exact ⟨rfl, List.Pairwise.nil⟩
    | some l =>
      rw [hf] at lk
      exact (spec_ok _).2 ⟨by erw [lk]; rfl, (h.lanes.2 _ (mem_of_look lk)).streams.1⟩
  rintro l ⟨hl, hr⟩
  refine spec_bind (lane_want l hr n order most) fun l' hl' => ?_
  obtain ⟨_, m', e', hm'⟩ := insert_eq (g := toLane) core.core.clone.CloneGlobal hP.byLane (hm ▸ h.lanes.1.erase _) (p, k) l'
  simp only [e', bind_tc_ok, uncurry_apply_pair, spec_ok]
  have key : byLane (p, k) = toLex (p, (toName n).lane) := by rw [← hk]; rfl
  have : toStreams { s with lanes := m' } = { toStreams s with lanes := read byLane toLane m' } := rfl
  rw [this, hm', hm, put_erase, hl', hl, key]; rfl

theorem Turned.begin {s : streams.Streams P} {S f first} {out : Sent P} (h : toStreams s = S) (e : heard out = first) :
    Turned S f first 0 s out := by subst h e; simp [Turned, some2]
theorem heard_nil : heard (alloc.vec.Vec.new (P × streams.Message)) = [] := by simp [heard]

theorem keep_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B) (hr : (toStreams s).Room B)
    (wanted : BTreeMap (P × RName) (U64 × Usize) Global) (hw : (Call.keep (toWanted wanted)).Fits B) :
    streams.Streams.keep c o s wanted ⦃ r => toStreams r.2 = ((toStreams s).keep (toWanted wanted)).1 ∧
      heard r.1 = some2 ((toStreams s).keep (toWanted wanted)).2 ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨hB, ht, hn, hz⟩ := hr
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have g1 := Streams.pruned_good h (toWanted wanted)
  have g2 := Streams.wants_good (toWanted wanted) g1.1 hw3
  have l1 := each_length (toStreams s) (fun p l => l.prune (toStreams s).ticks fun n => (look (toWanted wanted) (toLex (p, n))).isSome)
    fun x hx => by have := (Lane.prune_good (h.lanes.2 x hx) fun n => (look (toWanted wanted) (toLex ((ofLex x.1).1, n))).isSome).2.2.1; omega
  generalize hT : (toWanted wanted).foldl Streams.want ((toStreams s).pruned (toWanted wanted)) = T at g2
  have l2 := each_length T (fun _ l => l.fill T.ticks T.window chunk)
    fun x hx => by have := (Lane.fill_good (g2.1.lanes.2 x hx) g2.1.window.2 chunk).2.2.2.2.1; omega
  unfold streams.Streams.keep
  refine spec_bind (lane_keys hP w s (by omega)) fun before ⟨k1, k2⟩ => ?_
  refine spec_bind (Pₘ := fun r => toStreams r.1 = (toStreams s).pruned (toWanted wanted) ∧
    heard r.2 = some2 ((toStreams s).each fun p l => l.prune (toStreams s).ticks fun n => (look (toWanted wanted) (toLex (p, n))).isSome).2) ?_ ?_
  · unfold streams.Streams.keep_loop0
    refine Rust.index_loop _ (fun i x => Turned (toStreams s) (fun p l => l.prune (toStreams s).ticks fun n => (look (toWanted wanted) (toLex (p, n))).isSome)
      [] i x.1 x.2) _ _ _ _ (by simp) (Turned.begin rfl heard_nil) ?_ ?_
    · rintro i it it' ⟨x, out⟩ hi e hx
      simp only [streams.Streams.keep_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_mono (each_turn hP (prune_steps hP w h (by omega) hz wanted hw1) h.lanes.1 before k1 (by simp; omega)
        (fun a b => ControlFlow.cont (it', a, b)) i (k2 ▸ hi) hx) ?_
      rintro _ ⟨a, b, rfl, z⟩; exact ⟨_, rfl, z⟩
    · rintro it it' ⟨x, out⟩ e hx
      simp only [streams.Streams.keep_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using (k2 ▸ hx).end⟩
  rintro ⟨s1, out⟩ ⟨h1, o1⟩
  simp only [uncurry_apply_pair, BTreeMap.iter, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => toStreams r = T) ?_ ?_
  · unfold streams.Streams.keep_loop1
    refine iter_loop _ (fun l x => (toStreams x).Good B ∧ (∀ y ∈ l, y.2.2.val ≤ B) ∧
      (l.map fun y => (byName y.1, y.2.1.val, y.2.2.val)).foldl Streams.want (toStreams x) = T) _ _ _
      ⟨h1 ▸ g1.1, fun y hy => hw3 _ (List.mem_map_of_mem hy), by rw [h1, ← hT]; rfl⟩ ?_ ?_
    · rintro ⟨⟨p, n⟩, order, most⟩ l x ⟨a1, a2, a3⟩
      simp only [streams.Streams.keep_loop1.body, next_cons, bind_tc_ok, uncurry_apply_pair, hP.clone]
      refine spec_bind (want_spec hP x a1 p n order most) fun y hy => ?_
      exact (spec_ok _).2 ⟨_, rfl, hy ▸ (Streams.want_good a1 _ (a2 _ List.mem_cons_self)).1, fun z hz => a2 z (by simp [hz]),
        by rw [hy]; exact a3⟩
    · rintro x ⟨-, -, a3⟩
      simpa [streams.Streams.keep_loop1.body] using a3
  intro s2 h2
  have nT : T.entries < 2 ^ 62 := by omega
  refine spec_bind (lane_keys hP w s2 (h2 ▸ nT)) fun after ⟨k1, k2⟩ => ?_
  rw [h2] at k1 k2
  unfold streams.Streams.keep_loop2
  have lo : (heard out).length ≤ 2 * (toStreams s).entries := by rw [o1]; simpa [some2] using l1
  refine Rust.index_loop _ (fun i x => Turned T (fun _ l => l.fill T.ticks T.window chunk) (heard out) i x.1 x.2) _ _ _ _
    (by simp) (Turned.begin h2 rfl) ?_ ?_
  · rintro i it it' ⟨x, out'⟩ hi e hx
    simp only [streams.Streams.keep_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_mono (each_turn hP (fill_steps hP w hB g2.1 nT) g2.1.lanes.1 after k1 (by omega)
      (fun a b => ControlFlow.cont (it', a, b)) i (k2 ▸ hi) hx) ?_
    rintro _ ⟨a, b, rfl, z⟩; exact ⟨_, rfl, z⟩
  · rintro it it' ⟨x, out'⟩ e hx
    simp only [streams.Streams.keep_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have := (k2 ▸ hx).end
    rw [g2.2.2.1, g2.2.2.2, g1.2.2.1, g1.2.2.2, o1, ← hT] at this
    exact ⟨_, rfl, this.1, by rw [this.2]; simp [some2, Streams.keep, Streams.pruned]⟩

theorem tick_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B) (hr : (toStreams s).Room B) :
    streams.Streams.tick c o s ⦃ r => toStreams r.2 = (toStreams s).tick.1 ∧ heard r.1 = some2 (toStreams s).tick.2 ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨hB, ht, hn, hz⟩ := hr
  have ht' : s.ticks.val < 2 ^ 40 := ht
  unfold streams.Streams.tick
  step as ⟨i, hi⟩
  have e1 : toStreams { s with ticks := i } = { toStreams s with ticks := (toStreams s).ticks + 1 } := by simp [toStreams, hi]
  generalize hT : ({ toStreams s with ticks := (toStreams s).ticks + 1 } : Streams P) = T at e1
  have g : T.Good B := hT ▸ h.ticked
  have nT : T.entries < 2 ^ 60 := hT ▸ hn
  have tT : T.ticks ≤ 2 ^ 40 := by rw [← hT]; exact ht
  have l1 := each_length T (fun p l => l.tick T.ticks T.window ((look T.busy p).getD 0))
    fun x hx => (Lane.tick_good (g.lanes.2 x hx) g.window.2 _).2.2.1
  refine spec_bind (lane_keys hP w { s with ticks := i } (by rw [e1]; omega)) fun keys ⟨k1, k2⟩ => ?_
  rw [e1] at k1 k2
  unfold streams.Streams.tick_loop
  refine Rust.index_loop _ (fun i x => Turned T (fun p l => l.tick T.ticks T.window ((look T.busy p).getD 0)) [] i x.1 x.2)
    _ _ _ _ (by simp) (Turned.begin e1 heard_nil) ?_ ?_
  · rintro i it it' ⟨x, out⟩ hi e hx
    simp only [streams.Streams.tick_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_mono (each_turn hP (repeat_steps hP w hB g (by omega) (hT ▸ hz) tT) g.lanes.1 keys k1 (by simp; omega)
      (fun a b => ControlFlow.cont (it', a, b)) i (k2 ▸ hi) hx) ?_
    rintro _ ⟨a, b, rfl, z⟩; exact ⟨_, rfl, z⟩
  · rintro it it' ⟨x, out⟩ e hx
    simp only [streams.Streams.tick_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have := (k2 ▸ hx).end
    subst hT
    exact ⟨_, rfl, by simpa [Streams.tick] using this⟩

theorem take_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B) (hr : (toStreams s).Room B)
    (p : P) (n : RName) (total place : Usize) (b : Slice U8) (hb : b.val.length ≤ chunk) :
    streams.Streams.take c o s p n total place b ⦃ r =>
      let x := (toStreams s).take p (toName n) total.val place.val (Rust.bytes b.val)
      toStreams r.2 = x.1 ∧ Says r.1.1 x.2.1 ∧ toWhole r.1.2 = x.2.2 ⦄ := by
  obtain ⟨hB, ht, hn, -⟩ := hr
  obtain ⟨kind, d⟩ := n
  unfold streams.Streams.take Streams.take
  simp only [uncurry_apply_pair, lift, bind_tc_ok, hP.clone]
  have nm : (toName (kind, d)).as ((toName (kind, d)).kind % 128) = toName (kind &&& ~~~streams.AGAIN, d) := by
    simp only [toName, unmark]; rfl
  rw [nm, has_mark]
  refine spec_bind (lane_spec _) fun k hk => ?_
  obtain ⟨m, e, hm⟩ := remove_eq (g := toLane) core.core.clone.CloneGlobal
    (Pair.Insts.CoreCmpOrd o core.cmp.OrdU8) hP.byLane h.lanes.1 (p, k)
  have lk : look (toStreams s).lanes (byLane (p, k)) = _ := look_read (f := byLane) (g := toLane) (m := s.lanes) (p, k)
  have key : toLex (p, (toName (kind &&& ~~~streams.AGAIN, d)).lane) = byLane (p, k) := by rw [← hk]; rfl
  simp only [e, bind_tc_ok, uncurry_apply_pair, key, lk]
  cases hf : found byLane s.lanes (p, k) with
  | none =>
    rw [hf] at lk
    refine (spec_ok _).2 ⟨?_, Says.nil, rfl⟩
    have : toStreams { s with lanes := m } = { toStreams s with lanes := read byLane toLane m } := rfl
    rw [this, hm]; erw [erase_of_none lk]; rfl
  | some l =>
    rw [hf] at lk
    have mem := mem_of_look lk
    obtain ⟨_, m1, e1, r1⟩ := insert_eq (g := fun x : U64 => x.val) core.core.clone.CloneGlobal hP.peer h.maps.2.2 p s.ticks
    simp only [e1, bind_tc_ok, uncurry_apply_pair, Option.map_some]
    refine spec_bind (lane_take w hB l s.ticks s.window _ _ total place b (h.lanes.2 _ mem) (lane_size mem (by omega))
      h.window.2 ht.le hb) ?_
    rintro ⟨taken, l'⟩ ⟨h1, h2, h3⟩
    obtain ⟨_, m2, e2, r2⟩ := insert_eq (g := toLane) core.core.clone.CloneGlobal hP.byLane (hm ▸ h.lanes.1.erase _) (p, k) l'
    simp only [e2, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨?_, h2, h3⟩
    have : toStreams { s with lanes := m2, busy := m1 } =
      { toStreams s with lanes := read byLane toLane m2, busy := read id (·.val) m1 } := rfl
    rw [this, r1, r2, hm, put_erase, h1]; rfl

/-! ## Shards -/
theorem gathers (w : Words64) : Gathers := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  intro S
  refine ⟨by simp [streams.Gathered.Insts.CoreDefaultDefault.default, BTreeMapKVGlobal.new, toGathered], ?_⟩
  intro g f k top shard given hf h hg
  unfold streams.Gathered.gather gather
  obtain ⟨m, e, hm⟩ := remove_eq (g := toShards) core.core.clone.CloneGlobal
    (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) (reads_array _) h.1 top
  have lk : look (toGathered g) (Rust.bytes top.val) = _ :=
    look_read (f := fun x : Array U8 48#usize => Rust.bytes x.val) (g := toShards) (m := g) top
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun u => toShards u = (look (toGathered g) (Rust.bytes top.val)).getD [] ∧ Rises (toShards u) ∧
    (toShards u).length ≤ f.val ∧ ∀ y ∈ toShards u, given (Rust.bytes top.val) y) ?_ ?_
  · cases hf : found (fun x : Array U8 48#usize => Rust.bytes x.val) g top with
    | none => rw [hf] at lk; simp [lk, BTreeMapKVGlobal.new, toShards, Rises]
    | some u => rw [hf] at lk; exact (spec_ok _).2 ⟨by rw [lk]; rfl, h.2 _ (mem_of_look lk)⟩
  rintro u ⟨u1, u2, u3, u4⟩
  obtain ⟨_, u', e', hu⟩ := insert_eq (g := id) core.core.clone.CloneGlobal reads_u16 u2 k shard
  have hu : toShards u' = put (toShards u) k.val shard := hu
  have len := length_put_le u2 k.val shard
  have ok' : ∀ y ∈ toShards u', given (Rust.bytes top.val) y := fun y hy => by
    rcases mem_put.1 (hu ▸ hy) with rfl | ⟨z, -⟩
    exacts [hg, u4 y z]
  have size : (⟨BitVec.ofNat _ u'.items.length⟩ : Usize).val = (toShards u').length := by
    rw [Rust.usize_mk_val _ (by rw [← hu] at len; simp [toShards] at len u3; omega)]; simp [toShards]
  simp only [e', bind_tc_ok, uncurry_apply_pair, BTreeMap.len, ← u1, ← hu]
  have filed : Filed f.val given (read (fun x : Array U8 48#usize => Rust.bytes x.val) toShards m) :=
    hm ▸ ⟨h.1.erase _, fun x hx => h.2 x (mem_erase.1 hx).1⟩
  split
  · rename_i z
    have z : f.val < (toShards u').length := size ▸ z
    rw [if_pos z]
    refine (spec_ok _).2 ⟨by rw [toGathered, hm]; rfl, filed, ?_⟩
    intro y hy
    obtain rfl : u' = y := Option.some.inj hy
    exact ⟨hu ▸ u2.put _ _, by rw [hu] at z ⊢; omega, ok'⟩
  · rename_i z
    have z : ¬ f.val < (toShards u').length := size ▸ z
    rw [if_neg z]
    obtain ⟨_, m', e2, r2⟩ := insert_eq (g := toShards) core.core.clone.CloneGlobal (reads_array _) filed.1 top u'
    simp only [e2, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨by rw [toGathered, r2, hm, put_erase]; rfl, ?_, by simp⟩
    rw [toGathered, r2]
    refine ⟨filed.1.put _ _, fun x hx => ?_⟩
    rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    · exact ⟨hu ▸ u2.put _ _, by dsimp only; omega, ok'⟩
    · exact filed.2 x hx

end Refine.ChainStreams
