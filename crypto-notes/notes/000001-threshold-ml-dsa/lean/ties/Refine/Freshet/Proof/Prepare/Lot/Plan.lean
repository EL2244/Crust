import Refine.Freshet.Proof.Prepare.Lot.Form
import Refine.Freshet.Proof.Prepare.Values
/-! # party.rs: the plan and its keys -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open ControlFlow
open Refine.RangeKeys (get_set! list_ext! nats_get owned_get sidx sfrom vpush vfill setSlice_eq bytes_cut range_map_get)
open Refine.RangeKeys.Spec (bodyOf)

theorem take_next! {α : Type} [Inhabited α] (l : List α) {j : ℕ} (h : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l j h]; rfl

@[step] theorem plan_distinct_spec (P : Slice U8) : party.distinct P ⦃ r => r = true ↔ (nats P.val).Nodup ⦄ := by
  unfold party.distinct party.distinct_loop
  dsimp only
  refine index_loop _ (fun k (s : Std.Array Bool 256#usize × Bool) => (∀ v < 256, s.1.val[v]! = true ↔ v ∈ (nats P.val).take k) ∧
    (s.2 = true ↔ ((nats P.val).take k).Nodup)) _ 0#usize P.len _ (by simp) ⟨fun v hv => by
      rw [Array.repeat_val, getElem!_pos (List.replicate _ _) _ (by rwa [List.length_replicate]), List.getElem_replicate]; simp,
      by simp⟩ ?_ ?_
  · rintro j it it' ⟨seen, good⟩ hj hn ⟨l1, l2⟩
    have hj' : j.val < P.val.length := by simpa using hj
    dsimp only at l1 l2
    unfold party.distinct_loop.body
    dsimp only
    simp only [hn, bind_tc_ok, uncurry_apply_pair, Refine.RangeKeys.sget P rfl hj', lift]
    rw [take_next! _ (by simpa using hj'), nats_get]
    generalize P.val[j.val]! = c
    have ec : (UScalar.cast .Usize c).val = c.val := by simp
    have lc : c.val < 256 := by scalar_tac
    apply spec_bind (Pₘ := fun b : Bool => b = true ↔ good = true ∧ c.val ∉ (nats P.val).take j.val)
    · split
      · step as ⟨b, hb⟩
        rw [← l1 _ lc, ← ec, ← hb]; simp [*]
      · exact (WP.spec_ok _).2 (by simp [*])
    intro b hb
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun v hv => ?_, ?_⟩
    · rw [ha, Array.set_val_eq, get_set! _ _ _ _ (by simp; omega), ec, List.mem_append, List.mem_singleton, ← l1 v hv]
      split <;> simp [*]
    · rw [hb, l2, List.nodup_append]
      exact and_congr_right fun _ => ⟨fun h => ⟨by simp, fun x hx y hy => by rintro rfl; exact h (List.mem_singleton.1 hy ▸ hx)⟩,
        fun h c => h.2 _ c _ (by simp) rfl⟩
  · rintro it it' ⟨seen, good⟩ hn ⟨-, l2⟩
    unfold party.distinct_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at l2
    exact (WP.spec_ok _).2 ⟨_, rfl, l2⟩

theorem lot_body_len : shape.KEY_BODY_LEN = ok 4416#usize := by
  refine Refine.RangeKeys.eq_ok ?_
  have hK : nilas.suite.K.val = 6 := by simp [nilas.suite.K]
  have hQ : nilas.vector.Q_BITS.val = 23 := by simp [nilas.vector.Q_BITS]
  have := usize_big
  unfold shape.KEY_BODY_LEN
  refine spec_mono (Refine.Nilas.packed_len_spec _ _ (by omega) (by rw [hK, hQ]; omega)) fun r hr => ?_
  rw [hK, hQ] at hr; scalar_tac

theorem plan_read_sums (n : Usize) (x : Slice U8) (hl : 4416 * n.val ≤ x.val.length) :
    party.Plan.decode_loop ⟨0#usize, n⟩ x (alloc.vec.Vec.new WordsK) true ⦃ sums good =>
      sums.val.map (fun v => modQ 6 v.val) = (List.range n.val).map (fun k => bodyOf ((bytes x.val).drop (4416 * k))) ∧
      (good = true ↔ ∀ k < n.val, ∀ i < 1536, field 23 ((bytes x.val).drop (4416 * k)) i < q) ∧
      (good = true → ∀ v ∈ sums.val, Within q 6 v.val) ⦄ := by
  unfold party.Plan.decode_loop
  have hK : nilas.suite.K.val = 6 := by simp [nilas.suite.K]
  have hQ : nilas.vector.Q_BITS.val = 23 := by simp [nilas.vector.Q_BITS]
  have : x.val.length ≤ Usize.max := x.property
  refine index_loop _ (fun m (s : alloc.vec.Vec WordsK × Bool) =>
    s.1.val.map (fun v => modQ 6 v.val) = (List.range m).map (fun k => bodyOf ((bytes x.val).drop (4416 * k))) ∧
      (s.2 = true ↔ ∀ k < m, ∀ i < 1536, field 23 ((bytes x.val).drop (4416 * k)) i < q) ∧
      (s.2 = true → ∀ v ∈ s.1.val, Within q 6 v.val)) _ 0#usize n _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨sums, good⟩ hk hn ⟨l1, l2, l3⟩
    dsimp only at l1 l2 l3
    have ls : sums.val.length = k.val := by simpa using congrArg List.length l1
    unfold party.Plan.decode_loop.body
    dsimp only
    simp only [hn, lot_body_len, lift, bind_tc_ok]
    step as ⟨i, hi⟩
    step with Refine.Nilas.get_vector_spec x i nilas.vector.Q_BITS (by omega) (by omega) (by omega) as ⟨a, _, ha⟩
    rw [hQ, hi] at ha
    step with vpush as ⟨s, hs, ls'⟩
    have e : s.val.map (fun v => modQ 6 v.val) = (List.range (k.val + 1)).map fun k => bodyOf ((bytes x.val).drop (4416 * k)) := by
      rw [hs, List.range_succ, List.map_append, List.map_append, l1]
      exact congrArg (_ ++ [·]) (funext fun i => by simp only [modQ, bodyOf, ha i.val i.isLt])
    split
    · step as ⟨a', ha'⟩
      rw [hs, Refine.RangeKeys.get_last _ _ ls.symm] at ha'
      step as ⟨b, hb⟩
      rw [ha', hK, to_slice_val] at hb
      refine ⟨_, rfl, e, ?_, fun c v hv => ?_⟩
      · rw [Nat.forall_lt_succ_right, ← l2, hb, and_iff_right ‹_›]
        exact forall₂_congr fun i hi => by rw [ha i hi]
      · rw [hs] at hv
        exact (List.mem_append.1 hv).elim (l3 ‹_› v) fun c' => List.mem_singleton.1 c' ▸ hb.1 c
    · exact (WP.spec_ok _).2 ⟨_, rfl, e, by rw [Nat.forall_lt_succ_right, ← l2]; simp [*], nofun⟩
  · rintro it it' ⟨sums, good⟩ hn hs
    unfold party.Plan.decode_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[step] theorem plan_decode_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (S req : Slice U8) :
    party.Plan.decode grp x S req ⦃ r =>
      Gives id planOf (PlanGood g (shapeOf x) (nats S.val)) r (readPlan g (shapeOf x) (nats S.val) (bytes req.val)) ⦄ := by
  unfold party.Plan.decode readPlan
  obtain ⟨-, -, -, -, -, k1, -⟩ := hx.sizes h.setting.ok
  obtain ⟨-, f1, -⟩ := h.setting.ok.sizes
  have ef := h.setting.f
  have big := usize_big
  simp only [lot_body_len, bind_tc_ok, bytes_length]
  step with keys_spec hw h hx as ⟨k, hk⟩
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨e, he⟩
  rw [← hk, ← ha]
  split
  · exact (WP.spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  have l1 : a.val + (g.s.f + 1) ≤ req.val.length := by scalar_tac
  step with keys_spec hw h hx as ⟨k', hk'⟩
  step with plan_read_sums k' req (by omega) as ⟨sums, good, s1, s2, s3⟩
  rw [hk', ← hk] at s1 s2
  split
  swap
  · refine (WP.spec_ok _).2 (if_pos (.inr ?_))
    by_contra c
    exact ‹¬ good = true› (s2.2 fun k hk i hi => lt_of_not_ge fun c' => c ⟨k, hk, i, hi, c'⟩)
  rw [if_neg (by
    rintro (c | ⟨k, hk, i, hi, c⟩)
    · omega
    · exact absurd (s2.1 ‹_› k hk i hi) (not_lt.2 c))]
  step with part req a e (g.s.f + 1) as ⟨u, hu, lu⟩
  step as ⟨K, hK⟩
  apply spec_bind (sfrom req e (by omega))
  rintro v ⟨hv, -⟩
  step as ⟨P, hP⟩
  have eK : numbers (cut (bytes req.val) a.val (g.s.f + 1)) = nats K.val := by
    rw [hK, hu, ← bytes_cut, numbers, Refine.Nilas.map_val_bytes]
  have eP : numbers ((bytes req.val).drop (a.val + (g.s.f + 1))) = nats P.val := by
    rw [hP, hv, ← bytes_drop, numbers, Refine.Nilas.map_val_bytes, he, hi, ef]; rfl
  rw [eK, eP]
  step with rising_spec h as ⟨b, hb⟩
  rw [deref_val] at hb
  apply spec_bind (Pₘ := fun y : Bool => y = true ↔ g.s.Rising (nats K.val) ∧ (nats P.val).Nodup)
  · split
    · exact spec_mono (plan_distinct_spec _) fun r hr => by rw [hr, deref_val, and_iff_right (hb.1 ‹_›)]
    · exact (WP.spec_ok _).2 (by rw [← hb]; simp [*])
  intro y hy
  split
  swap
  · exact (WP.spec_ok _).2 (if_neg fun c => ‹¬ y = true› (hy.2 ⟨c.1, c.2.1⟩))
  step as ⟨b1, h1⟩
  rw [deref_val] at h1
  split
  swap
  · exact (WP.spec_ok _).2 (if_neg fun c => ‹¬ b1 = true› (h1.2 c.2.2.1))
  step as ⟨b2, h2⟩
  rw [deref_val, deref_val] at h2
  split
  swap
  · exact (WP.spec_ok _).2 (if_neg fun c => ‹¬ b2 = true› (h2.2 c.2.2.2))
  obtain ⟨y1, y2⟩ := hy.1 ‹_›
  refine (WP.spec_ok _).2 ⟨?_, ⟨?_, y1, y2, h2.1 ‹_›, h1.1 ‹_›, ?_⟩, s3 ‹_›⟩
  · rw [if_pos ⟨y1, y2, h1.1 ‹_›, h2.1 ‹_›⟩, planOf, s1]
  · simp [planOf, hK, lu]
  · simp only [planOf, s1, List.length_map, List.length_range, hk]

/-- A sum over the places of block k. -/
theorem sum_key_block {M : Type} [AddCommMonoid M] (f : ℕ → M) {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    ∑ z ∈ Finset.range (n * d), (if z / d = k then f z else 0) = if k < n then ∑ j ∈ Finset.range d, f (k * d + j) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∑ j ∈ Finset.range d, (if (n * d + j) / d = k then f (n * d + j) else 0) =
        ∑ j ∈ Finset.range d, if n = k then f (n * d + j) else 0 := Finset.sum_congr rfl fun j hj => by
      rw [Nat.mul_comm n, Nat.mul_add_div hd, Nat.div_eq_of_lt (Finset.mem_range.1 hj), Nat.add_zero]
    rw [Nat.succ_mul, Finset.sum_range_add, ih, e]
    rcases Nat.lt_trichotomy k n with c | rfl | c
    · simp [c, c.ne', Nat.lt_succ_of_lt c]
    · simp
    · simp [c.ne, c.le.not_gt, Nat.not_lt.2 (Nat.succ_le_of_lt c)]

theorem plan_sums_clone (v : alloc.vec.Vec WordsK) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 6#usize (core.clone.CloneArray 256#usize core.clone.CloneU32)) v = ok v := by
  have one {T : Type} {N : Usize} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (a : Std.Array T N) :
      (core.clone.CloneArray N i).clone a = ok a := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec i a fun x _ => h x)
    exact e
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) fun x _ => one _ (one core.clone.CloneU32 fun _ => rfl) x)
  rw [alloc.vec.CloneVec.clone, e, ← h, bind_tc_ok]

theorem split_keys_spec (h : GroupIs grp g) (out : alloc.vec.Vec U8) (sums : alloc.vec.Vec WordsK) (n : Usize) (hn : n.val = sums.val.length)
    (ho : out.val.length = 1952 * n.val) (hs : ∀ v ∈ sums.val, Within q 6 v.val) :
    party.Plan.keys_loop1 ⟨0#usize, n⟩ grp out sums ⦃ r => r.val.length = 1952 * n.val ∧
      bytes r.val = (List.range n.val).flatMap fun k => (PK.of g.a (modQ 6 (sums.val[k]!).val)).encode ⦄ := by
  unfold party.Plan.keys_loop1
  have : out.val.length ≤ Usize.max := out.property
  refine index_loop _ (fun m (s : alloc.vec.Vec U8 × alloc.vec.Vec WordsK) => s.1.val.length = 1952 * n.val ∧ s.2.val.length = n.val ∧
    (∀ j, m ≤ j → s.2.val[j]! = sums.val[j]!) ∧
    bytes (s.1.val.take (1952 * m)) = (List.range m).flatMap fun k => (PK.of g.a (modQ 6 (sums.val[k]!).val)).encode) _
    0#usize n _ (by simp) ⟨ho, hn.symm, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨o, t⟩ hk hn' ⟨l1, l2, l3, l4⟩
    dsimp only at l1 l2 l3 l4
    unfold party.Plan.keys_loop1.body
    dsimp only
    simp only [hn', pk_len, bind_tc_ok]
    apply spec_bind (Refine.RangeKeys.vmut t k (by omega))
    rintro ⟨a, back⟩ ⟨e1, e2⟩
    simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    simp only [alloc.vec.Vec.index_mut, bind_assoc_eq]
    apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i, i2⟩ o.slice (by scalar_tac)
      (show i2.val ≤ o.val.length by omega))
    rintro ⟨s, back1⟩ ⟨-, e4, e5⟩
    have ea : a = sums.val[k.val]! := e1.trans (l3 _ le_rfl)
    have key := Refine.Nilas.split_key_spec grp.basis.rho g.a.2 a.to_slice s (by simp)
      (by rw [to_slice_val, ea]; exact hs _ (Refine.QuorumLock.get_mem (by omega))) (by scalar_tac)
    rw [Refine.Nilas.set_eq, h.rho, to_slice_val, ea] at key
    simp only [uncurry_apply_pair, pure, bind_tc_ok, ea]
    apply spec_bind key
    rintro ⟨t0, pk⟩ ⟨p1, p2⟩
    dsimp only at p1 p2
    have eo : (back1 pk).val = o.val.take (1952 * k.val) ++ pk.val ++ o.val.drop (1952 * k.val + 1952) := by
      rw [e5, Slice.setSlice!_val, ← hi, ← p2]; exact setSlice_eq o.val pk.val i.val (by omega)
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_, by simp [e2, l2], fun j hj => ?_, ?_⟩
    · rw [vec_mk_val, eo]; simp; omega
    · rw [e2, get_set! _ _ _ _ (by omega), if_neg (by omega), l3 j (by omega)]
    · rw [vec_mk_val, eo, List.take_left' (by simp; omega), bytes_append, l4, p1, List.range_succ, List.flatMap_append]; simp
  · rintro it it' ⟨o, t⟩ hn' ⟨l1, -, -, l4⟩
    unfold party.Plan.keys_loop1.body
    dsimp only
    simp only [hn', bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, l1, by rwa [List.take_of_length_le l1.le] at l4⟩

variable [X : Ext]
@[step] theorem plan_keys_spec (U : At X O grp g) (π : party.Plan) (sid : A64) (sorted : Slice lot.Sorted) (ds : Strings) (req : Slice U8)
    (hf : sh.Fits g) (hπ : PlanGood g sh g.s.parties π) (hs : SortedFor g (sorted.val.map sortedOf) sh (planOf π).makers)
    (hn : ds.val.length = g.s.n) (hd : ∀ i ∈ (planOf π).makers, (owned ds.val)[i - 1]!.length = 64 * sh.keyLots)
    (hr : 51 * sh.keys * (g.s.f + 1) ≤ req.val.length) :
    π.keys grp sid sorted ds req ⦃ r => Gives (·.val) (bytes ·.val) (·.val.length = 1952 * sh.keys) r
      ((planOf π).keys O g (bytes sid.val) (sorted.val.map sortedOf) (owned ds.val) (bytes req.val)) ⦄ := by
  unfold party.Plan.keys party.Plan.keys_loop0 Plan.keys
  obtain ⟨-, -, -, -, -, k1, -⟩ := hf.sizes U.group.setting.ok
  obtain ⟨-, f1, -⟩ := U.group.setting.ok.sizes
  obtain ⟨⟨p1, p2, -, -, -, p3⟩, red⟩ := hπ
  have big := usize_big
  have ld : π.makers.val.length = g.s.f + 1 := by simpa [planOf] using p1
  have lk : π.sums.val.length = sh.keys := by simpa [planOf] using p3
  have : sh.keys * (g.s.f + 1) ≤ 16 * 43 := Nat.mul_le_mul k1 (by omega)
  rw [Nat.mul_assoc] at hr
  rw [p1, p3]
  simp only [pk_len, plan_sums_clone, bind_tc_ok]
  step as ⟨m, hm⟩
  step with vfill core.clone.CloneU8 0#u8 m rfl as ⟨out, ho⟩
  step as ⟨n, hn'⟩
  have en : n.val = sh.keys * (g.s.f + 1) := by rw [hn', ← lk, ← ld]; simp
  let i z := (planOf π).makers[z % (g.s.f + 1)]!
  let a z := (sorted.val.map sortedOf)[i z - 1]!.keys[z / (g.s.f + 1)]!
  let y z := commit O (bytes sid.val) (i z) (a z) (cut (bytes req.val) (51 * z) 51)
  let bad z := decide (¬ (SeedsFit (cut (bytes req.val) (51 * z) 51) ∧ cut (owned ds.val)[i z - 1]! (64 * a z) 64 = (y z).1))
  have mi : ∀ z, i z ∈ (planOf π).makers := fun z => Refine.QuorumLock.get_mem (p1 ▸ Nat.mod_lt _ (by omega))
  let I (w : ℕ) (s : alloc.vec.Vec WordsK × U8) : Prop := s.1.val.length = sh.keys ∧ (∀ v ∈ s.1.val, Within q 6 v.val) ∧
    (∀ k < sh.keys, modQ 6 (s.1.val[k]!).val =
      (planOf π).sums[k]! - ∑ z ∈ Finset.range w, if z / (g.s.f + 1) = k then (y z).2 else 0) ∧
    s.2.val = ((((List.range w).filter bad).getLast?).map i).getD 0
  apply spec_bind (index_loop _ I (I n.val) 0#usize n (π.sums, 0#u8) (by simp) ⟨lk, red, fun k hk => by simp [planOf, lk ▸ hk], rfl⟩ ?_ ?_)
  · rintro ⟨sums, b⟩ ⟨l1, l2, l3, l4⟩
    dsimp only at l1 l2 l3 l4
    simp only [uncurry_apply_pair]
    step with split_keys_spec U.group out sums sums.len rfl (by simp [ho, hm, lk, l1]) l2 as ⟨r, r1, r2⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, l1] at r1 r2
    rw [en] at l3 l4
    show WP.spec _ fun r => Gives _ _ _ r (match ((List.range _).filter bad).getLast? with | some x => _ | none => _)
    generalize ((List.range (sh.keys * (g.s.f + 1))).filter bad).getLast? = o at l4
    rcases o with _ | z
    · have l4 : b.val = 0 := l4
      rw [if_pos (by scalar_tac)]
      refine (WP.spec_ok _).2 ⟨congrArg Except.ok (Eq.symm (r2.trans ?_)), r1⟩
      refine List.flatMap_congr fun k hk => ?_
      rw [l3 k (List.mem_range.1 hk), sum_key_block _ (by omega), if_pos (List.mem_range.1 hk)]
    · have := (p2.2 _ (mi z)).1
      have l4 : b.val = i z := l4
      rw [if_neg (by scalar_tac)]
      exact (WP.spec_ok _).2 (congrArg Except.error l4.symm)
  · rintro z it it' ⟨sums, b⟩ hz hn ⟨l1, l2, l3, l4⟩
    dsimp only at l1 l2 l3 l4
    have lz : z.val / (g.s.f + 1) < sh.keys := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    obtain ⟨i1, i2⟩ := p2.2 _ (mi z.val)
    obtain ⟨s1, -, -, s2, -⟩ := hs.2 _ (mi z.val)
    have ls : sorted.val.length = g.s.n := by simpa using hs.1
    unfold party.Plan.keys_loop0.body
    dsimp only
    simp only [hn, lot_seed_len, lift, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨j, hj⟩
    have ek : k.val = z.val / (g.s.f + 1) := by rw [hk, ← ld]; simp
    have ej : j.val = z.val % (g.s.f + 1) := by rw [hj, ← ld]; simp
    have lj : j.val < π.makers.val.length := by rw [ej, ld]; exact Nat.mod_lt _ (by omega)
    step as ⟨d, hd'⟩
    have ed : d.val = i z.val := by rw [hd', ej, ← nats_get]; rfl
    have ec : (UScalar.cast .Usize d).val = d.val := by simp
    step as ⟨c, hc⟩
    have lc : c.val < sorted.val.length := by omega
    step with Slice.index_usize_spec as ⟨s, e⟩
    have es : (sorted.val.map sortedOf)[i z.val - 1]! = sortedOf s := by
      rw [← ed, ← ec, ← hc, getElem!_pos (List.map _ _) _ (by simpa using lc), List.getElem_map, e]
    rw [es] at s1 s2
    have s1 : s.keys.val.length = sh.keys := by simpa [sortedOf] using s1
    step as ⟨l, hl⟩
    have el : l.val = a z.val := by simp only [a, es, sortedOf, nats_get, ← ek, hl]
    have ll : l.val < sh.keyLots := s2 _ (hl ▸ List.mem_map_of_mem (Refine.QuorumLock.get_mem (by omega)))
    step as ⟨c', hc'⟩
    step as ⟨listed, hlisted⟩
    have eo : (owned ds.val)[i z.val - 1]! = bytes listed.deref.val := by rw [owned_get, hlisted, hc', ec, ed, deref_val]
    have lo := hd _ (mi z.val)
    rw [eo, bytes_length] at lo
    step as ⟨p, hp⟩
    apply spec_bind (sfrom req p (by omega))
    rintro op ⟨hop, lop⟩
    apply spec_bind (Refine.RangeKeys.vmut' sums k (by omega))
    rintro ⟨v, back⟩ ⟨e1, e2⟩
    simp only [uncurry_apply_pair]
    step with open_key_spec U.runs U.wide sid d l listed.deref op v (by omega) (by omega)
      (e1 ▸ l2 _ (Refine.QuorumLock.get_mem (by omega))) as ⟨r, w, w1, w2, w3⟩
    rw [hop, bytes_drop, hp, ← cut, ed, el] at w2 w3
    rw [← eo] at w3
    have next (b' : U8) (hb : b'.val = if bad z.val then i z.val else b.val) : I (z.val + 1) (back w, b') := by
      refine ⟨by simp [e2, l1], fun t ht => (List.mem_or_eq_of_mem_set (e2 w ▸ ht)).elim (l2 t) (· ▸ w1), fun k' hk' => ?_, ?_⟩
      · rw [e2, get_set! _ _ _ _ (by omega), Finset.sum_range_succ, ← sub_sub, ← l3 k' hk', ← ek]
        by_cases c : k' = k.val
        · rw [if_pos c, if_pos c.symm, w2, e1, c]
        · rw [if_neg c, if_neg (Ne.symm c), sub_zero]
      · rw [hb, Refine.RangeKeys.filter_range_succ, l4]
        split <;> simp
    by_cases c : bad z.val = true
    · rw [w3, if_neg (of_decide_eq_true c)]
      simp only [core.result.Result.is_err, bind_tc_ok, if_true]
      exact (WP.spec_ok _).2 ⟨_, rfl, next d (by rw [if_pos c, ed])⟩
    · rw [w3, if_pos (not_not.1 (mt decide_eq_true c))]
      simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (WP.spec_ok _).2 ⟨_, rfl, next b (by rw [if_neg c])⟩
  · rintro it it' ⟨sums, b⟩ hn hs
    unfold party.Plan.keys_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.Freshet.Prepare
