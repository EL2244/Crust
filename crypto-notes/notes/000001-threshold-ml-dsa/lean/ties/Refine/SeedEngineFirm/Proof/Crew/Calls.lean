import Refine.SeedEngineFirm.Proof.Crew.Sets
/-! # The calls on crews -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Crew
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Fit
open Common (Bytes)
open Start Reader
variable {n : ℕ} {key : ℕ → Bytes}

/-- The places in L hold their keys, and the others zeros. -/
def Placed (n : ℕ) (key : ℕ → Bytes) (v : List (Array U8 32#usize)) (L : List ℕ) : Prop :=
  Cells (fun a y => bytes a.val = y) v n fun l => if l ∈ L then key l else List.replicate 32 0
theorem Placed.zero (c : Usize) : Placed c.val key (List.replicate c.val (Array.repeat 32#usize 0#u8)) [] :=
  (Cells.fill (Is := fun (a : Array U8 32#usize) y => bytes a.val = y) (y := List.replicate 32 0) (by decide +kernel) _).congr fun _ _ => if_neg (by simp) |>.symm
theorem Placed.set {v L j a} (h : Placed n key v L) (hj : j < n) (ha : bytes a.val = key j) : Placed n key (v.set j a) (L ++ [j]) :=
  ⟨by simp [h.1], fun l hl => by
    by_cases c : l = j
    · subst c; rw [getElem!_pos _ _ (by simp [h.1, hl]), List.getElem_set_self]; simpa using ha
    · simpa [c, List.getElem!_eq_getElem?_getD, Ne.symm c] using h.2 l hl⟩
theorem Placed.pairs {k : keys.Keys} {P V : ℕ} {f : ℕ → Bytes} {v : alloc.vec.Vec (Array U8 32#usize)} (hk : Keyed k)
    (h : Placed k.terms.n.val (fun l => f (2 ^ k.me.val + 2 ^ l)) v.val (listed V)) (hV : members V = (members P).erase k.me.val) : keyList v = byPair k P f := by
  have := sizes hk.valid
  refine (map_of_get h.1 h.2).trans (List.map_congr_left fun l hl => if_congr ?_ rfl rfl)
  have := List.mem_range.1 hl
  simp only [mem_listed', hV, mem_erase, SeedEngine.Proof.mem_members, show l < 32 by omega, true_and, and_comm]
theorem moved_spec (src to' : Slice (Array U8 32#usize)) (first : Usize) (others : Slice Usize) {V : ℕ} (ho : nats others.val = listed V) (hV : V < 2 ^ n)
    (hl : first.val + others.val.length ≤ src.val.length) (hk : ∀ i < others.val.length, bytes (src.val[first.val + i]!).val = key (listed V)[i]!)
    (h0 : Placed n key to'.val []) : firm.crew.moved src first others to' ⦃ a b => a.val.take first.val = src.val.take first.val ∧ Placed n key b.val (listed V) ⦄ := by
  unfold firm.crew.moved firm.crew.moved_loop
  have ln : others.val.length = (listed V).length := by rw [← ho, nats_length]
  have := src.property
  refine index_loop _ (fun i (s : Slice (Array U8 32#usize) × Slice (Array U8 32#usize)) => s.1.val.length = src.val.length ∧ s.1.val.take first.val = src.val.take first.val ∧
    (∀ j, first.val + i ≤ j → s.1.val[j]! = src.val[j]!) ∧ Placed n key s.2.val ((listed V).take i)) _ _ _ _ (by simp) ⟨rfl, rfl, fun _ _ => rfl, h0⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨k1, k2, k3, k4⟩
    dsimp only at k1 k2 k3 k4
    have hi : i.val < others.val.length := by simpa using hi
    have eo : (others.val[i.val]!).val = (listed V)[i.val]! := by rw [nats_bang, ho]
    have lt := members_lt hV (listed_at (ln ▸ hi))
    simp only [firm.crew.moved_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at others i hi]
    step as ⟨j, hj⟩
    rw [slice_at x j (by omega), bind_tc_ok, slice_put y _ _ (by rw [k4.1, eo]; exact lt), bind_tc_ok]
    step as ⟨j', hj'⟩
    step as ⟨a, back, _, hb⟩
    step with wipe_bytes a as ⟨z⟩
    refine ⟨_, rfl, by simp [hb, k1], by rw [hb, Slice.set_val_eq, List.take_set_of_le (by omega), k2], fun q hq => ?_, ?_⟩
    · rw [← k3 q (by omega), hb, Slice.set_val_eq]; simp [List.getElem!_eq_getElem?_getD, show j'.val ≠ q by omega]
    · rw [take_next (ln ▸ hi), Slice.set_val_eq, eo]
      exact k4.set lt (by rw [k3 _ (by omega), hj, hk _ hi])
  · rintro it it' ⟨x, y⟩ e ⟨-, k2, -, k4⟩
    simp only [firm.crew.moved_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k2, by rwa [List.take_of_length_le (by simp [ln])] at k4⟩
theorem crew_new (W : Words64) (k : keys.Keys) (kid : Array U8 64#usize) (P : U32) (hm : k.me.val < 32) (hs : k.tag.digest.val = [] → Seeded k) :
    firm.crew.Crew.new k kid P ⦃ r => if Staffed k.terms P.val ∧ P.val.testBit k.me.val ∧ k.tag.digest.val = [] then
      ∃ c, r = .Ok c ∧ IsCrew k (bytes kid.val) P.val c else r = .Err .Order ⦄ := by
  unfold firm.crew.Crew.new
  have := umax W
  step with admits_spec W k.terms P as ⟨b, hb⟩
  split <;> rename_i c1
  swap
  · exact (spec_ok _).2 (by rw [if_neg fun h => c1 (hb.2 h.1)])
  step as ⟨a, ha⟩
  step as ⟨a1, h1⟩
  have bit := bit_one ha h1
  split <;> rename_i c2
  · exact (spec_ok _).2 (by rw [if_neg fun h => by simp [c2, h.2.1] at bit])
  step as ⟨e, he⟩
  split <;> rename_i c3
  swap
  · exact (spec_ok _).2 (by rw [if_neg fun h => by simp [he, h.2.2] at c3])
  have tag : k.tag.digest.val = [] := by simpa [he] using c3
  have S := hs tag
  have st := hb.1 c1
  have me : P.val.testBit k.me.val = true := by
    by_contra q
    exact c2 (UScalar.eq_of_val_eq (by rw [bit, Bool.eq_false_iff.2 q]; rfl))
  simp only [st, me, tag, and_self, if_true]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨V, hV⟩
  have hV := without_eq (U := P) hm h2 h3 hV
  step as ⟨others, ho⟩
  step with covers_spec' W k.terms P as ⟨all, hall⟩
  step with with_spec all.deref k.me hm as ⟨sets, hsets⟩
  rw [deref_val, hall] at hsets
  have few : sets.val.length ≤ 2 ^ 32 := by
    rw [← nats_length]
    refine few_items (hsets ▸ ((crewSets_sorted _ _).filter _).nodup) fun i hi => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi
    exact x.hBounds
  step with extend_spec' core.clone.CloneU32 (fun _ => rfl) (alloc.vec.Vec.new U32) sets.deref (by simp) as ⟨asked, ha'⟩
  have ha' : asked.val = sets.val := by simpa using ha'
  step with paired_spec k.me others.deref asked hm (by simpa using ho) (by simp [hV]) (by rw [ha']; omega) as ⟨ask, hask⟩
  have lo : others.val.length = (listed V.val).length := by rw [← ho, nats_length]
  have l32 := listed_le V.val
  have la : ask.val.length = sets.val.length + others.val.length := by simpa [ha', lo] using congrArg List.length hask
  step with sums_spec W k kid ask.deref S.1 (by simp; omega) as ⟨cov, hc⟩
  rw [deref_val, hask, ha'] at hc
  have lc : cov.val.length = ask.val.length := by simpa [keyList, la, lo] using congrArg List.length hc
  step with fromElem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) _ (array_clone _) k.terms.n as ⟨pairs, hp⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step with moved_spec (n := k.terms.n.val) (key := fun l => setKey k (bytes kid.val) (2 ^ k.me.val + 2 ^ l)) cov.slice pairs.slice sets.len others.deref
    (by simpa using ho) (lt_of_members V.hBounds (hV ▸ (erase_subset _ _).trans (members_range st.2.2.2.1))) (by simpa [← la] using (show _ ≤ cov.slice.val.length from lc.ge))
    (fun i hi => by
      have hi : i < others.val.length := by simpa using hi
      have := List.getElem_of_eq hc (i := sets.val.length + i) (by simp [keyList]; omega)
      rw [List.getElem_map, List.getElem_append_right (by simp), List.getElem_map] at this
      rw [vec_len_val, show cov.slice.val = cov.val from rfl, getElem!_pos cov.val _ (by omega), getElem!_pos (listed V.val) i (by omega)]
      simpa [keyList] using this)
    (by rw [show pairs.slice.val = _ from hp]; exact .zero _) as ⟨x, y, m1, m2⟩
  step as ⟨z, hz⟩
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, m2.pairs S.1 hV, hsets, ?_⟩
  have := congrArg (List.take sets.val.length) hc
  rw [List.map_append, List.take_left' (by simp), keyList, ← List.map_take] at this
  rw [keyList, hz, vec_mk_val, m1]
  exact this
theorem search_spec (s : Slice U32) (x : U32) (h : (nats s.val).Pairwise (· < ·)) : core.slice.Slice.binary_search core.cmp.OrdU32 s x ⦃ r => match r with
    | .Ok i => i.val < s.val.length ∧ s.val[i.val]! = x
    | .Err _ => x.val ∉ nats s.val ⦄ := by
  have cmp (a b : U32) : core.cmp.OrdU32.cmp a b = ok (compare a.val b.val) := rfl
  have rise (l : List U32) (h : (nats l).Pairwise (· < ·)) : core.slice.rising core.cmp.OrdU32 l = ok true := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l =>
        rw [core.slice.rising, cmp, bind_tc_ok, if_pos (compare_lt_iff_lt.2 (List.rel_of_pairwise_cons h (List.mem_cons_self ..))), ih h.of_cons]
  have seek (l : List U32) (h : (nats l).Pairwise (· < ·)) (i : ℕ) (hi : i + l.length ≤ Usize.max) : core.slice.sought core.cmp.OrdU32 x l i ⦃ r => match r with
      | .Ok j => i ≤ j.val ∧ j.val - i < l.length ∧ l[j.val - i]! = x
      | .Err _ => x.val ∉ nats l ⦄ := by
    induction l generalizing i with
    | nil => simp [core.slice.sought, nats]
    | cons a l ih =>
      rw [core.slice.sought, cmp, bind_tc_ok]
      rcases lt_trichotomy a.val x.val with c | c | c
      · rw [compare_lt_iff_lt.2 c]
        refine spec_mono (ih h.of_cons (i + 1) (by simp at hi; omega)) fun r hr => ?_
        rcases r with j | _
        · exact ⟨by omega, by simp; omega, by rw [← hr.2.2, show j.val - i = j.val - (i + 1) + 1 by omega]; simp⟩
        · simpa [nats, c.ne'] using hr
      · rw [compare_eq_iff_eq.2 c]
        refine (spec_ok _).2 ?_
        dsimp only
        rw [usize_mk_val i (by omega)]
        simp [UScalar.eq_of_val_eq c]
      · rw [compare_gt_iff_gt.2 c]
        refine (spec_ok _).2 fun m => ?_
        rcases List.mem_cons.1 m with m | m
        · exact c.ne m
        · exact c.asymm (List.rel_of_pairwise_cons h m)
  rw [core.slice.Slice.binary_search, rise _ h, bind_tc_ok, if_pos rfl]
  refine spec_mono (seek _ h 0 (by simp)) fun r hr => ?_
  cases r
  exacts [hr.2, hr]
theorem of_spec (k : keys.Keys) (kid P c) (B : U32) (S : Seeded k) (st : Staffed k.terms P) (h : IsCrew k kid P c) :
    firm.crew.Crew.of c B ⦃ r => r.map (bytes ·.val) = if InCrew k P B.val then some (setKey k kid B.val) else none ⦄ := by
  have s := sizes S.1.valid
  have me := S.1.me
  obtain ⟨n1, -, -, n4⟩ := h.names
  have rest (no : ¬ ∃ l ≠ k.me.val, P.testBit l ∧ B.val = 2 ^ k.me.val + 2 ^ l) : (do
      let r ← core.slice.Slice.binary_search core.cmp.OrdU32 c.sets.deref B
      match r with
      | .Ok i => do let a ← c.covers.index_usize i; ok (some a)
      | .Err _ => ok none) ⦃ r => r.map (bytes ·.val) = if InCrew k P B.val then some (setKey k kid B.val) else none ⦄ := by
    have iff : InCrew k P B.val ↔ B.val ∈ nats c.sets.val := by simp [InCrew, no, h.sets]
    have lc : c.covers.val.length = c.sets.val.length := by simpa [keyList] using congrArg List.length h.covers
    step with search_spec c.sets.deref B (by rw [deref_val, h.sets]; exact (crewSets_sorted _ _).filter _) as ⟨r, hr⟩
    rw [deref_val] at hr
    cases r with
    | Ok i =>
      simp only [vec_at c.covers i (by omega), bind_tc_ok, spec_ok, iff, if_pos (hr.2 ▸ List.mem_map_of_mem (f := UScalar.val) (at_mem hr.1) : B.val ∈ nats _)]
      rw [Option.map_some, ← hr.2, getElem!_pos c.covers.val _ (by omega), ← keyList_get _ _ (by omega), h.covers, getElem!_pos _ _ (by simpa using hr.1),
        List.getElem_map, nats_bang, getElem!_pos (nats c.sets.val) _ (by simpa using hr.1)]
    | Err _ => exact (spec_ok _).2 (by rw [iff, if_neg hr]; rfl)
  unfold firm.crew.Crew.of
  simp only [alloc.vec.Vec.index_slice_index, n4]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨V, hV⟩
  have hV := without_eq (U := B) (by omega) ha hb hV
  have pair {l} (hl : l ≠ k.me.val) (e : B.val = 2 ^ k.me.val + 2 ^ l) (l32 : l < 32) : members B.val = {k.me.val, l} := by
    rw [e, add_of_disjoint _ _ (by rw [Nat.and_two_pow, Nat.testBit_two_pow, decide_eq_false hl.symm]; simp), members_or, members_pow (by omega), members_pow l32]; rfl
  have sole {l} (hl : l ≠ k.me.val) (hp : P.testBit l) (e : B.val = 2 ^ k.me.val + 2 ^ l) : members V.val = {l} ∧ l < 32 := by
    have l32 : l < 32 := ((Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit hp).trans_lt st.2.2.2.1)).trans (by omega)
    exact ⟨by rw [hV, pair hl e l32, erase_insert (by simpa using hl.symm)], l32⟩
  split <;> rename_i c1
  swap
  · refine rest fun ⟨l, hl, hp, e⟩ => ?_
    obtain rfl : V = B := UScalar.eq_of_val_eq (by simpa using c1)
    have := notMem_erase k.me.val (members V.val)
    rw [← hV, pair hl e (sole hl hp e).2] at this
    simp at this
  step as ⟨w, hw⟩
  split <;> rename_i c2
  swap
  · exact rest fun ⟨l, hl, hp, e⟩ => c2 (UScalar.eq_of_val_eq (by rw [hw, (sole hl hp e).1]; rfl))
  obtain ⟨l, el⟩ := card_eq_one.1 (show #(members V.val) = 1 by rw [← hw, c2]; rfl)
  have ml := SeedEngine.Proof.mem_members.1 (el ▸ mem_singleton_self l)
  have ev : V.val = 2 ^ l := Fit.members_inj V.hBounds (Nat.pow_lt_pow_right (by decide) ml.1) (el.trans (members_pow ml.1).symm)
  simp only [Std.lift, bind_tc_ok]
  split <;> rename_i c3 <;> simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and, ev, n1, Nat.two_pow_and, show (0#u32 : U32).val = 0 from rfl] at c3
  swap
  · refine rest fun ⟨l', hl, hp, e⟩ => c3 ?_
    obtain rfl : l = l' := singleton_inj.1 (el.symm.trans (sole hl hp e).1)
    simp [hp]
  have hp : P.testBit l = true := by by_contra q; simp [Bool.eq_false_iff.2 q] at c3
  have ne : l ≠ k.me.val := (mem_erase.1 (hV ▸ el ▸ mem_singleton_self l)).1
  have lt : l < k.terms.n.val := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit hp).trans_lt st.2.2.2.1)
  have eB : B.val = 2 ^ k.me.val + 2 ^ l := by
    have hme : k.me.val ∈ members B.val := by
      by_contra q
      exact absurd (UScalar.eq_of_val_eq (Fit.members_inj V.hBounds B.hBounds (hV.trans (erase_eq_of_notMem q)))) (by simpa using c1)
    have : 2 ^ k.me.val + 2 ^ l < 2 ^ 32 := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show k.me.val ≤ 30 by omega)
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show l ≤ 30 by omega)
      omega
    refine Fit.members_inj B.hBounds this ?_
    rw [← insert_erase hme, ← hV, el, add_of_disjoint _ _ (by rw [Nat.and_two_pow, Nat.testBit_two_pow, decide_eq_false ne.symm]; simp), members_or,
      members_pow (by omega), members_pow ml.1]; rfl
  step with Draw.Tens.low_bit32 V (by rw [ev]; positivity) as ⟨u, _, u2, _⟩
  have eu : (UScalar.cast .Usize u).val = l := by rw [U32.cast_Usize_val_eq]; simpa [ev, Nat.testBit_two_pow, eq_comm] using u2
  have lp : c.pairs.val.length = k.terms.n.val := by simpa [keyList, byPair] using congrArg List.length h.pairs
  rw [vec_at c.pairs _ (by omega), bind_tc_ok, spec_ok, if_pos (.inl ⟨l, ne, hp, eB⟩), Option.map_some, eu, getElem!_pos c.pairs.val _ (by omega),
    ← keyList_get _ _ (by omega), h.pairs, eB]
  simp [byPair, lt, hp, ne]
theorem layer_spec (kid : Array U8 64#usize) (B : U32) (a : Array U8 32#usize) :
    firm.crew.layer kid B a ⦃ r => bytes r.val = layerKey (bytes kid.val) B.val (bytes a.val) ⦄ := by
  unfold firm.crew.layer
  simp only [Std.lift, bind_tc_ok]
  exact spec_mono (short_spec a "seed-engine/firm-layer" _ (by unfold Label; decide)) fun r h => by simpa [joined, parts, Array.make, u32_to_le, layerKey] using h
theorem layers_spec (W : Words64) (k : keys.Keys) (kid : Array U8 64#usize) (S : Seeded k) : firm.crew.layers k kid ⦃ r => keyList r.val =
    byPair k (2 ^ k.terms.n.val - 1) fun B => layerKey (bytes kid.val) B (setKey k (bytes kid.val) B) ⦄ := by
  unfold firm.crew.layers
  have s := sizes S.1.valid
  have me := S.1.me
  have := umax W
  step as ⟨i, hi⟩
  have ei := one_shl (by omega) hi
  have := Nat.two_pow_pos k.terms.n.val
  step as ⟨P, hP⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨V, hV⟩
  have hV := without_eq (U := P) (by omega) h2 h3 hV
  step as ⟨others, ho⟩
  step with paired_spec k.me others.deref (alloc.vec.Vec.new U32) (by omega) (by simpa using ho) (by simp [hV]) (by simp; omega) as ⟨ask, hask⟩
  have lo : others.val.length = (listed V.val).length := by rw [← ho, nats_length]
  have l32 := listed_le V.val
  replace hask : nats ask.val = (listed V.val).map fun l => 2 ^ k.me.val + 2 ^ l := by simpa [nats] using hask
  have la : ask.val.length = others.val.length := by simpa [lo] using congrArg List.length hask
  step with sums_spec W k kid ask.deref S.1 (by simp; omega) as ⟨v, hv⟩
  have lv : v.val.length = ask.val.length := by simpa [keyList] using congrArg List.length hv
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with fromElem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) _ (array_clone _) k.terms.n as ⟨out, hout⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, Std.lift,
    bind_tc_ok, uncurry_apply_pair, firm.crew.layered, firm.crew.layered_loop]
  have inn := lt_of_members V.hBounds (hV ▸ (erase_subset _ _).trans (members_range (show P.val < 2 ^ k.terms.n.val by omega)))
  refine spec_bind (each_loop _ (fun L (x : Slice (Array U8 32#usize)) => Placed k.terms.n.val
    (fun l => layerKey (bytes kid.val) (2 ^ k.me.val + 2 ^ l) (setKey k (bytes kid.val) (2 ^ k.me.val + 2 ^ l))) x.val L) (fun x : Slice (Array U8 32#usize) => Placed k.terms.n.val
    (fun l => layerKey (bytes kid.val) (2 ^ k.me.val + 2 ^ l) (setKey k (bytes kid.val) (2 ^ k.me.val + 2 ^ l))) x.val (listed V.val)) ho _ (by simp) _ (by rw [show out.slice.val = _ from hout]; exact .zero _) ?_ ?_) fun x hx => (spec_ok _).2 ?_
  · intro j it it' x L k1 k2 k3 m e hx
    have ea : (ask.val[j.val]!).val = 2 ^ k.me.val + 2 ^ (others.val[j.val]!).val := by
      rw [nats_bang, hask, getElem!_pos _ _ (by simpa using k3), List.getElem_map, k2, getElem!_pos (listed V.val) _ k3]
    have ev : bytes (v.val[j.val]!).val = setKey k (bytes kid.val) (ask.val[j.val]!).val := by
      rw [getElem!_pos v.val _ (by omega), ← keyList_get _ _ (by omega), hv, deref_val, getElem!_pos _ _ (by simp; omega), List.getElem_map, nats_bang,
        getElem!_pos (nats ask.val) _ (by simp; omega)]
    simp only [firm.crew.layered_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at ask.deref j (by simp; omega), slice_at v.deref j (by simp; omega),
      slice_at others.deref j (by simpa using k1), deref_val]
    step with layer_spec as ⟨a, ha⟩
    rw [slice_put x _ _ (by rw [hx.1]; exact members_lt inn m), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Slice.set_val_eq .. ▸ hx.set (members_lt inn m) (by rw [ha, ev, ea])⟩
  · intro it it' x e hx
    simp only [firm.crew.layered_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
  · exact Placed.pairs (v := ⟨x⟩) S.1 hx (by rw [hV, hP, ei])
theorem crewed : Crewed := fun W => ⟨crew_new W, fun c k => ⟨by
    unfold firm.crew.Crew.fits
    rw [array_eq, bind_tc_ok]
    split <;> simp_all, by
    simp [firm.crew.Crew.Insts.CoreCloneClone.clone, lift, array_clone, vecClone_eq core.clone.CloneU32 fun _ => rfl,
      vecClone_eq (core.clone.CloneArray 32#usize core.clone.CloneU8) array_clone]⟩, of_spec⟩

end Refine.SeedEngineFirm.Proof.Crew
