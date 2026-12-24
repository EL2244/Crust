import Refine.NunatakCores.Proof.Items.Parse
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort)
open Common (Bytes)

/-! # decode -/
theorem name_eq (x y : items.Name) : items.Name.Insts.CoreCmpPartialEqName.eq x y = ok (decide (x = y)) := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  simp only [items.Name.Insts.CoreCmpPartialEqName.eq, array_eq, bind_tc_ok, items.Name.mk.injEq]
  by_cases c : a = b <;> simp [c]
theorem byteAt_bytes {l : List U8} {i : ℕ} (h : i < l.length) : byteAt (bytes l) i = l[i].val := bytes_getD h

theorem decode_inner (W : Words64) (b : Slice U8) (L parts k : Usize) (named : alloc.vec.Vec items.Name) (good : Bool)
    (hL : L.val ≤ 255) (hp : parts.val ≤ 7) (hk : k.val < 64) (hb : entryAt L.val ((k.val + 1) * parts.val) ≤ b.val.length)
    (h1 : named.val.map nameId = (partsAt (bytes b.val) L.val (k.val * parts.val)).reduceOption)
    (h2 : good = true ↔ GoodParts (bytes b.val) L.val parts.val (k.val * parts.val)) :
    items.Order.decode_loop0_loop0 ⟨0#usize, parts⟩ b L parts named good k (alloc.vec.Vec.new _) ⦃ named' good' names =>
      named'.val.map nameId = (partsAt (bytes b.val) L.val ((k.val + 1) * parts.val)).reduceOption ∧
      (good' = true ↔ GoodParts (bytes b.val) L.val parts.val ((k.val + 1) * parts.val)) ∧ names.val.length = parts.val ∧
      partsAt (bytes b.val) L.val (k.val * parts.val) ++ partsOf names = partsAt (bytes b.val) L.val ((k.val + 1) * parts.val) ⦄ := by
  have hm := Put.usize_max W
  have hM : profile.MOST_ATTEMPTS.val = 64 := by simp [profile.MOST_ATTEMPTS]
  have hkp : k.val * parts.val ≤ 448 := by nlinarith
  rw [Nat.succ_mul, entryAt] at *
  unfold items.Order.decode_loop0_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec items.Name × Bool × alloc.vec.Vec (Option items.Name)) =>
    x.1.val.map nameId = (partsAt (bytes b.val) L.val (k.val * parts.val + i)).reduceOption ∧
    (x.2.1 = true ↔ GoodParts (bytes b.val) L.val parts.val (k.val * parts.val + i)) ∧ x.2.2.val.length = i ∧
    partsAt (bytes b.val) L.val (k.val * parts.val) ++ partsOf x.2.2 = partsAt (bytes b.val) L.val (k.val * parts.val + i))
    _ _ _ _ (by simp) ⟨h1, h2, rfl, by simp [partsOf]⟩ ?_ ?_
  · rintro i it it' ⟨nm, g, ns⟩ hi e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [items.Order.decode_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have at6 : i6.val = entryAt L.val (k.val * parts.val + i.val) := by rw [entryAt]; omega
    step as ⟨s, hs, ls⟩
    have s3 : 3 ≤ s.val.length := by rw [hs, List.length_drop]; omega
    step as ⟨t, ht, lt⟩
    have tget : ∀ j (hj : j < t.val.length), t.val[j].val = byteAt (bytes b.val) (entryAt L.val (k.val * parts.val + i.val) + j) := by
      intro j hj
      have : j < 3 := by simpa [lt] using hj
      rw [byteAt_bytes (by omega)]
      simp [ht, hs, at6, List.slice]
    step as ⟨i7, e7⟩
    step as ⟨n, en⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    have b10 := i10.hBounds
    have b8 := i8.hBounds
    have v11 : i11.val = i10.val := by rw [e11]; simp
    have v9 : i9.val = i8.val := by rw [e9]; simp
    simp only [UScalarTy.numBits] at b10 b8
    step as ⟨i12, e12⟩
    step as ⟨index, ei⟩
    have vn : n.val = byteAt (bytes b.val) (entryAt L.val (k.val * parts.val + i.val)) := by
      rw [en, U8.cast_Usize_val_eq, e7, tget]; rfl
    have vi : index.val = indexAt (bytes b.val) L.val (k.val * parts.val + i.val) := by
      rw [ei, e12, v9, v11, e8, e10, tget, tget, indexAt]
    have test : (if n ≤ L then (do let i13 ← profile.MOST_ATTEMPTS * parts; ok (decide (index < i13))) else ok false : Result Bool)
        ⦃ r => (r = true ↔ n.val ≤ L.val ∧ index.val < 64 * parts.val) ⦄ := by
      split
      · rename_i c
        step as ⟨i13, e13⟩
        simp only [nums] at c ⊢
        simp [c, e13, hM]
      · rename_i c
        simp only [nums] at c
        simp [c]
    step with test as ⟨b1, t1⟩
    rw [vn, vi] at t1
    have lnm : nm.val.length ≤ 512 := by
      have := congrArg List.length g1
      have h := List.reduceOption_length_le (partsAt (bytes b.val) L.val (k.val * parts.val + i.val))
      simp only [List.length_map, partsAt, List.length_range] at this h
      omega
    have fresh (c : n.val = 0 ∨ L.val < n.val) (z : alloc.vec.Vec (Option items.Name)) (hz : z.val = ns.val ++ [none]) :
        nm.val.map nameId = (partsAt (bytes b.val) L.val (k.val * parts.val + (i.val + 1))).reduceOption ∧
        ((g && b1) = true ↔ GoodParts (bytes b.val) L.val parts.val (k.val * parts.val + (i.val + 1))) ∧ z.val.length = i.val + 1 ∧
        partsAt (bytes b.val) L.val (k.val * parts.val) ++ partsOf z = partsAt (bytes b.val) L.val (k.val * parts.val + (i.val + 1)) := by
      have p0 : partAt (bytes b.val) L.val (k.val * parts.val + i.val) = none := by rw [partAt, ← vn, if_pos c]
      rw [← Nat.add_assoc, good_succ, partsAt_succ, p0, ← g2, ← t1, List.reduceOption_append, ← g1, ← g4]
      simp [partsOf, hz, g3]
    split
    · rename_i c
      step as ⟨z, hz⟩
      exact ⟨_, rfl, fresh (.inl (by rw [c]; rfl)) z hz⟩
    · rename_i c
      split
      · rename_i c'
        step as ⟨z, hz⟩
        exact ⟨_, rfl, fresh (.inr (by simpa [nums] using c')) z hz⟩
      · rename_i c'
        simp only [nums] at c c'
        step as ⟨s1, back, hs1, hback⟩
        step as ⟨i13, e13⟩
        step as ⟨i14, e14⟩
        step as ⟨i15, e15⟩
        step as ⟨s2, hs2, ls2⟩
        have s64 : 64 ≤ s2.val.length := by rw [hs2, List.length_drop]; omega
        step as ⟨s3, hs3, ls3⟩
        have l1 : s1.val.length = 64 := by rw [hs1]; simp
        step as ⟨s4, hs4⟩
        have hbk : bytes (back s4).val = batchAt (bytes b.val) n.val := by
          rw [hback, batchAt, ← bytes_drop, ← bytes_take, show 6 + 64 * (n.val - 1) = i15.val by omega]
          have : 64 ≤ b.val.length - i15.val := by rwa [hs2, List.length_drop] at s64
          simp [Array.from_slice, hs4, hs3, hs2, List.slice, this]
        simp only [contains_eq items.Name.Insts.CoreCmpPartialEqName name_eq, bind_tc_ok, deref_val]
        step as ⟨nm', hnm⟩
        step as ⟨z, hz⟩
        have p0 : partAt (bytes b.val) L.val (k.val * parts.val + i.val) = some (nameId ⟨back s4, index⟩) := by
          rw [partAt, ← vn, if_neg (by omega), nameId, hbk, vi]
        refine ⟨_, rfl, ?_⟩
        dsimp only
        rw [← Nat.add_assoc, good_succ, partsAt_succ, p0, ← g2, ← t1, List.reduceOption_append, ← g1, ← g4]
        simp [partsOf, hz, hnm, g3, nameId_inj.eq_iff, and_assoc]
        exact fun _ _ => ⟨fun h x hx e => h (e ▸ hx), fun h hx => h _ hx rfl⟩
  · rintro it it' ⟨nm, g, ns⟩ e h
    simp only [items.Order.decode_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem decode_outer (W : Words64) (b : Slice U8) (L parts count : Usize) (hL : L.val ≤ 255) (hp : parts.val ≤ 7) (hc : count.val ≤ 64)
    (hb : entryAt L.val (count.val * parts.val) ≤ b.val.length) :
    items.Order.decode_loop0 ⟨0#usize, count⟩ b L parts (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) true ⦃ v good =>
      v.val.length = count.val ∧ (∀ a ∈ v.val.map partsOf, a.length = parts.val) ∧
      (v.val.map partsOf).flatten = partsAt (bytes b.val) L.val (count.val * parts.val) ∧
      (good = true ↔ GoodParts (bytes b.val) L.val parts.val (count.val * parts.val)) ⦄ := by
  have hm := Put.usize_max W
  unfold items.Order.decode_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)) × alloc.vec.Vec items.Name × Bool) =>
    x.1.val.length = k ∧ (∀ a ∈ x.1.val.map partsOf, a.length = parts.val) ∧
    (x.1.val.map partsOf).flatten = partsAt (bytes b.val) L.val (k * parts.val) ∧
    x.2.1.val.map nameId = (partsAt (bytes b.val) L.val (k * parts.val)).reduceOption ∧
    (x.2.2 = true ↔ GoodParts (bytes b.val) L.val parts.val (k * parts.val))) _ _ _ _ (by simp) (by simp [partsAt, GoodParts]) ?_ ?_
  · rintro k it it' ⟨v, nm, g⟩ hk e ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    simp only [items.Order.decode_loop0.body, e, bind_tc_ok]
    have : (k.val + 1) * parts.val ≤ count.val * parts.val := Nat.mul_le_mul_right _ hk
    step with decode_inner W b L parts k nm g hL hp (by omega) (by rw [entryAt] at *; omega) g4 g5 as ⟨nm', g', ns, f1, f2, f3, f4⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, g1], ?_, ?_, f1, f2⟩
    · intro a ha
      simp only [hv, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at ha
      exact ha.elim (g2 a) fun e' => by rw [e', List.length_map, f3]
    · simp only [hv, List.map_append, List.flatten_append, g3, ← f4]
      simp
  · rintro it it' ⟨v, nm, g⟩ e ⟨g1, g2, g3, -, g5⟩
    simp only [items.Order.decode_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3, g5⟩

theorem admits_of_small (p : profile.Profile) (hn : p.n.val ≤ 31) (S A : U32) :
    profile.Profile.admits p S A ⦃ r => (r = true ↔ Approve p S.val A.val) ⦄ := by
  unfold profile.Profile.admits Approve
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have v1 : i1.val = (members A.val).card := by rw [hi1, ← hi]; simp
  split
  · rename_i c
    step as ⟨i2, hi2⟩
    have c0 : (members A.val).card = p.approvers.val := by rw [← v1, c]
    split
    · rename_i c'
      step as ⟨i3, hi3⟩
      have : Disjoint (members A.val) (members S.val) := (Naming.members_disjoint A S).2 (by rw [← hi2, c']; rfl)
      simp only [c0, this, true_and, decide_eq_true_eq, nums, hi3, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_zero_iff_lt (by positivity)
    · rename_i c'
      have : ¬ Disjoint (members A.val) (members S.val) := fun h => c' (by
        have := (Naming.members_disjoint A S).1 h
        rw [← hi2] at this; exact UScalar.eq_of_val_eq this)
      simp [this]
  · rename_i c
    have : (members A.val).card ≠ p.approvers.val := fun h => c (UScalar.eq_of_val_eq (v1.trans h))
    simp [this]

theorem four_at (b : Slice U8) (i : ℕ) (h : i + 4 ≤ b.val.length) (x0 x1 x2 x3 : U8) (h0 : x0 = b.val[i]) (h1 : x1 = b.val[i + 1])
    (h2 : x2 = b.val[i + 2]) (h3 : x3 = b.val[i + 3]) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3])).val = number (((bytes b.val).drop i).take 4) := by
  rw [u32_from_le, ← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), h0, h1, h2, h3]
  rfl

theorem orderOf_error {p : profile.Profile} (hs : p.stages.val ≤ 6) {b : Bytes} (h : ∀ o, ¬ BodyRead p o b ∨ ¬ Ordered p o ∨ body o ≠ b) :
    orderOf p b = .error (if Foreign p b then .Order else .Malformed) :=
  dif_neg fun ⟨o, h1, h2⟩ => by
    rcases h o with c | c | c
    exacts [c (h2 ▸ read_body hs h1), c h1, c h2]
theorem orderOf_ok {p : profile.Profile} (hs : p.stages.val ≤ 6) {o : items.Order} (h : Ordered p o) : orderOf p (body o) = .ok o := by
  have e : ∃ o', Ordered p o' ∧ body o' = body o := ⟨o, h, rfl⟩
  rw [orderOf, dif_pos e, body_inj hs e.choose_spec.1 h e.choose_spec.2]
theorem foreign_iff (p : profile.Profile) (b : Bytes) : Foreign p b ↔ 1 ≤ byteAt b 4 ∧ byteAt b 4 ≤ 64 ∧
    b.length = entryAt (byteAt b 5) (byteAt b 4 * (1 + p.stages.val)) + (if p.approvers.val = 0 then 0 else 4) ∧
    ¬ Approve p (number (b.take 4)) (number (b.drop (entryAt (byteAt b 5) (byteAt b 4 * (1 + p.stages.val))))) := by
  simp only [Foreign, entryAt, byteAt, Nat.mul_assoc]
theorem orderOf_size {p : profile.Profile} (hs : p.stages.val ≤ 6) {b : Bytes} (h : ¬ (1 ≤ byteAt b 4 ∧ byteAt b 4 ≤ 64 ∧
    b.length = entryAt (byteAt b 5) (byteAt b 4 * (1 + p.stages.val)) + if p.approvers.val = 0 then 0 else 4)) :
    orderOf p b = .error .Malformed := by
  rw [orderOf_error hs fun o => ?_, if_neg fun f => h (by rw [foreign_iff] at f; exact ⟨f.1, f.2.1, f.2.2.1⟩)]
  by_contra c
  push Not at c
  exact h ⟨c.1.count ▸ c.2.1.count.1, c.1.count ▸ c.2.1.count.2, c.1.length⟩

@[step] theorem order_decode_spec (W : Words64) (p : profile.Profile) (hs : p.stages.val ≤ 6) (hn : p.n.val ≤ 31) (b : Slice U8) :
    items.Order.decode p b ⦃ r => Matches Eq r (orderOf p (bytes b.val)) ⦄ := by
  have hm := Put.usize_max W
  have hM : profile.MOST_ATTEMPTS.val = 64 := by simp [profile.MOST_ATTEMPTS]
  unfold items.Order.decode
  dsimp only
  split
  · rename_i c
    simp only [nums] at c
    rw [orderOf_size hs (by simp only [bytes_length, entryAt]; omega)]
    exact (spec_ok _).2 rfl
  rename_i c
  simp only [nums] at c
  step as ⟨i1, e1⟩
  step as ⟨count, ec⟩
  step as ⟨i2, e2⟩
  step as ⟨L, eL⟩
  have vc : count.val = byteAt (bytes b.val) 4 := by rw [ec, U8.cast_Usize_val_eq, e1, byteAt_bytes]
  have vL : L.val = byteAt (bytes b.val) 5 := by rw [eL, U8.cast_Usize_val_eq, e2, byteAt_bytes]
  have bc : count.val < 256 := vc ▸ Fin.isLt _
  have bL : L.val < 256 := vL ▸ Fin.isLt _
  step as ⟨parts, ep⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have hcp : count.val * parts.val ≤ 256 * 7 := Nat.mul_le_mul (by omega) (by omega)
  have h5 : i5.val * parts.val = 3 * (count.val * parts.val) := by rw [e5, Nat.mul_assoc]
  step as ⟨i6, e6⟩
  step as ⟨last, el⟩
  have vl : last.val = entryAt L.val (count.val * parts.val) := by rw [entryAt]; omega
  have size := orderOf_size hs (b := bytes b.val)
  rw [← vc, ← vL, ← ep, ← vl, bytes_length] at size
  split
  · rename_i c0
    simp only [nums] at c0
    rw [size (by omega)]
    exact (spec_ok _).2 rfl
  rename_i c0
  split
  · rename_i c1
    simp only [nums] at c1
    rw [size (by omega)]
    exact (spec_ok _).2 rfl
  rename_i c1
  simp only [nums] at c0 c1
  step as ⟨i8, e8⟩
  have v8 : i8.val = if p.approvers.val = 0 then 0 else 1 := by
    rw [e8]; by_cases z : p.approvers.val = 0 <;> simp [z, Nat.pos_iff_ne_zero]
  have : i8.val ≤ 1 := by rw [v8]; split <;> omega
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have v10 : i10.val = last.val + if p.approvers.val = 0 then 0 else 4 := by rw [e10, e9, v8]; split <;> rfl
  split
  · rename_i c2
    simp only [nums] at c2
    rw [size (by omega)]
    exact (spec_ok _).2 rfl
  rename_i c2
  simp only [nums, not_not] at c2
  step as ⟨x0, f0⟩
  step as ⟨x1, f1⟩
  step as ⟨x2, f2⟩
  step as ⟨x3, f3⟩
  simp only [lift, bind_tc_ok]
  have vS := four_at b 0 (by omega) x0 x1 x2 x3 f0 f1 f2 f3
  generalize core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3]) = S at vS ⊢
  rw [List.drop_zero] at vS
  have app : (if p.approvers > 0#usize then (do
        let i15 ← Slice.index_usize b last
        let i16 ← last + 1#usize
        let i17 ← Slice.index_usize b i16
        let i18 ← last + 2#usize
        let i19 ← Slice.index_usize b i18
        let i20 ← last + 3#usize
        let i21 ← Slice.index_usize b i20
        ok (core.num.U32.from_le_bytes (Array.make 4#usize [i15, i17, i19, i21]))) else ok 0#u32 : Result U32)
      ⦃ r => r.val = number ((bytes b.val).drop last.val) ⦄ := by
    split
    · rename_i z
      simp only [nums] at z
      rw [if_neg (by omega)] at v10
      step as ⟨y0, g0⟩
      step as ⟨j1, k1⟩
      step as ⟨y1, g1⟩
      step as ⟨j2, k2⟩
      step as ⟨y2, g2⟩
      step as ⟨j3, k3⟩
      step as ⟨y3, g3⟩
      rw [four_at b last.val (by omega) y0 y1 y2 y3 g0 (by simp [g1, k1]) (by simp [g2, k2]) (by simp [g3, k3]),
        List.take_of_length_le (by simp; omega)]
    · rename_i z
      simp only [nums] at z
      rw [if_pos (by omega)] at v10
      rw [List.drop_of_length_le (by simp; omega)]
      exact (spec_ok _).2 rfl
  step with app as ⟨A, vA⟩
  step with admits_of_small p hn S A as ⟨adm, hadm⟩
  have frn := foreign_iff p (bytes b.val)
  rw [← vc, ← vL, ← ep, ← vl, bytes_length, ← vS, ← vA] at frn
  have same : ∀ o, BodyRead p o (bytes b.val) → o.signers.val = S.val ∧ o.approvers.val = A.val ∧ (named o).length = count.val ∧
      (named o).flatten = partsAt (bytes b.val) L.val (count.val * parts.val) ∧ GoodParts (bytes b.val) L.val parts.val (count.val * parts.val) := by
    intro o r
    obtain ⟨r1, -, -, r4, r5, r6, r7⟩ := r
    rw [← vc, ← vL, ← ep] at r5 r6 r7
    exact ⟨by rw [← r4, vS], by rw [← r5, vA, vl], by rw [← r1, vc], r6.symm, r7⟩
  split
  swap
  · rename_i z
    rw [hadm] at z
    rw [orderOf_error hs fun o => ?_, if_pos (frn.2 ⟨by omega, by omega, by omega, z⟩)]
    · exact (spec_ok _).2 rfl
    · by_contra c
      push Not at c
      obtain ⟨s1, s2, -⟩ := same o c.1
      exact z (s1 ▸ s2 ▸ c.2.1.approvers)
  rename_i z
  rw [hadm] at z
  step with decode_outer W b L parts count (by omega) (by omega) (by omega) (by split at v10 <;> omega) as ⟨v, good, d1, d2, d3, d4⟩
  have bad (h : ¬ (good = true ∧ body ⟨S, A, v⟩ = bytes b.val)) : orderOf p (bytes b.val) = .error .Malformed := by
    rw [orderOf_error hs fun o => ?_, if_neg fun f => (frn.1 f).2.2.2 z]
    by_contra c
    push Not at c
    obtain ⟨s1, s2, s3, s4, s5⟩ := same o c.1
    have : o = ⟨S, A, v⟩ := named_inj s1 s2 (flatten_inj _ _ _ c.2.1.parts (by rw [← ep]; exact d2)
      (by rw [s3, ← d1]; simp [named]) (s4.trans d3.symm))
    exact h ⟨d4.2 s5, this ▸ c.2.2⟩
  split
  swap
  · rename_i g
    rw [bad fun h => g h.1]
    exact (spec_ok _).2 rfl
  rename_i g
  have hn' : named ⟨S, A, v⟩ = v.val.map partsOf := rfl
  have hcar : carried ⟨S, A, v⟩ = (partsAt (bytes b.val) L.val (count.val * parts.val)).reduceOption := by rw [carried, hn', d3]
  have few : (batchesOf ⟨S, A, v⟩).length ≤ 255 := by
    have := batches_read (bytes b.val) L.val (count.val * parts.val)
    rw [batchesOf, hcar]
    exact this.trans (by omega)
  step with order_encode_spec W ⟨S, A, v⟩ (by simp [hn', d1]; omega) (fun a ha => by rw [d2 a ha]; omega) few as ⟨w, hw⟩
  have eqs : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 w b = ok (decide (w.val = b.val)) := by
    unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
    split
    · exact core.cmp.listEq_lawful _ (fun x y => by simp) _ _
    · rename_i hl
      rw [decide_eq_false fun e => hl (by rw [e])]
  simp only [eqs, bind_tc_ok]
  split
  · rename_i t
    have hb : body ⟨S, A, v⟩ = bytes b.val := by rw [← hw, of_decide_eq_true t]
    have ord : Ordered p ⟨S, A, v⟩ := by
      refine ⟨by simp [hn', d1]; omega, fun a ha => by rw [d2 a ha, ep], fun x hx => ?_, hcar ▸ (d4.1 g).2, few, z⟩
      obtain ⟨j, hj, e⟩ := List.mem_map.1 (List.reduceOption_mem_iff.1 (hcar ▸ hx))
      have := ((d4.1 g).1 j (List.mem_range.1 hj)).2
      unfold partAt at e
      split at e
      · cases e
      · cases e; rw [← ep]; exact this
    rw [← hb, orderOf_ok hs ord]
    exact (spec_ok _).2 rfl
  · rename_i t
    rw [bad fun h => t (decide_eq_true (bytes_injective (hw.trans h.2)))]
    exact (spec_ok _).2 rfl

end Refine.NunatakCores
