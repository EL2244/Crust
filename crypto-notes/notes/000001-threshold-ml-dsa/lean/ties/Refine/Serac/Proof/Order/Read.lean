import Refine.Serac.Proof.Order.Parse
/-! # The reader of orders -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile)
open Common (Bytes)
open Refine.NunatakCores (Ident firsts partBytes Dg batchesIn batchesIn_length firsts_concat mem_firsts nodup_firsts digest_inj flatten_take_length digests_loop
  le_two partBytes_length parts_length le_one_cast byteAt byteAt_drop byteAt_bytes le_one_eq le_two_eq flatten_length flatten_inj drop_flatten four_at)
open seed_engine (Abort)

theorem name_eq (x y : order.Name) : order.Name.Insts.CoreCmpPartialEqName.eq x y = ok (decide (x = y)) := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  simp only [order.Name.Insts.CoreCmpPartialEqName.eq, array_eq, bind_tc_ok, order.Name.mk.injEq]
  by_cases c : a = b <;> simp [c]
@[step] theorem nameEq_spec (a b : order.Name) : order.Name.Insts.CoreCmpPartialEqName.eq a b ⦃ r => (r = true ↔ nameId a = nameId b) ⦄ := by
  simp [name_eq, nameId_inj.eq_iff]

theorem attempts_inner (W : Words64) (b : Slice U8) (L parts k : Usize) (named : alloc.vec.Vec order.Name) (good : Bool)
    (hL : L.val ≤ 255) (hp : parts.val ≤ 4) (hk : k.val < 128) (hb : entryAt L.val ((k.val + 1) * parts.val) ≤ b.val.length)
    (h1 : named.val.map nameId = (partsAt (bytes b.val) L.val (k.val * parts.val)).reduceOption)
    (h2 : good = true ↔ GoodParts (bytes b.val) L.val parts.val (k.val * parts.val)) :
    order.attempts_loop0_loop0 ⟨0#usize, parts⟩ parts b L named good k (alloc.vec.Vec.new _) ⦃ named' good' names =>
      named'.val.map nameId = (partsAt (bytes b.val) L.val ((k.val + 1) * parts.val)).reduceOption ∧
      (good' = true ↔ GoodParts (bytes b.val) L.val parts.val ((k.val + 1) * parts.val)) ∧ names.val.length = parts.val ∧
      partsAt (bytes b.val) L.val (k.val * parts.val) ++ rowOf names = partsAt (bytes b.val) L.val ((k.val + 1) * parts.val) ⦄ := by
  have hm := Put.usize_max W
  have hkp : k.val * parts.val ≤ 512 := by nlinarith
  rw [Nat.succ_mul, entryAt] at *
  unfold order.attempts_loop0_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec order.Name × Bool × alloc.vec.Vec (Option order.Name)) =>
    x.1.val.map nameId = (partsAt (bytes b.val) L.val (k.val * parts.val + i)).reduceOption ∧
    (x.2.1 = true ↔ GoodParts (bytes b.val) L.val parts.val (k.val * parts.val + i)) ∧ x.2.2.val.length = i ∧
    partsAt (bytes b.val) L.val (k.val * parts.val) ++ rowOf x.2.2 = partsAt (bytes b.val) L.val (k.val * parts.val + i))
    _ _ _ _ (by simp) ⟨h1, h2, rfl, by simp [rowOf]⟩ ?_ ?_
  · rintro i it it' ⟨nm, g, ns⟩ hi e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [order.attempts_loop0_loop0.body, e, bind_tc_ok]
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
    have test : (if n ≤ L then (do let i13 ← n + i; ok (decide (i13 > 0#usize))) else ok false : Result Bool)
        ⦃ r => (r = true ↔ n.val ≤ L.val ∧ 0 < n.val + (k.val * parts.val + i.val) % parts.val) ⦄ := by
      rw [Nat.mul_add_mod_of_lt hi]
      split
      · rename_i c
        simp only [nums] at c
        step as ⟨i13, e13⟩
        simp only [nums, decide_eq_true_eq, e13, c, true_and]
      · rename_i c
        simp only [nums] at c
        simp [c]
    step with test as ⟨b1, t1⟩
    rw [vn] at t1
    have lnm : nm.val.length ≤ 516 := by
      have := congrArg List.length g1
      have h := List.reduceOption_length_le (partsAt (bytes b.val) L.val (k.val * parts.val + i.val))
      simp only [List.length_map, partsAt, List.length_range] at this h
      omega
    have fresh (c : n.val = 0 ∨ L.val < n.val) (z : alloc.vec.Vec (Option order.Name)) (hz : z.val = ns.val ++ [none]) :
        nm.val.map nameId = (partsAt (bytes b.val) L.val (k.val * parts.val + (i.val + 1))).reduceOption ∧
        ((g && b1) = true ↔ GoodParts (bytes b.val) L.val parts.val (k.val * parts.val + (i.val + 1))) ∧ z.val.length = i.val + 1 ∧
        partsAt (bytes b.val) L.val (k.val * parts.val) ++ rowOf z = partsAt (bytes b.val) L.val (k.val * parts.val + (i.val + 1)) := by
      have p0 : partAt (bytes b.val) L.val (k.val * parts.val + i.val) = none := by rw [partAt, ← vn, if_pos c]
      rw [← Nat.add_assoc, good_succ, partsAt_succ, p0, ← g2, ← t1, List.reduceOption_append, ← g1, ← g4]
      simp [rowOf, hz, g3]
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
          rw [hback, batchAt, ← bytes_drop, ← bytes_take, show 1 + 64 * (n.val - 1) = i15.val by omega]
          have : 64 ≤ b.val.length - i15.val := by rwa [hs2, List.length_drop] at s64
          simp [Array.from_slice, hs4, hs3, hs2, List.slice, this]
        simp only [contains_eq order.Name.Insts.CoreCmpPartialEqName name_eq, bind_tc_ok, deref_val]
        step as ⟨nm', hnm⟩
        step as ⟨z, hz⟩
        have p0 : partAt (bytes b.val) L.val (k.val * parts.val + i.val) = some (nameId ⟨back s4, index⟩) := by
          rw [partAt, ← vn, if_neg (by omega), nameId, hbk, vi]
        refine ⟨_, rfl, ?_⟩
        dsimp only
        rw [← Nat.add_assoc, good_succ, partsAt_succ, p0, ← g2, ← t1, List.reduceOption_append, ← g1, ← g4]
        simp [rowOf, hz, hnm, g3, nameId_inj.eq_iff, and_assoc]
        exact fun _ _ => ⟨fun h x hx e => h (e ▸ hx), fun h hx => h _ hx rfl⟩
  · rintro it it' ⟨nm, g, ns⟩ e h
    simp only [order.attempts_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem attempts_outer (W : Words64) (b : Slice U8) (L parts count : Usize) (hL : L.val ≤ 255) (hp : parts.val ≤ 4) (hc : count.val ≤ 128)
    (hb : entryAt L.val (count.val * parts.val) ≤ b.val.length) :
    order.attempts_loop0 ⟨0#usize, count⟩ parts b L (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) true ⦃ v good =>
      v.val.length = count.val ∧ (∀ a ∈ partsOf v.val, a.length = parts.val) ∧
      (partsOf v.val).flatten = partsAt (bytes b.val) L.val (count.val * parts.val) ∧
      (good = true ↔ GoodParts (bytes b.val) L.val parts.val (count.val * parts.val)) ⦄ := by
  have hm := Put.usize_max W
  unfold order.attempts_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec (Option order.Name)) × alloc.vec.Vec order.Name × Bool) =>
    x.1.val.length = k ∧ (∀ a ∈ partsOf x.1.val, a.length = parts.val) ∧
    (partsOf x.1.val).flatten = partsAt (bytes b.val) L.val (k * parts.val) ∧
    x.2.1.val.map nameId = (partsAt (bytes b.val) L.val (k * parts.val)).reduceOption ∧
    (x.2.2 = true ↔ GoodParts (bytes b.val) L.val parts.val (k * parts.val))) _ _ _ _ (by simp) (by simp [partsAt, partsOf, GoodParts]) ?_ ?_
  · rintro k it it' ⟨v, nm, g⟩ hk e ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    simp only [order.attempts_loop0.body, e, bind_tc_ok]
    have : (k.val + 1) * parts.val ≤ count.val * parts.val := Nat.mul_le_mul_right _ hk
    step with attempts_inner W b L parts k nm g hL hp (by omega) (by rw [entryAt] at *; omega) g4 g5 as ⟨nm', g', ns, f1, f2, f3, f4⟩
    step as ⟨v', hv⟩
    rw [partsOf_eq] at g2 g3
    refine ⟨_, rfl, by simp [hv, g1], ?_, ?_, f1, f2⟩
    · intro a ha
      simp only [partsOf_eq, hv, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at ha
      exact ha.elim (g2 a) fun e' => by rw [e', List.length_map, f3]
    · simp only [partsOf_eq, hv, List.map_append, List.flatten_append, g3, ← f4]
      simp
  · rintro it it' ⟨v, nm, g⟩ e ⟨g1, g2, g3, -, g5⟩
    simp only [order.attempts_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3, g5⟩

theorem attempts_spec (W : Words64) (count parts : Usize) (b : Slice U8) (hp : parts.val ≤ 4) : order.attempts count parts b ⦃ r =>
    let t := bytes b.val; let n := count.val * parts.val
    match r with
    | .Ok v => count.val ≤ 128 ∧ v.val.length = count.val ∧ (∀ a ∈ partsOf v.val, a.length = parts.val) ∧
        (partsOf v.val).flatten = partsAt t (byteAt t 0) n ∧ GoodParts t (byteAt t 0) parts.val n
    | .Err e => e = .Malformed ∧ ¬ (count.val ≤ 128 ∧ t.length = entryAt (byteAt t 0) n ∧ GoodParts t (byteAt t 0) parts.val n) ⦄ := by
  have hm := Put.usize_max W
  have hM : profile.MOST_ATTEMPTS.val = 128 := by simp [profile.MOST_ATTEMPTS]
  unfold order.attempts
  step as ⟨b1, e1⟩
  split
  · rename_i c
    have : b.val.length = 0 := by simpa [c] using e1
    exact (spec_ok _).2 ⟨rfl, fun h => by have := h.2.1; simp only [bytes_length, entryAt] at this; omega⟩
  rename_i c
  have c : 0 < b.val.length := Nat.pos_of_ne_zero (by simpa [c] using e1)
  split
  · rename_i c1
    simp only [nums] at c1
    exact (spec_ok _).2 ⟨rfl, fun h => by omega⟩
  rename_i c1
  simp only [nums] at c1
  step as ⟨i1, f1⟩
  step as ⟨i2, f2⟩
  have v2 : i2.val = byteAt (bytes b.val) 0 := by rw [f2, U8.cast_Usize_val_eq, f1, byteAt_bytes]
  have b2 : i2.val < 256 := v2 ▸ Fin.isLt _
  step as ⟨i3, f3⟩
  step as ⟨i4, f4⟩
  step as ⟨i5, f5⟩
  have hcp : count.val * parts.val ≤ 128 * 4 := Nat.mul_le_mul (by omega) hp
  have h5 : i5.val * parts.val = 3 * (count.val * parts.val) := by rw [f5, Nat.mul_assoc]
  step as ⟨i6, f6⟩
  step as ⟨i7, f7⟩
  have v7 : i7.val = entryAt (byteAt (bytes b.val) 0) (count.val * parts.val) := by rw [entryAt]; omega
  split
  · rename_i c2
    simp only [nums] at c2
    exact (spec_ok _).2 ⟨rfl, fun h => c2 (by rw [v7, ← h.2.1, bytes_length])⟩
  rename_i c2
  simp only [nums, not_not] at c2
  step as ⟨i8, f8⟩
  step as ⟨L, fL⟩
  have vL : L.val = byteAt (bytes b.val) 0 := by rw [fL, U8.cast_Usize_val_eq, f8, byteAt_bytes]
  step with attempts_outer W b L parts count (by omega) hp (by omega) (by rw [vL]; omega) as ⟨v, good, d1, d2, d3, d4⟩
  rw [vL] at d3 d4
  split
  · rename_i g
    exact (spec_ok _).2 ⟨by omega, d1, d2, d3, d4.1 g⟩
  · rename_i g
    exact (spec_ok _).2 ⟨rfl, fun h => g (d4.2 h.2.2)⟩

theorem digest_of_spec (b : Slice U8) : order.digest_of b ⦃ r => ∀ x : Option Dg, x.elim [] (bytes ·.val) = bytes b.val → x = r ⦄ := by
  unfold order.digest_of
  dsimp only
  split
  · rename_i c
    simp only [nums] at c
    refine (spec_ok _).2 fun x e => ?_
    cases x with
    | none => rfl
    | some x => exact absurd (by simpa using (congrArg List.length e).symm) c
  · rename_i c
    simp only [nums, not_not] at c
    step as ⟨s, back, hs, hback⟩
    have l1 : s.val.length = 64 := by rw [hs]; simp
    step as ⟨s1, hs1⟩
    intro x e
    refine pool_inj (e.trans ?_)
    simp [hback, Array.from_slice, hs1, c]

theorem orderOf_ok' {p : Profile} (hs : stages p ≤ 3) {o : order.Order} (h : Ordered p o) : orderOf p (body o) = .ok o := by
  have e : ∃ o', Ordered p o' ∧ body o' = body o := ⟨o, h, rfl⟩
  rw [orderOf, dif_pos e, body_inj hs e.choose_spec.1 h e.choose_spec.2]
theorem refused {p : Profile} {b : Bytes} (h : ∀ o, Ordered p o → body o ≠ b) : Matches Eq (.Err .Malformed) (orderOf p b) := by
  rw [orderOf, dif_neg fun ⟨o, h1, h2⟩ => h o h1 h2]; rfl

/-- The last test of decode, on the one order o that these bytes can hold. -/
theorem last_test (W : Words64) {p : Profile} (hs : stages p ≤ 3) (b : Slice U8) (o : order.Order) (count : Usize) (hb : 0 < b.val.length)
    (hk : b.val[0].val = kindOf o.task) (hc : count.val = countOf o.task) (h1 : (named o).length < 2 ^ 16) (h2 : ∀ a ∈ named o, a.length < 2 ^ 16)
    (h3 : (batchesOf o).length ≤ 255) (fits : 1 ≤ countOf o.task ∧ countOf o.task ≤ [128, 128, 1024][kindOf o.task]! → Ordered p o)
    (one : ∀ o', Ordered p o' → body o' = bytes b.val → o' = o) :
    (do let good : Bool ← if count > 0#usize then (do
            let i12 ← Slice.index_usize b 0#usize
            let i13 ← lift (UScalar.cast .Usize i12)
            let i14 ← Array.index_usize (Array.make 3#usize [profile.MOST_ATTEMPTS, nonces.MOST, kits.MOST]) i13
            if count <= i14 then (do
              let v ← order.Order.encode o
              alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 v b)
            else ok false) else ok false
        if good then ok (core.result.Result.Ok o) else ok (core.result.Result.Err seed_engine.Abort.Malformed) : Result (core.result.Result _ _))
      ⦃ r => Matches Eq r (orderOf p (bytes b.val)) ⦄ := by
  have bad (h : ¬ (1 ≤ countOf o.task ∧ countOf o.task ≤ [128, 128, 1024][kindOf o.task]! ∧ body o = bytes b.val)) :
      Matches Eq (.Err .Malformed) (orderOf p (bytes b.val)) := refused fun o' h' e => by
    obtain rfl := one o' h' e
    exact h ⟨h'.count.1, h'.count.2, e⟩
  split
  swap
  · rename_i c
    simp only [nums] at c
    rw [bind_tc_ok, if_neg Bool.false_ne_true]
    exact (spec_ok _).2 (bad (by omega))
  rename_i c
  simp only [nums] at c
  simp only [bind_assoc]
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  have vj : j.val = kindOf o.task := by rw [ej, U8.cast_Usize_val_eq, ei, hk]
  have := kind_le o.task
  step as ⟨m, em⟩
  have vm : m.val = [128, 128, 1024][kindOf o.task]! := by
    rw [em, ← vj]
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases this with e | e | e <;> simp [e, Array.make, profile.MOST_ATTEMPTS, nonces.MOST, kits.MOST]
  split
  swap
  · rename_i c'
    simp only [nums] at c'
    rw [bind_tc_ok, if_neg Bool.false_ne_true]
    exact (spec_ok _).2 (bad (by omega))
  rename_i c'
  simp only [nums] at c'
  simp only [bind_assoc]
  step with order_encode_spec W o h1 h2 h3 as ⟨w, hw⟩
  have eqs : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 w b = ok (decide (w.val = b.val)) := by
    unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
    split
    · exact core.cmp.listEq_lawful _ (fun x y => by simp) _ _
    · rename_i hl
      rw [decide_eq_false fun e => hl (by rw [e])]
  simp only [eqs, bind_tc_ok]
  split
  · rename_i t
    rw [← of_decide_eq_true t, hw, orderOf_ok' hs (fits ⟨by omega, by omega⟩)]
    exact (spec_ok _).2 rfl
  · rename_i t
    exact (spec_ok _).2 (bad fun h => t (decide_eq_true (bytes_injective (hw.trans h.2.2))))

@[step] theorem order_decode_spec (W : Words64) (p : Profile) (b : Slice U8) (hs : stages p ≤ 3) :
    order.Order.decode p b ⦃ r => Matches Eq r (orderOf p (bytes b.val)) ⦄ := by
  have hm := Put.usize_max W
  have hs3 : p.cores.stages.val ≤ 3 := hs
  unfold order.Order.decode
  dsimp only
  split
  · rename_i c
    simp only [nums] at c
    exact (spec_ok _).2 (refused fun o h e => by have := (read_head h).1; rw [e, bytes_length] at this; omega)
  rename_i c
  simp only [nums] at c
  have head : ∀ o, Ordered p o → body o = bytes b.val → b.val[0].val = kindOf o.task ∧
      number (((bytes b.val).drop 1).take 4) = o.signers.val ∧ b.val[5].val + 256 * b.val[6].val = countOf o.task ∧
      (bytes b.val).drop 7 = restOf o.task := fun o h e => by
    have := (read_head h).2
    rwa [e, byteAt_bytes (by omega), byteAt_bytes (by omega), byteAt_bytes (by omega)] at this
  step as ⟨i1, e1⟩
  split
  · rename_i c1
    simp only [nums] at c1
    exact (spec_ok _).2 (refused fun o h e => by have := (head o h e).1; have := kind_le o.task; rw [e1] at c1; omega)
  rename_i c1
  simp only [nums] at c1
  step as ⟨x0, f0⟩
  step as ⟨x1, f1⟩
  step as ⟨x2, f2⟩
  step as ⟨x3, f3⟩
  have vS := four_at b 1 (by omega) x0 x1 x2 x3 f0 f1 f2 f3
  rw [show lift (core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3])) =
    ok (core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3])) from rfl, bind_tc_ok]
  generalize core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3]) = S at vS ⊢
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have b6 := i6.hBounds
  have b8 := i8.hBounds
  have v7 : i7.val = i6.val := by rw [e7]; simp
  have v9 : i9.val = i8.val := by rw [e9]; simp
  simp only [UScalarTy.numBits] at b6 b8
  step as ⟨i10, e10⟩
  step as ⟨count, ec⟩
  have vc : count.val = b.val[5].val + 256 * b.val[6].val := by rw [ec, e10, v7, v9, e6, e8]
  step as ⟨rest, hr, lr⟩
  have same : ∀ o, Ordered p o → body o = bytes b.val → b.val[0].val = kindOf o.task ∧ o.signers = S ∧ countOf o.task = count.val ∧
      restOf o.task = bytes rest.val := fun o h e => by
    obtain ⟨h1, h2, h3, h4⟩ := head o h e
    exact ⟨h1, UScalar.eq_of_val_eq (h2.symm.trans vS.symm), h3.symm.trans vc.symm, by rw [← h4, hr, bytes_drop]⟩
  step as ⟨i11, e11⟩
  split
  · rename_i k
    have k : b.val[0].val = 2 := by rw [← e11, k]; rfl
    refine last_test W hs b ⟨S, .Kits count⟩ count (by omega) k rfl (by simp [named]) (by simp [named]) (by simp [batchesOf, carried, named, firsts])
      (fun h => ⟨h, nofun, by simp [named], by simp [carried, named], by simp [carried, named], by simp [batchesOf, carried, named, firsts]⟩)
      fun ⟨S', t⟩ h e => ?_
    obtain ⟨h1, h2, h3, -⟩ := same _ h e
    cases t <;> simp only [kindOf, countOf] at h1 h2 h3 <;> try omega
    rw [h2, UScalar.eq_of_val_eq h3]
  rename_i k2
  step as ⟨i12, e12⟩
  split
  · rename_i k
    have k : b.val[0].val = 1 := by rw [← e12, k]; rfl
    step with digest_of_spec rest as ⟨pool, hpool⟩
    refine last_test W hs b ⟨S, .Nonces count pool⟩ count (by omega) k rfl (by simp [named]) (by simp [named])
      (by simp [batchesOf, carried, named, firsts])
      (fun h => ⟨h, nofun, by simp [named], by simp [carried, named], by simp [carried, named], by simp [batchesOf, carried, named, firsts]⟩)
      fun ⟨S', t⟩ h e => ?_
    obtain ⟨h1, h2, h3, h4⟩ := same _ h e
    cases t <;> simp only [kindOf, countOf] at h1 h2 h3 <;> try omega
    rw [h2, UScalar.eq_of_val_eq h3, hpool _ h4]
  rename_i k1
  have k : b.val[0].val = 0 := by
    simp only [nums] at k1 k2
    rw [e1] at c1; rw [e11] at k2; rw [e12] at k1; omega
  have form : ∀ o, Ordered p o → body o = bytes b.val → ∃ τ v, o = ⟨S, .Attempts τ v⟩ ∧ v.val.length = count.val ∧
      bytes rest.val = le 1 τ.val ++ listing (partsOf v.val).flatten := fun ⟨S', t⟩ h e => by
    obtain ⟨h1, h2, h3, h4⟩ := same _ h e
    cases t <;> simp only [kindOf, countOf] at h1 h2 h3 <;> try omega
    exact ⟨_, _, by rw [h2], h3, h4.symm⟩
  step as ⟨b1, eb⟩
  split
  · rename_i z
    have z : rest.val.length = 0 := by simpa [z] using eb
    refine (spec_ok _).2 (refused fun o h e => ?_)
    obtain ⟨τ, v, -, -, h4⟩ := form o h e
    have := congrArg List.length h4
    simp only [bytes_length, List.length_append, le_length] at this
    omega
  rename_i z
  have z : 0 < rest.val.length := Nat.pos_of_ne_zero (by simpa [z] using eb)
  step as ⟨i13, e13⟩
  step as ⟨τ, eτ⟩
  have vτ : τ.val = byteAt (bytes rest.val) 0 := by rw [eτ, U8.cast_Usize_val_eq, e13, byteAt_bytes]
  step as ⟨parts, ep⟩
  step as ⟨s, hs', ls⟩
  have tail : ∀ o, Ordered p o → body o = bytes b.val → ∃ v, o = ⟨S, .Attempts τ v⟩ ∧ v.val.length = count.val ∧
      bytes s.val = listing (partsOf v.val).flatten := fun o h e => by
    obtain ⟨τ', v, rfl, h3, h4⟩ := form o h e
    have : τ' = τ := UScalar.eq_of_val_eq (by rw [vτ, h4, le_one_eq]; exact (Nat.mod_eq_of_lt (h.turn _ _ rfl)).symm)
    exact ⟨v, by rw [this], h3, by rw [hs', bytes_drop, h4]; exact List.drop_left' (by simp)⟩
  step with attempts_spec W count parts s (by omega) as ⟨r, hr'⟩
  cases r with
  | Err e =>
    obtain ⟨rfl, hr'⟩ := hr'
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    refine (spec_ok _).2 (refused fun o h e => hr' ?_)
    obtain ⟨v, rfl, h3, h4⟩ := tail o h e
    obtain ⟨r1, -, r3⟩ := read_attempts h
    rw [h4, ← h3, ep]
    exact ⟨h.count.2, r1, r3⟩
  | Ok v =>
    obtain ⟨d0, d1, d2, d3, d4⟩ := hr'
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hcar : carried ⟨S, .Attempts τ v⟩ = (partsAt (bytes s.val) (byteAt (bytes s.val) 0) (count.val * parts.val)).reduceOption := by rw [← d3]; rfl
    have few : (batchesOf ⟨S, .Attempts τ v⟩).length ≤ 255 := by
      have := batches_read (bytes s.val) (byteAt (bytes s.val) 0) (count.val * parts.val)
      have : byteAt (bytes s.val) 0 < 256 := Fin.isLt _
      rw [batchesOf, hcar]
      simp only [batchesIn] at *
      omega
    refine last_test W hs b ⟨S, .Attempts τ v⟩ count (by omega) k d1.symm (by simp [named, partsOf, d1]; omega)
      (fun a ha => by rw [d2 a ha]; omega) few (fun h => ⟨h, ?_, fun a ha => ⟨by rw [d2 a ha, ep], ?_⟩, fun x hx => index_read (hcar ▸ hx),
        hcar ▸ d4.2, few⟩) fun o h e => ?_
    · rintro _ _ ⟨⟩
      rw [vτ]; exact Fin.isLt _
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : parts.val * i < count.val * parts.val := by
        rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right (by simpa [named, partsOf, d1] using hi) (by omega)
      have g := d4.1 _ hi'
      rw [Nat.mul_mod_right, Nat.add_zero] at g
      have := flatten_head (by omega) d2 hi
      rw [d3, getElem!_pos _ _ (by simpa [partsAt] using hi')] at this
      simp only [partsAt, List.getElem_map, List.getElem_range, partAt] at this
      rw [if_neg (by omega)] at this
      exact fun e => by cases this.trans e
    · obtain ⟨v', rfl, h3, h4⟩ := tail o h e
      have r2 := (read_attempts h).2.1
      rw [← h4, h3, ← ep, ← d3] at r2
      rw [partsOf_inj (flatten_inj _ _ _ d2 (fun a ha => by rw [(h.parts a ha).1, ep]) (by simp [partsOf, d1, h3]) r2)]

end Refine.Serac.Proof
