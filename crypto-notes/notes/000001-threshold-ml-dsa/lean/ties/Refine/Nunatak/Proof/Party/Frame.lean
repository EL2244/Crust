import Refine.Nunatak.Proof.Party.Defs
/-! # The framing of signing messages -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

@[step] theorem read_spec (x : Slice U8) (a n : Usize) :
    nunatak.party.read x a n ⦃ r a' => if a.val + n.val ≤ x.val.length then
      (∃ s, r = .Ok s ∧ s.val = (x.val.drop a.val).take n.val) ∧ a'.val = a.val + n.val
    else r = .Err .Malformed ∧ a' = a ⦄ := by
  have := x.property
  unfold nunatak.party.read
  by_cases c : x.val.length < a.val
  · simp only; rw [if_pos (by scalar_tac)]; simp [show ¬ a.val + n.val ≤ x.val.length by omega]
  simp only
  rw [if_neg (by scalar_tac)]
  step as ⟨i, hi⟩
  by_cases d : a.val + n.val ≤ x.val.length
  swap
  · rw [if_pos (by scalar_tac)]; simp [d]
  rw [if_neg (by scalar_tac)]
  step as ⟨j, hj⟩
  step as ⟨s, hs⟩
  step as ⟨k, hk⟩
  rw [if_pos d]
  exact ⟨⟨s, rfl, by simp [hs, List.slice, hj]⟩, hk⟩

@[step] theorem read_u32_spec (x : Slice U8) (a : Usize) :
    nunatak.party.read_u32 x a ⦃ r a' => if a.val + 4 ≤ x.val.length then
      (∃ v, r = .Ok v ∧ v.val = number (((bytes x.val).drop a.val).take 4)) ∧ a'.val = a.val + 4
    else r = .Err .Malformed ∧ a' = a ⦄ := by
  unfold nunatak.party.read_u32
  step as ⟨r, j, ho⟩
  split_ifs at ho ⊢ with c
  · obtain ⟨⟨s, rfl, hs⟩, hj⟩ := ho
    have hl : s.val.length = 4 := by rw [hs]; simp; omega
    simp only [res_branch_ok, bind_tc_ok]
    step as ⟨b0, h0⟩
    step as ⟨b1, h1⟩
    step as ⟨b2, h2⟩
    step as ⟨b3, h3⟩
    simp only [Std.lift, bind_tc_ok, WP.spec_ok]
    refine ⟨⟨_, rfl, ?_⟩, hj⟩
    rw [u32_from_le, ← bytes_drop, ← bytes_take, ← hs]
    congr 2
    rw [h0, h1, h2, h3]
    refine List.ext_getElem (by simp [Array.make, hl]) fun k k1 k2 => ?_
    have : k < 4 := by omega
    interval_cases k <;> simp [Array.make]
  · obtain ⟨rfl, rfl⟩ := ho
    simp

theorem le_mod (k : ℕ) : le 4 (k % 2 ^ 32) = le 4 k := by
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat]
  omega
theorem cast32_le (n : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 n)).val = le 4 n.val := by
  rw [u32_to_le, UScalar.cast_val_eq]; exact le_mod _

@[step] theorem put_spec (out : alloc.vec.Vec U8) (b : Slice U8) (h : out.val.length + 4 + b.val.length ≤ Usize.max) :
    nunatak.party.put out b ⦃ r => bytes r.val = bytes out.val ++ le 4 b.val.length ++ bytes b.val ⦄ := by
  unfold nunatak.party.put
  have h4 : ∀ y, (core.num.U32.to_le_bytes y).val.length = 4 := by simp
  simp only [Std.lift, bind_tc_ok]
  step as ⟨t1, h1⟩
  try (case h => simp; omega)
  step as ⟨t2, h2⟩
  try (case h => simp [h1]; omega)
  rw [h2, h1, bytes_append, bytes_append, Array.val_to_slice, cast32_le]; simp

@[step] theorem make_item_spec (kind : U8) (pos : Usize) (body : Slice U8) (h : body.val.length + 9 ≤ Usize.max) :
    nunatak.party.make_item kind pos body ⦃ r => bytes r.val = item (byte kind) pos.val (bytes body.val) ⦄ := by
  unfold nunatak.party.make_item
  have h4 : ∀ y, (core.num.U32.to_le_bytes y).val.length = 4 := by simp
  simp only [Std.lift, bind_tc_ok]
  step as ⟨t1, h1⟩
  try (case h => simp [alloc.slice.Slice.into_vec, Array.make]; omega)
  step as ⟨t2, h2⟩
  try (case h => simp [h1, alloc.slice.Slice.into_vec, Array.make]; omega)
  rw [h2, h1, bytes_append, Array.val_to_slice, cast32_le]
  simp [item, alloc.slice.Slice.into_vec, Array.make]

@[step] theorem formatted_spec (ctx msg : Slice U8) (h : msg.val.length + 257 ≤ Usize.max) :
    nunatak.party.formatted ctx msg ⦃ r => if ctx.val.length ≤ 255 then
      ∃ v, r = .Ok v ∧ bytes v.val = formatted (bytes ctx.val) (bytes msg.val) else r = .Err .Malformed ⦄ := by
  unfold nunatak.party.formatted
  by_cases c : ctx.val.length ≤ 255
  · simp only [Std.lift, bind_tc_ok, c, if_true]
    rw [if_neg (by scalar_tac)]
    step as ⟨t1, h1⟩
    try (case h => simp [alloc.slice.Slice.into_vec, Array.make]; omega)
    step as ⟨t2, h2⟩
    try (case h => simp [h1, alloc.slice.Slice.into_vec, Array.make]; omega)
    refine ⟨_, rfl, ?_⟩
    have e : byte (UScalar.cast .U8 ctx.len) = .ofNat 256 ctx.val.length := by
      apply Fin.ext; simp [UScalar.cast_val_eq]
    rw [h2, h1]
    simp [formatted, alloc.slice.Slice.into_vec, Array.make, e]
    rfl
  · simp only [c, if_false]
    rw [if_pos (by scalar_tac)]; simp

@[step] theorem items_message_spec (new : Bool) (items : Slice (alloc.vec.Vec U8))
    (h : 5 + (items.val.map (·.val.length)).sum ≤ Usize.max) :
    nunatak.party.items_message new items ⦃ r =>
      bytes r.val = frame (if new then 1 else 0) (items.val.map (bytes ·.val)) ⦄ := by
  have size : nunatak.party.items_message_loop0 ⟨0#usize, items.len⟩ items 5#usize ⦃ _ => True ⦄ := by
    unfold nunatak.party.items_message_loop0
    refine index_loop (fun x : Span × Usize => nunatak.party.items_message_loop0.body items x.1 x.2)
      (fun i v => v.val = 5 + ((items.val.take i).map (·.val.length)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' v hi en hv
      have hi : i.val < items.val.length := by simpa using hi
      simp only [nunatak.party.items_message_loop0.body, en, bind_tc_ok]
      have hs : ((items.val.take (i.val + 1)).map (·.val.length)).sum ≤ (items.val.map (·.val.length)).sum := by
        conv_rhs => rw [← List.take_append_drop (i.val + 1) items.val, List.map_append, List.sum_append]
        omega
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append] at hs ⊢
      step as ⟨y, hy⟩
      have hb : v.val + y.len.val ≤ Usize.max := by simp [hv, hy] at hs ⊢; omega
      step as ⟨z, hz⟩
      exact ⟨_, rfl, by simp [hz, hv, hy]; omega⟩
    · intro it it' v en _
      simp [nunatak.party.items_message_loop0.body, en]
  have := usize_room
  unfold nunatak.party.items_message nunatak.party.items_message_loop1
  have h4 : ∀ y, (core.num.U32.to_le_bytes y).val.length = 4 := by simp
  step with size as ⟨n⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨t0, h0⟩
  try (case h => simp; omega)
  step as ⟨t1, h1⟩
  try (case h => simp [h0]; omega)
  have e1 : bytes t1.val = (if new then 1 else 0) :: le 4 items.val.length := by
    rw [h1, h0, bytes_append, Array.val_to_slice, cast32_le]
    cases new <;> simp <;> rfl
  have l1 : t1.val.length = 5 := by simpa using congrArg List.length e1
  refine index_loop (fun x : Span × alloc.vec.Vec U8 => nunatak.party.items_message_loop1.body items x.1 x.2)
    (fun i v => v.val = t1.val ++ ((items.val.take i).map (·.val)).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv
    have hi : i.val < items.val.length := by simpa using hi
    simp only [nunatak.party.items_message_loop1.body, en, bind_tc_ok]
    have hs : ((items.val.take (i.val + 1)).map (·.val.length)).sum ≤ (items.val.map (·.val.length)).sum := by
      conv_rhs => rw [← List.take_append_drop (i.val + 1) items.val, List.map_append, List.sum_append]
      omega
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append] at hs
    step as ⟨y, hy⟩
    have hb : v.val.length + y.deref.val.length ≤ Usize.max := by
      simp [hv, l1, hy, List.length_flatten, Function.comp_def] at hs ⊢; omega
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, hv, List.take_succ_eq_append_getElem hi, hy, List.map_append, List.flatten_append]; simp
  · intro it it' v en hv
    simp only [nunatak.party.items_message_loop1.body, en, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hv, bytes_append, e1]
    simp [frame, bytes, List.map_flatten, Function.comp_def]

theorem cut_drop (X : Bytes) (a n : ℕ) (h : a ≤ X.length) :
    cut n (X.drop a) = if a + n ≤ X.length then some ((X.drop a).take n, X.drop (a + n)) else none := by
  unfold cut
  by_cases c : a + n ≤ X.length
  · rw [if_pos c, if_pos (by simp; omega), List.drop_drop]
  · rw [if_neg c, if_neg (by simp; omega)]
theorem cast_u32 (v : U32) : (UScalar.cast .Usize v).val = v.val := by
  have := usize_room; have := v.hBounds
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega

/-- The length and body that end an item, from place a. -/
theorem tail_spec (w : Words64) (x : Slice U8) (a : Usize) (items : alloc.vec.Vec nunatak.party.Item)
    (hx : x.val.length < 2 ^ 40) (ha : a.val ≤ x.val.length) (hi : items.val.length < 2 ^ 40)
    (f : alloc.vec.Vec U8 → nunatak.party.Item) : (do
      let (r2, at4) ← nunatak.party.read_u32 x a
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let length ← Std.lift (UScalar.cast .Usize val2)
        let (r3, at5) ← nunatak.party.read x at4 length
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 val3
          let items1 ← alloc.vec.Vec.push items (f body)
          ok (core.result.Result.Ok (), at5, items1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
          ok (r4, at5, items)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
        ok (r3, at4, items) : Result (core.result.Result Unit Abort × Usize × alloc.vec.Vec nunatak.party.Item))
    ⦃ r a' items' => match (cut 4 ((bytes x.val).drop a.val)).bind fun y => cut (number y.1) y.2 with
      | some (body, rest) => r = .Ok () ∧ a'.val + rest.length = x.val.length ∧
        ∃ v, items'.val = items.val ++ [f v] ∧ bytes v.val = body
      | none => r = .Err .Malformed ∧ items' = items ⦄ := by
  have := room64 w
  have hl : (bytes x.val).length = x.val.length := bytes_length _
  rw [cut_drop _ _ _ (by omega), hl]
  step as ⟨r, a1, hr⟩
  split_ifs at hr with c
  · obtain ⟨⟨v, rfl, hv⟩, h1⟩ := hr
    have := v.hBounds
    have hc := cast_u32 v
    simp only [res_branch_ok, bind_tc_ok, Std.lift, c, if_true, Option.bind_some]
    rw [cut_drop _ _ _ (by omega), hl, ← hv, ← hc, ← h1]
    step as ⟨r, a2, hr⟩
    try (case h => simp at *; omega)
    split_ifs at hr with d
    · obtain ⟨⟨s, rfl, hs⟩, h2⟩ := hr
      simp only [res_branch_ok, bind_tc_ok, d, if_true]
      step as ⟨b, hb⟩
      step as ⟨l, hl'⟩
      refine ⟨by simp; omega, b, hl', ?_⟩
      rw [hb, hs, bytes_take, bytes_drop]
    · obtain ⟨rfl, rfl⟩ := hr
      simp only [d, if_false]; simp
  · obtain ⟨rfl, rfl⟩ := hr
    simp [c]

@[step] theorem read_item_spec (w : Words64) (x : Slice U8) (a : Usize) (first : Bool)
    (items : alloc.vec.Vec nunatak.party.Item)
    (hx : x.val.length < 2 ^ 40) (ha : a.val ≤ x.val.length) (hi : items.val.length < 2 ^ 40) :
    nunatak.party.read_item x a first items ⦃ r a' items' => match readItem first ((bytes x.val).drop a.val) with
      | some (it, rest) => r = .Ok () ∧ a'.val + rest.length = x.val.length ∧
        ∃ y, items'.val = items.val ++ [y] ∧ itemOf y = it
      | none => r = .Err .Malformed ∧ items' = items ⦄ := by
  have := room64 w
  have hl : (bytes x.val).length = x.val.length := bytes_length _
  unfold nunatak.party.read_item readItem
  rw [cut_drop _ _ _ (by omega), hl]
  step as ⟨r, a1, hr⟩
  split_ifs at hr with c
  swap
  · obtain ⟨rfl, rfl⟩ := hr
    simp [c]
  obtain ⟨⟨s, rfl, hs⟩, h1⟩ := hr
  have ls : s.val.length = 1 := by rw [hs]; simp; omega
  simp only [res_branch_ok, bind_tc_ok, c, if_true]
  step as ⟨kind, hk⟩
  have ek : number (((bytes x.val).drop a.val).take 1) = kind.val := by
    rw [← bytes_drop, ← bytes_take, ← hs, hk]
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 ls
    simp [hy, number]
  have k2 : nunatak.party.CLOSE.val = 2 := by simp [global_simps]
  have k3 : nunatak.party.ANSWER.val = 3 := by simp [global_simps]
  have k6 : nunatak.party.SKIP.val = 6 := by simp [global_simps]
  have k0 : nunatak.party.START.val = 0 := by simp [global_simps]
  have al : (if first then ok (a1, decide (kind ≤ nunatak.party.CLOSE)) else do
      let b : Bool ← if kind ≥ nunatak.party.ANSWER then ok (decide (kind ≤ nunatak.party.SKIP)) else ok false
      ok (a1, b) : Result (Usize × Bool)) =
      ok (a1, decide (if first then kind.val ≤ 2 else 3 ≤ kind.val ∧ kind.val ≤ 6)) := by
    cases first
    · by_cases g : 3 ≤ kind.val
      · simp [UScalar.le_equiv, k3, k6, g]
      · simp [UScalar.le_equiv, k3, g]
    · simp [UScalar.le_equiv, k2]
  simp only [Option.bind_eq_bind, Option.bind_some, ek]
  rw [al]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  by_cases g : (if first then kind.val ≤ 2 else 3 ≤ kind.val ∧ kind.val ≤ 6)
  swap
  · simp [g]
  simp only [g, decide_true, if_true, not_true, if_false]
  rw [← h1, cut_drop _ _ _ (by omega), hl]
  by_cases z : kind.val = 0
  · rw [if_pos (by rw [UScalar.eq_equiv, k0]; exact z)]
    simp only [z, if_true]
    step as ⟨s0, back, e0, eb⟩
    step as ⟨r, a2, hr⟩
    split_ifs at hr with d
    swap
    · obtain ⟨rfl, -⟩ := hr
      simp [show ¬ a1.val + 68 ≤ x.val.length by omega]
    obtain ⟨⟨s1, rfl, hs1⟩, h2⟩ := hr
    have l1 : s1.val.length = 64 := by rw [hs1]; simp; omega
    simp only [res_branch_ok, bind_tc_ok]
    step as ⟨s2, hs2⟩
    try (case h => simp [e0, l1])
    step as ⟨r, a3, hr⟩
    split_ifs at hr with d'
    swap
    · obtain ⟨rfl, -⟩ := hr
      simp [show ¬ a1.val + 68 ≤ x.val.length by omega]
    obtain ⟨⟨v, rfl, hv⟩, h3⟩ := hr
    simp only [res_branch_ok, bind_tc_ok, show a1.val + 68 ≤ x.val.length by omega, if_true, Option.bind_some]
    refine WP.spec_mono (tail_spec w x a3 items hx (by omega) hi _) ?_
    rintro ⟨r, a', items'⟩ hp
    simp only [show a1.val + 68 = a3.val by omega] at hp ⊢
    rcases e : (cut 4 ((bytes x.val).drop a3.val)) with _ | ⟨u, u'⟩
    · simpa [e] using hp
    rcases e' : cut (number u) u' with _ | ⟨b, b'⟩
    · simpa [e, e'] using hp
    simp only [e, e', Option.bind_some, Option.pure_def] at hp ⊢
    obtain ⟨p1, p2, y, p3, p4⟩ := hp
    refine ⟨p1, p2, _, p3, ?_⟩
    have eb' : (back s2).val = s1.val := by rw [eb, hs2]; simp [l1]
    simp only [itemOf, z, p4, Option.map_some, eb', hv, hs1, bytes_take, bytes_drop, List.take_take, List.drop_take,
      List.drop_drop, h2]
    rfl
  · rw [if_neg (by rw [UScalar.eq_equiv, k0]; exact z)]
    simp only [z, if_false]
    step as ⟨r, a3, hr⟩
    split_ifs at hr with d'
    swap
    · obtain ⟨rfl, rfl⟩ := hr
      simp [d']
    obtain ⟨⟨v, rfl, hv⟩, h3⟩ := hr
    simp only [res_branch_ok, bind_tc_ok, d', if_true, Option.bind_some]
    rw [show Std.lift (UScalar.cast .Usize v) = ok (UScalar.cast .Usize v) from rfl, bind_tc_ok]
    refine WP.spec_mono (tail_spec w x a3 items hx (by omega) hi _) ?_
    rintro ⟨r, a', items'⟩ hp
    simp only [← h3] at hp ⊢
    rcases e : (cut 4 ((bytes x.val).drop a3.val)) with _ | ⟨u, u'⟩
    · simpa [e] using hp
    rcases e' : cut (number u) u' with _ | ⟨b, b'⟩
    · simpa [e, e'] using hp
    simp only [e, e', Option.bind_some, Option.pure_def] at hp ⊢
    obtain ⟨p1, p2, y, p3, p4⟩ := hp
    refine ⟨p1, p2, _, p3, ?_⟩
    simp only [itemOf, p4, cast_u32, hv, Option.map_none]

theorem cut_length {n : ℕ} {x y z : Bytes} (h : cut n x = some (y, z)) : z.length + n = x.length := by
  unfold cut at h; split_ifs at h; cases h; simp; omega
theorem cut_rest {n : ℕ} {x y z : Bytes} (h : cut n x = some (y, z)) : n ≤ x.length ∧ z = x.drop n := by
  unfold cut at h; split_ifs at h with c; cases h; exact ⟨c, rfl⟩
theorem readItem_rest {first : Bool} {x z : Bytes} {i : Item} (h : readItem first x = some (i, z)) :
    ∃ k, 9 ≤ k ∧ k ≤ x.length ∧ z = x.drop k := by
  unfold readItem at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨k, x1, e1, h⟩ := h
  by_cases g : (if first then number k ≤ 2 else 3 ≤ number k ∧ number k ≤ 6)
  swap
  · rw [if_pos g] at h; cases h
  rw [if_neg (not_not.2 g)] at h
  simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, x2, e2, y, x3, e3, _, x4, e4, -, rfl⟩ := h
  obtain ⟨a1, rfl⟩ := cut_rest e1; obtain ⟨a2, rfl⟩ := cut_rest e2; obtain ⟨a3, rfl⟩ := cut_rest e3
  obtain ⟨a4, rfl⟩ := cut_rest e4
  simp only [List.drop_drop, List.length_drop] at a2 a3 a4 ⊢
  exact ⟨_, by split_ifs <;> omega, by omega, rfl⟩
theorem readItem_length {first : Bool} {x z : Bytes} {i : Item} (h : readItem first x = some (i, z)) :
    z.length + 9 ≤ x.length := by
  obtain ⟨k, a, b, rfl⟩ := readItem_rest h
  simp; omega
theorem readMany_length {first : Bool} : ∀ {n : ℕ} {x : Bytes} {l : List Item}, readMany first n x = some l →
    9 * n ≤ x.length ∧ l.length = n
  | 0, x, l, h => by unfold readMany at h; split_ifs at h; cases h; simp
  | n + 1, x, l, h => by
    unfold readMany at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
    obtain ⟨i, z, e, m, e', rfl⟩ := h
    have := readItem_length e; have := readMany_length e'
    simp; omega

@[step] theorem read_items_spec (w : Words64) (x : Slice U8) (first : Bool) (hx : x.val.length < 2 ^ 40) :
    nunatak.party.read_items x first ⦃ r => match readItems first (bytes x.val) with
      | some l => ∃ v, r = .Ok v ∧ v.val.map itemOf = l
      | none => r = .Err .Malformed ⦄ := by
  have := room64 w
  have hl : (bytes x.val).length = x.val.length := bytes_length _
  have c1 := cut_drop (bytes x.val) 0 1 (by simp)
  rw [List.drop_zero] at c1
  unfold nunatak.party.read_items readItems
  by_cases c : x.val.length < 5
  · simp only
    rw [if_pos (by scalar_tac)]
    by_cases c' : 1 ≤ x.val.length
    · rw [c1, if_pos (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, zero_add]
      rw [cut_drop _ 1 4 (by omega), if_neg (by omega)]; simp
    · simp [c1, c']
  simp only
  rw [if_neg (by scalar_tac), c1, hl, if_pos (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, zero_add]
  rw [cut_drop _ 1 4 (by omega), hl, if_pos (by omega)]
  simp only [Option.bind_some]
  step as ⟨b, hb⟩
  have eb : number ((bytes x.val).take 1) = b.val := by
    rw [hb, ← bytes_take, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [number]
  rw [eb]
  have ef : (UScalar.cast_fromBool .U8 first).val = first.toNat := UScalar.cast_fromBool_val_eq ..
  rw [show Std.lift (UScalar.cast_fromBool .U8 first) = ok (UScalar.cast_fromBool .U8 first) from rfl, bind_tc_ok]
  by_cases g : first.toNat < b.val
  · rw [if_pos (by scalar_tac)]; simp [g]
  rw [if_neg (by scalar_tac)]
  simp only [g, false_or]
  step as ⟨r, a, hr⟩
  rw [if_pos (by omega)] at hr
  obtain ⟨⟨v, rfl, hv⟩, ha⟩ := hr
  simp only [res_branch_ok, bind_tc_ok, Std.lift]
  rw [← hv, ← cast_u32 v]
  generalize UScalar.cast .Usize v = n
  have most : nunatak.party.MOST_ITEMS.val = 64 := by simp [global_simps]
  by_cases g₀ : 64 < n.val
  · rw [if_pos (by scalar_tac)]; simp [g₀]
  rw [if_neg (by scalar_tac)]
  simp only [g₀, false_or]
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  by_cases g' : i4.val < n.val
  · rw [if_pos (by scalar_tac), if_neg (fun h => by have := h.2.2; omega)]
    rcases e : readMany first n.val ((bytes x.val).drop (1 + 4)) with _ | l
    · simp
    · have := (readMany_length e).1
      simp at this h3; omega
  rw [if_neg (by scalar_tac)]
  step as ⟨b', hb'⟩
  obtain rfl : b' = b := by rw [hb, hb']
  by_cases z : first = true ∧ b'.val = 0 ∧ n.val = 0
  · rw [if_pos (by simp [z.1, UScalar.eq_equiv, z.2.1, z.2.2]), if_pos z]; simp
  rw [if_neg (by simpa [UScalar.eq_equiv, and_assoc] using z), if_neg z]
  have key := index_loop (fun y : Span × Usize × alloc.vec.Vec nunatak.party.Item × Bool × Abort =>
      nunatak.party.read_items_loop.body x first y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun k y => y.2.1.val.length ≤ k ∧ y.2.2.2 = .Malformed ∧ if y.2.2.1 then y.1.val ≤ x.val.length ∧
      readMany first n.val ((bytes x.val).drop (1 + 4)) =
        (readMany first (n.val - k) ((bytes x.val).drop y.1.val)).map (y.2.1.val.map itemOf ++ ·)
      else readMany first n.val ((bytes x.val).drop (1 + 4)) = none)
    (fun y => y.2.2.2 = .Malformed ∧ if y.2.2.1 then y.1.val ≤ x.val.length ∧
      readMany first n.val ((bytes x.val).drop (1 + 4)) =
        (readMany first 0 ((bytes x.val).drop y.1.val)).map (y.2.1.val.map itemOf ++ ·)
      else readMany first n.val ((bytes x.val).drop (1 + 4)) = none)
    0#usize n (a, alloc.vec.Vec.new _, true, .Malformed) (by simp) (by simp [ha]; omega) ?_ ?_
  · unfold nunatak.party.read_items_loop
    step with key as ⟨a', items, o, why, e1, e2⟩
    cases o
    · simp only [Bool.false_eq_true, if_false] at e2 ⊢
      simp [e2, e1]
    · simp only [if_true] at e2 ⊢
      rw [e2.2, readMany]
      by_cases q : a'.val = x.val.length
      · rw [if_neg (by simp [bne_iff_ne, UScalar.eq_equiv, q])]
        simp [q]
      · rw [if_pos (by simp [bne_iff_ne, UScalar.eq_equiv, q])]
        simp [show ¬ x.val.length ≤ a'.val by omega]
  · rintro i it it' ⟨a', items, o, why⟩ hi en ⟨p1, p2, p3⟩
    simp only [nunatak.party.read_items_loop.body, en, bind_tc_ok] at *
    cases o
    · exact (WP.spec_ok _).2 ⟨_, rfl, by simp only; omega, p2, p3⟩
    simp only [if_true] at p3 ⊢
    have hn : n.val ≤ x.val.length := by simp at h3; omega
    step with read_item_spec w x a' first items hx p3.1 (by omega) as ⟨r, a2, items2, hr⟩
    obtain ⟨m, hm⟩ : ∃ m, n.val - i.val = m + 1 := ⟨n.val - i.val - 1, by omega⟩
    rw [hm, readMany] at p3
    rcases e : readItem first ((bytes x.val).drop a'.val) with _ | ⟨u, rest⟩
    · simp only [e] at hr p3
      obtain ⟨rfl, rfl⟩ := hr
      exact (WP.spec_ok _).2 ⟨_, rfl, by simp; omega, rfl, by simpa using p3.2⟩
    · simp only [e] at hr p3
      obtain ⟨rfl, q1, y, q2, rfl⟩ := hr
      have hrest : rest = (bytes x.val).drop a2.val := by
        obtain ⟨k, -, k2, hk⟩ := readItem_rest e
        rw [List.drop_drop] at hk
        have h1 := congrArg List.length hk
        simp only [List.length_drop, hl] at h1 k2
        rw [hk]; congr 1; omega
      refine (WP.spec_ok _).2 ⟨_, rfl, by simp [q2]; omega, p2, by simp only; omega, ?_⟩
      simp only
      rw [p3.2, show n.val - (i.val + 1) = m by omega, ← hrest, q2]
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases readMany first m rest <;> simp
  · rintro it it' ⟨a', items, o, why⟩ en ⟨p1, p2, p3⟩
    simp only [nunatak.party.read_items_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, p2, by simpa using p3⟩
theorem readItems_length {first : Bool} {x : Bytes} {l : List Item} (h : readItems first x = some l) :
    9 * l.length + 5 ≤ x.length := by
  unfold readItems at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨_, x1, e1, _, x2, e2, h⟩ := h
  split_ifs at h
  have := readMany_length h; have := cut_length e1; have := cut_length e2
  omega

end Refine.Nunatak
