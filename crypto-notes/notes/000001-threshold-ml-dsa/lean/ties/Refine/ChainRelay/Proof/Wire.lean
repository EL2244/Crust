import Refine.ChainRelay.Proof.Closures
import Refine.ChainRelay.Proof.Codes
/-! The readers and writers of wire.rs. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

theorem byte_val (x : ℕ) : (Spec.byte x).val = x % 256 := rfl
theorem byte_eq {b : U8} {x : ℕ} (h : b.val = x % 256) : b = Spec.byte x := UScalar.eq_of_val_eq h
theorem at_eq {l : List U8} {i : ℕ} (h : i < l.length) : Spec.at? l i = l[i].val := by simp [Spec.at?, h]
theorem ofDigits_take_succ (b : ℕ) (l : List ℕ) {i : ℕ} (h : i < l.length) :
    Nat.ofDigits b (l.take (i + 1)) = Nat.ofDigits b (l.take i) + l[i] * b ^ i := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_take, min_eq_left h.le, Nat.mul_comm]

/-- Ten digits at most, of which the tenth is 0 or 1. -/
theorem sevens_spec (l : Slice U8) (h : l.val.length ≤ 10) (h9 : ∀ h : 9 < l.val.length, l.val[9].val % 128 ≤ 1) :
    wire.sevens l ⦃ r => r.val = Nat.ofDigits 128 (l.val.map (·.val % 128)) ⦄ := by
  unfold wire.sevens wire.sevens_loop
  refine index_loop _ (fun i v => v.val = Nat.ofDigits 128 ((l.val.map (·.val % 128)).take i) ∧ v.val < 2 ^ (7 * i)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨hv, hb⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [wire.sevens_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy' : y.val = l.val[i.val].val % 128 := by
      rw [← hx, hy]; exact Rust.Scalar.and_low (m := 127#u8) (k := 7) (by simp)
    simp only [lift, bind_tc_ok]
    generalize hz : core.convert.num.FromU64U8.from y = z
    step as ⟨n, hn⟩
    have hz' : z.val = y.val := by simp [← hz]
    have hlt : y.val * 2 ^ (7 * i.val) + 2 ^ (7 * i.val) ≤ 2 ^ (7 * (i.val + 1)) ∧
        y.val * 2 ^ (7 * i.val) + 2 ^ (7 * i.val) ≤ 2 ^ 64 := by
      have : y.val < 128 := by omega
      have h9' : i.val = 9 → y.val ≤ 1 := fun c => by rw [hy']; simp only [c]; exact h9 (by omega)
      have : i.val < 10 := by omega
      exact (show ∀ j < 10, ∀ y < 128, (j = 9 → y ≤ 1) → y * 2 ^ (7 * j) + 2 ^ (7 * j) ≤ 2 ^ (7 * (j + 1)) ∧
        y * 2 ^ (7 * j) + 2 ^ (7 * j) ≤ 2 ^ 64 by decide +kernel) _ this _ ‹_› h9'
    step as ⟨w, hw⟩
    have hw' : w.val = y.val * 2 ^ (7 * i.val) := by
      rw [hw, hz', hn, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (7 * i.val); scalar_tac)
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_, by omega⟩
    rw [ofDigits_take_succ _ _ (by simpa), hu, hv, hw', hy', pow_mul]; simp
  · rintro it it' v e ⟨hv, _⟩
    simp only [wire.sevens_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩

theorem read_varint_spec (l : Slice U8) (i : Usize) : wire.read_varint l i ⦃ r =>
    r.map (fun x => (x.1.val, x.2.val)) = Spec.readVarint l.val i.val ⦄ := by
  unfold wire.read_varint Spec.readVarint
  by_cases hi : l.val.length < i.val
  · have : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) l ⟨i⟩ = ok none := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, Nat.not_le.2 hi]
    simp [this, List.drop_eq_nil_of_le hi.le]
  obtain ⟨a, e, ha⟩ : ∃ a : Slice U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) l ⟨i⟩ =
      ok (some a) ∧ a.val = l.val.drop i.val := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, Nat.not_lt.1 hi]
  simp only [e, branch_some, bind_tc_ok]
  step with core.cmp.Ord.min.trait_default_Usize.spec as ⟨n, hn⟩
  have hn : n.val = min a.val.length 10 := by rw [hn]; simp
  step as ⟨s, hs, _⟩
  have hs : s.val = (l.val.drop i.val).take 10 := by
    rw [hs, ← ha, List.take_eq_take_min (i := 10), Nat.min_comm, ← hn]; simp
  simp only [iter_eq, bind_tc_ok, ← hs]
  step with position_spec _ _ (fun x : U8 => decide (x.val < 128)) as ⟨o, it, ho⟩
  · intro y _; simp [wire.read_varint.closure.Insts.CoreOpsFunctionFnMutTupleSharedU8Bool.call_mut]
  rw [← ho]
  cases o with
  | none => simp
  | some k =>
    obtain ⟨hk, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (show _ = some k.val from ho.symm)
    have hl : s.val.length ≤ 10 ∧ i.val + s.val.length ≤ l.val.length := by simp [hs]; omega
    have := l.property
    have fin : (k.val = 9 → s.val[k.val].val ≤ 1) → (do
        let i5 ← k + 1#usize
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := i5 }
        let i6 ← wire.sevens s
        let i7 ← i + k
        let i8 ← i7 + 1#usize
        ok (some (i6, i8))) ⦃ r => r.map (fun x : U64 × Usize => (x.1.val, x.2.val)) =
          some (Nat.ofDigits 128 ((s.val.take (k.val + 1)).map (·.val % 128)), i.val + k.val + 1) ⦄ := fun h9 => by
      step as ⟨j, hj⟩
      step as ⟨t, ht, ht'⟩
      have ht : t.val = s.val.take (k.val + 1) := by simp [ht, hj]
      have hlen : t.val.length = k.val + 1 := by rw [ht, List.length_take]; omega
      refine spec_bind (sevens_spec t (by omega) fun h => ?_) fun v hv => ?_
      · have : k.val = 9 := by omega
        have := h9 this
        simp only [ht, List.getElem_take]; simp only [‹k.val = 9›] at this; omega
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      simp [hv, ht, hb, hc]
    simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_eq_bind, Option.bind_some, at_eq hk]
    have ix : s.index_usize k = ok s.val[k.val] := by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s k hk); exact e
    simp only [ix, bind_tc_ok]
    generalize s.val[k.val] = x at *
    have e0 : k > 0#usize ↔ 0 < k.val := Iff.rfl
    have e9 : k = 9#usize ↔ k.val = 9 := ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simpa)⟩
    have x0 : x = 0#u8 ↔ x.val = 0 := ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simpa)⟩
    have x1 : x > 1#u8 ↔ 1 < x.val := Iff.rfl
    simp only [e0, e9, x0, x1]
    split_ifs <;> first | exact fin (by omega) | exact (spec_ok _).2 rfl | omega
theorem write_varint_spec (hw : System.Platform.numBits = 64) (out : alloc.vec.Vec U8) (x : U64)
    (h : out.val.length < 2 ^ 60) : wire.write_varint out x ⦃ r => r.val = out.val ++ Spec.writeVarint x.val ⦄ := by
  have := usize_max hw
  unfold wire.write_varint wire.write_varint_loop
  refine spec_bind (loop.spec_decr_nat (fun y => y.2.val) (fun y => y.1.val ++ Spec.writeVarint y.2.val =
    out.val ++ Spec.writeVarint x.val ∧ y.1.val.length + y.2.val.log2 ≤ out.val.length + 64)
    (fun y => y.1.val ++ Spec.writeVarint y.2.val = out.val ++ Spec.writeVarint x.val ∧ y.2.val < 128 ∧
      y.1.val.length ≤ out.val.length + 64) _ _ ?_ ⟨rfl, ?_⟩) ?_
  · rintro ⟨o, v⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [wire.write_varint_loop.body]
    split
    · rename_i c
      have c : 128 ≤ v.val := c
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨o', ho⟩
      step as ⟨v', hv⟩
      have hv : v'.val = v.val / 128 := by rw [hv, Nat.shiftRight_eq_div_pow]
      have ha : a.val = v.val % 256 := by simp [ha]
      have hb : b = Spec.byte (v.val % 128 + 128) := byte_eq <| by
        have : ∀ y < 256, y ||| 128 = (y % 128 + 128) % 256 := by decide +kernel
        rw [hb, UScalar.val_or, ha]
        exact (this _ (Nat.mod_lt _ (by norm_num))).trans (by omega)
      have l1 : (v.val / 2).log2 + 1 = v.val.log2 := by rw [Nat.log2_def v.val, if_pos (by omega)]
      have l2 : v'.val.log2 ≤ (v.val / 2).log2 := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
      refine ⟨?_, by simp [ho]; omega, by omega⟩
      rw [ho, hb, hv, ← h1, Spec.writeVarint.eq_def v.val, if_neg (by omega)]; simp
    · rename_i c
      have c : ¬ 128 ≤ v.val := c
      exact (spec_ok _).2 ⟨h1, by simp only; omega, by simp only; omega⟩
  · have : x.val.log2 < 64 := by
      by_cases z : x.val = 0
      · simp [z]
      · exact (Nat.log2_lt z).2 x.hBounds
    simp; omega
  · rintro ⟨o, v⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    step as ⟨a, ha⟩
    step as ⟨o', ho⟩
    rw [ho, ← h1, Spec.writeVarint, if_pos h2, byte_eq (b := a) (x := v.val) (by simp [ha])]
theorem read_subject_spec (l : Slice U8) (payload : Usize) : wire.read_subject l payload ⦃ r =>
    r.map toSubject = Spec.readSubject l.val payload.val ⦄ := by
  have kinds : ∀ a b : wire.Kind, core.cmp.PartialEq.ne.trait_default wire.Kind.Insts.CoreCmpPartialEqKind a b =
      ok (decide (toKind a ≠ toKind b)) := fun a b => by
    cases a <;> cases b <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      wire.Kind.Insts.CoreCmpPartialEqKind.eq, toKind, read_discriminant, wire.Kind.read_discriminant]
  choose rv e hv using fun i => spec_imp_exists (read_varint_spec l i)
  have h1 : Spec.readVarint l.val 1 = _ := (hv 1#usize).symm
  have hl := l.property
  have add : ∀ i : Usize, match Usize.checked_add i payload with
      | some n => n.val = i.val + payload.val
      | none => ¬ i.val + payload.val ≤ l.val.length := fun i => by
    have := Usize.checked_add_bv_spec i payload
    cases h : Usize.checked_add i payload <;> simp only [h] at this ⊢ <;> omega
  unfold wire.read_subject Spec.readSubject
  have : core.slice.Slice.first l = ok l.val.head? := by simp [core.slice.Slice.first, List.head?_eq_getElem?]
  rw [this, bind_tc_ok]
  cases l.val.head? with
  | none => simp
  | some b =>
    simp only [branch_some, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, e, kinds, h1]
    split
    rotate_right
    · rename_i h0 h1 h2
      have : b.val ≠ 0 ∧ b.val ≠ 1 ∧ b.val ≠ 2 :=
        ⟨fun h => h0 (UScalar.eq_of_val_eq h), fun h => h1 (UScalar.eq_of_val_eq h), fun h => h2 (UScalar.eq_of_val_eq h)⟩
      split <;> simp_all
    all_goals
      simp only [show (⟨0#8⟩ : U8).val = 0 from rfl, show (⟨1#8⟩ : U8).val = 1 from rfl, show (⟨2#8⟩ : U8).val = 2 from rfl]
      rcases rv 1#usize with _ | ⟨epoch, i⟩
      · simp
      simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_some, ← hv, uncurry]
      rcases rv i with _ | ⟨view, len⟩
      · simp
      simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_some, ← hv, uncurry, toKind, ne_eq, reduceCtorEq,
        not_false_eq_true, not_true_eq_false, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      first
      | by_cases c : len.val ≤ l.val.length <;> simp [core.bool.Bool.then_some, c, toSubject, toSlot, toKind] <;> done
      | rcases rv len with _ | ⟨x, j⟩
        · simp
        have := add j
        simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_some, lift]
        cases h : Usize.checked_add j payload <;> simp only [h] at this
        · simp [this]
        · rename_i n
          by_cases c : n.val ≤ l.val.length <;> simp [core.bool.Bool.then_some, ← this, c, toSubject, toSlot, toKind]
theorem pack_spec (l : Slice Bool) :
    wire.pack l ⦃ r => r = Spec.byte (Nat.ofDigits 2 ((l.val.take 8).map Bool.toNat)) ⦄ := by
  unfold wire.pack wire.pack_loop
  step with core.cmp.Ord.min.trait_default_Usize.spec as ⟨n, hn⟩
  have hn : n.val = min l.val.length 8 := by rw [hn]; simp
  refine index_loop _ (fun i v => v.val = Nat.ofDigits 2 ((l.val.map Bool.toNat).take i) ∧ v.val < 2 ^ i) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨hv, hb⟩
    have hi' : i.val < l.val.length := by omega
    simp only [wire.pack_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    generalize hy : core.convert.num.FromU8Bool.from x = y
    have hy : y.val = l.val[i.val].toNat := by rw [← hy, hx]; cases l.val[i.val] <;> rfl
    have hlt : y.val * 2 ^ i.val + 2 ^ i.val ≤ 2 ^ (i.val + 1) ∧ 2 ^ (i.val + 1) ≤ 256 := by
      have := Bool.toNat_le l.val[i.val]
      have : i.val < 8 := by omega
      exact (show ∀ j < 8, ∀ y < 2, y * 2 ^ j + 2 ^ j ≤ 2 ^ (j + 1) ∧ 2 ^ (j + 1) ≤ 256 by decide +kernel) _ this _
        (by omega)
    step as ⟨w, hw⟩
    have hw' : w.val = y.val * 2 ^ i.val := by
      rw [hw, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos i.val; scalar_tac)
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_, by omega⟩
    rw [ofDigits_take_succ _ _ (by simpa), hu, hv, hw', hy]; simp
  · rintro it it' v e ⟨hv, _⟩
    simp only [wire.pack_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, byte_eq ?_⟩
    rw [List.map_take, List.take_eq_take_min, List.length_map, Nat.min_comm, ← hn, ← hv]
    exact (Nat.mod_eq_of_lt v.hBounds).symm
theorem write_bits_spec (hw : System.Platform.numBits = 64) (out : alloc.vec.Vec U8) (bits : Slice Bool)
    (h : out.val.length + bits.val.length < 2 ^ 60) :
    wire.write_bits out bits ⦃ r => r.val = out.val ++ Spec.writeBits bits.val ⦄ := by
  have := usize_max hw
  unfold wire.write_bits wire.write_bits_loop Spec.writeBits
  step as ⟨n, hn⟩
  have hn : n.val = (bits.val.length + 7) / 8 := by simpa using hn
  refine index_loop _ (fun i v => v.val = out.val ++ (List.range i).map fun k =>
    Spec.byte (Nat.ofDigits 2 (((bits.val.drop (8 * k)).take 8).map Bool.toNat))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have : v.val.length = out.val.length + i.val := by simp [hv]
    simp only [wire.write_bits_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, hs, _⟩
    step with pack_spec as ⟨b, hb⟩
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by simp [hw, hv, hb, hs, ha, List.range_succ]⟩
  · intro it it' v e hv
    simp only [wire.write_bits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rw [hv, hn]⟩
theorem read_bits_turn (l : Slice U8) (i : Usize) (h : i.val / 8 < l.val.length) (v : alloc.vec.Vec Bool)
    (hv : v.val.length < Usize.max) {β : Type} (k : alloc.vec.Vec Bool → Result β) (P : β → Prop)
    (hk : ∀ w : alloc.vec.Vec Bool, w.val = v.val ++ [(Spec.at? l.val (i.val / 8)).testBit (i.val % 8)] → k w ⦃ P ⦄) :
    (do
      let i1 ← i / 8#usize
      let i2 ← l.index_usize i1
      let i3 ← i % 8#usize
      let i4 ← i2 >>> i3
      let i5 ← lift (i4 &&& 1#u8)
      let w ← v.push (decide (i5 = 1#u8))
      k w) ⦃ P ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨w, hw⟩
  refine hk w ?_
  have he' : e.val = d.val % 2 ^ 1 := by rw [he]; exact Rust.Scalar.and_low (m := 1#u8) (by simp)
  rw [hw, at_eq h, Nat.testBit_eq_decide_div_mod_eq]
  simp only [← ha, ← hb, ← hc, ← Nat.shiftRight_eq_div_pow, ← hd]
  congr 2
  simp only [decide_eq_decide]
  exact ⟨fun x => by rw [x] at he'; simpa using he'.symm, fun x => UScalar.eq_of_val_eq (by simpa [x] using he')⟩
theorem read_bits_spec (l : Slice U8) (n : Usize) :
    wire.read_bits l n ⦃ r => r.map (·.val) = Spec.readBits l.val n.val ⦄ := by
  unfold wire.read_bits Spec.readBits
  step as ⟨q, hq⟩
  step as ⟨m, hm⟩
  step as ⟨c, hc⟩
  have hc : c.val = (n.val + 7) / 8 := by simpa using hc
  have hn : n.val ≤ Usize.max := by scalar_tac
  split
  · rename_i h
    have h : l.val.length < c.val := by simpa using h
    simp [← hc, h]
  rename_i h
  have h : ¬ l.val.length < c.val := by simpa using h
  have run : ∀ body : Span × alloc.vec.Vec Bool → Result (ControlFlow (Span × alloc.vec.Vec Bool) (alloc.vec.Vec Bool)),
      (∀ it v, body (it, v) = wire.read_bits_loop0.body l it v) →
      loop body (⟨0#usize, n⟩, alloc.vec.Vec.with_capacity Bool n) ⦃ r =>
        r.val = (List.range n.val).map fun j => (Spec.at? l.val (j / 8)).testBit (j % 8) ⦄ := fun body hb => by
    refine index_loop _ (fun i v => v.val = (List.range i).map fun j => (Spec.at? l.val (j / 8)).testBit (j % 8))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' v hi e hv
      simp only [hb, wire.read_bits_loop0.body, e, bind_tc_ok]
      refine read_bits_turn l i (by omega) v (by simp [hv]; omega) _ _ fun w hw => ?_
      exact (spec_ok _).2 ⟨w, rfl, by simp [hw, hv, List.range_succ]⟩
    · intro it it' v e hv
      simp only [hb, wire.read_bits_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨v, rfl, hv⟩
  split
  · rename_i r
    have r : 0 < m.val := by simpa using r
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy : y.val = Spec.at? l.val (n.val / 8) / 2 ^ (n.val % 8) := by
      rw [hy, Nat.shiftRight_eq_div_pow, at_eq (by omega), hx, hm]; simp only [hq]
    split
    · rename_i z
      have z : y.val ≠ 0 := by simpa using z
      rw [if_pos (.inr ⟨by omega, by omega⟩)]; simp
    · rename_i z
      have z : y.val = 0 := by simpa using z
      rw [if_neg (by omega)]
      refine spec_bind (run _ fun _ _ => rfl) fun v hv => by simp [hv]
  · rename_i r
    have r : ¬ 0 < m.val := by simpa using r
    rw [if_neg (by omega)]
    refine spec_bind (run _ fun _ _ => rfl) fun v hv => by simp [hv]
theorem is_relay_spec (l : Slice U8) : wire.is_relay l ⦃ r => r = Spec.isRelay l.val ⦄ := by
  unfold wire.is_relay Spec.isRelay
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  by_cases h : l.val = []
  · simp [h]
  · have h0 : 0 < l.val.length := List.length_pos_iff.2 h
    rw [if_neg (by simpa using h), at_eq h0]
    step as ⟨x, hx⟩
    split
    · step as ⟨y, hy⟩
      simp_all [wire.ANNOUNCE, wire.REFUSE]
    · simp_all [wire.ANNOUNCE, wire.REFUSE]
theorem encode_spec (hw : System.Platform.numBits = 64) (x : wire.Message) (h : (toMessage x).encode.length < 2 ^ 60) :
    wire.Message.encode x ⦃ r => r.val = (toMessage x).encode ⦄ := by
  have := usize_max hw
  unfold wire.Message.encode
  cases x <;> simp only [toMessage, Spec.Message.encode, List.length_cons, List.length_append] at h ⊢ <;>
    simp only [bind_assoc] <;> step* <;> simp_all [wire.ANNOUNCE, wire.ASK, wire.FILL, wire.REFUSE] <;> rfl
theorem decode_spec (l : Slice U8) (size payload : Usize) : wire.Message.decode l size payload ⦃ r =>
    r.map toMessage = Spec.Message.decode l.val size.val payload.val ⦄ := by
  unfold wire.Message.decode Spec.Message.decode
  step as ⟨n, hn⟩
  split
  · rename_i c
    have c : l.val.length ≤ size.val := by rw [← hn]; exact c
    simp [c]
  rename_i c
  have c : ¬ l.val.length ≤ size.val := by rw [← hn]; exact c
  have := l.property
  step as ⟨i, hi⟩
  step as ⟨rest, hr⟩
  step as ⟨j, hj⟩
  step as ⟨d, hd⟩
  step as ⟨s, hs⟩
  subst hs
  step as ⟨x, hx⟩
  have hd : d.val = (s.val.drop 1).take size.val := by simp [hd, hj]
  have hr : rest.val = s.val.drop (1 + size.val) := by simp [hr, hi]
  rw [if_neg c, at_eq (by omega), ← hx, ← hd, ← hr]
  have salt : wire.SALT.val = 16 := by simp [wire.SALT]
  have v0 : (⟨128#8⟩ : U8).val = 128 := rfl
  have v1 : (⟨129#8⟩ : U8).val = 129 := rfl
  have v2 : (⟨130#8⟩ : U8).val = 130 := rfl
  have v3 : (⟨131#8⟩ : U8).val = 131 := rfl
  split
  · simp only [v0, if_true]
    step as ⟨s1, h1⟩
    subst h1
    refine spec_bind (read_subject_spec s1 payload) fun o ho => ?_
    rw [← ho]
    cases o with
    | none => simp
    | some y =>
      have := Spec.readSubject_le ho.symm
      simp only [branch_some, bind_tc_ok, toSubject] at this ⊢
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      simp [toMessage, ha, hb, toSubject]
  · simp only [v1, Nat.reduceEqDiff, true_and, false_and, if_false]
    step
    step as ⟨m, hm⟩
    by_cases g : 16 ≤ rest.val.length
    · rw [if_pos (show m ≥ wire.SALT by show wire.SALT.val ≤ m.val; omega), if_pos g]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      simp [toMessage, ha, hb, salt]
    · rw [if_neg (show ¬ m ≥ wire.SALT by show ¬ wire.SALT.val ≤ m.val; omega), if_neg g]; simp
  · simp [v2, toMessage]
  · simp only [v3, Nat.reduceEqDiff, true_and, false_and, if_false]
    step
    step as ⟨b, hb⟩
    by_cases g : rest.val = [] <;> simp [hb, g, toMessage]
  · rename_i h0 h1 h2 h3
    have : x.val ≠ 128 ∧ x.val ≠ 129 ∧ x.val ≠ 130 ∧ x.val ≠ 131 :=
      ⟨fun h => h0 (UScalar.eq_of_val_eq h), fun h => h1 (UScalar.eq_of_val_eq h),
        fun h => h2 (UScalar.eq_of_val_eq h), fun h => h3 (UScalar.eq_of_val_eq h)⟩
    simp [this]

end Refine.ChainRelay
