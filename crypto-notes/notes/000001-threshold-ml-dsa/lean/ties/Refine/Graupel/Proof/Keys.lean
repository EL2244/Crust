import Refine.Graupel.Proof.Residues
/-! # Stored keys -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

namespace Keys
open Residues
@[step] theorem group_bytes_spec : key.GroupKey.BYTES ⦃ r => r.val = 2082 ⦄ := by
  unfold key.GroupKey.BYTES fips.PK_BYTES
  step*
@[step] theorem tail_spec : key.TAIL ⦃ r => r.val = 137 ⦄ := by
  unfold key.TAIL
  step*
theorem groupBytes_length (g : key.GroupKey) : (groupBytes g).length = 2082 := by simp [groupBytes]

@[step] theorem group_encode_spec (g : key.GroupKey) : key.GroupKey.encode g ⦃ y => bytes y.val = groupBytes g ⦄ := by
  have := usize_big
  unfold key.GroupKey.encode
  simp only [lift, bind_tc_ok]
  step as ⟨a, ea⟩
  have : a.val.length = 64 := by simp [ea]
  step as ⟨b, eb⟩
  have : b.val.length = 65 := by simp [*]
  step as ⟨c, ec⟩
  have : c.val.length = 66 := by simp [*]
  have : g.public_key.to_slice.val.length = 1952 := by simp
  step as ⟨d, ed⟩
  have : d.val.length = 2018 := by simp [*]
  have : g.table.to_slice.val.length = 64 := by simp
  step as ⟨y, ey⟩
  simp [groupBytes, ey, ed, ec, eb, ea]

theorem groupBytes_sizes {g g' : key.GroupKey} (h : groupBytes g = groupBytes g') :
    g.threshold = g'.threshold ∧ g.parties = g'.parties := by
  simp only [groupBytes, List.append_assoc] at h
  have := (List.append_inj h (by simp)).2
  simp only [List.cons_append, List.cons.injEq] at this
  exact ⟨byte_injective this.1, byte_injective this.2.1⟩

theorem groupBytes_at {g : key.GroupKey} {x : List U8} (h : groupBytes g = bytes x) :
    x[64]? = some g.threshold ∧ x[65]? = some g.parties := by
  have : x = g.handle.val ++ [g.threshold, g.parties] ++ g.public_key.val ++ g.table.val :=
    bytes_injective (by rw [← h]; simp [groupBytes])
  subst this
  simp

@[step] theorem group_decode_spec (x : Slice U8) : key.GroupKey.decode x ⦃ out => match out with
    | .Ok g => Sizes g ∧ groupBytes g = bytes x.val
    | .Err k => k = .Malformed ∧ ∀ g, Sizes g → groupBytes g ≠ bytes x.val ⦄ := by
  unfold key.GroupKey.decode
  step as ⟨n, en⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun g _ h => ?_⟩
    have := congrArg List.length h
    rw [groupBytes_length, bytes_length] at this
    scalar_tac
  have len : x.val.length = 2082 := by scalar_tac
  step as ⟨t, et⟩
  step as ⟨p, ep⟩
  have refuse : ¬ (2 ≤ t.val ∧ t.val ≤ p.val ∧ p.val ≤ 128) → ∀ g, Sizes g → groupBytes g ≠ bytes x.val := fun no g hg h => by
    obtain ⟨e1, e2⟩ := groupBytes_at h
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at e1 e2
    exact no (by rw [et, ep]; simp only [Sizes, ← e1, ← e2] at hg; exact hg)
  split
  · exact (spec_ok _).2 ⟨rfl, refuse (by scalar_tac)⟩
  split
  · exact (spec_ok _).2 ⟨rfl, refuse (by scalar_tac)⟩
  step as ⟨q', eq'⟩
  unfold MAX_PARTIES fips.PK_BYTES
  split
  · exact (spec_ok _).2 ⟨rfl, refuse (by scalar_tac)⟩
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step as ⟨s1, es1, l1⟩
  step as ⟨s2, es2⟩
  step as ⟨i3, ei3⟩
  step as ⟨s4, es4, l4⟩
  step as ⟨s5, es5⟩
  step as ⟨i4, ei4⟩
  step as ⟨s7, es7, l7⟩
  step as ⟨s8, es8⟩
  refine ⟨by unfold Sizes; scalar_tac, ?_⟩
  have l1' : s1.val.length = 64 := by scalar_tac
  have l4' : s4.val.length = 1952 := by scalar_tac
  have l7' : s7.val.length = 64 := by scalar_tac
  simp only [groupBytes, es2, es5, es8]
  rw [Array.from_slice_val _ _ l1', Array.from_slice_val _ _ l4', Array.from_slice_val _ _ l7', es1, es4, es7, ei3, ei4, et, ep]
  rw [show [byte x.val[64], byte x.val[65]] = bytes [x.val[64], x.val[65]] from rfl, ← bytes_append, ← bytes_append, ← bytes_append]
  congr 1
  simp only [List.slice, List.drop_zero, List.append_assoc]
  conv_rhs => rw [← List.take_append_drop 64 x.val, List.drop_eq_getElem_cons (show 64 < x.val.length by omega),
    List.drop_eq_getElem_cons (show 65 < x.val.length by omega), ← List.take_append_drop 1952 (x.val.drop 66), List.drop_drop]
  rfl

theorem limbs_range {v : List U32} {x : ℕ → ZQ} (h : Limbs 15360 v x) : InRange (nats v) := by
  intro i hi y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hl := h.1
  simp only [List.length_take, List.length_drop, nats_length] at hk
  have := h.2 i hi k (by omega)
  rw [getElem!_pos v _ (by omega)] at this
  simp only [nats, List.getElem_take, List.getElem_drop, List.getElem_map, this]
  exact Nat.mod_lt _ (by have := prime_bound i hi; omega)
theorem range_lt {v : List ℕ} (hl : v.length = 92160) (h : InRange v) : ∀ y ∈ v, y < 2 ^ 28 := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  refine (h (k / 15360) (by omega) _ ?_).trans (prime_bound _ (by omega)).2
  refine List.mem_iff_getElem.2 ⟨k % 15360, by simp; omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, Nat.div_add_mod]
/-- Residues below the six primes name a value modulo Q. -/
theorem exists_residues (r : ℕ → ℕ) (h : ∀ i < 6, r i < prime i) : ∃ x : ZQ, ∀ i < 6, x.val % prime i = r i := by
  have co : (List.range 6).Pairwise (Function.onFun Nat.Coprime prime) := by decide +kernel
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfList r prime (List.range 6) co
  refine ⟨k, fun i hi => ?_⟩
  have d : ∀ i < 6, prime i ∣ Q := by decide +kernel
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (d i hi), hk i (List.mem_range.2 hi), Nat.mod_eq_of_lt (h i hi)]
theorem exists_limbs {v : List U32} (hl : v.length = 92160) (h : InRange (nats v)) : ∃ x, Limbs 15360 v x := by
  have : ∀ k, ∃ x : ZQ, k < 15360 → ∀ i < 6, x.val % prime i = v[15360 * i + k]!.val := fun k => by
    by_cases hk : k < 15360
    · obtain ⟨x, hx⟩ := exists_residues (fun i => v[15360 * i + k]!.val) fun i hi => h i hi _
        (List.mem_iff_getElem.2 ⟨k, by simp; omega, by
          simp only [nats, List.getElem_take, List.getElem_drop, List.getElem_map]; rw [getElem!_pos v _ (by omega)]⟩)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun c => absurd c hk⟩
  choose x hx using this
  exact ⟨x, hl, fun i hi k hk => (hx k hk i hi).symm⟩

theorem share_encode_spec (k : key.KeyShare) (h : ShareOk k) : key.KeyShare.encode k ⦃ y => bytes y.val.val = shareBytes k ⦄ := by
  have := usize_big
  obtain ⟨⟨-, -, hN⟩, -, -, ⟨x, hx⟩, hp⟩ := h
  have hl := hx.1
  have small : ∀ y ∈ k.share.val.val, y.val < 2 ^ 28 := fun y hy =>
    range_lt (by simpa using hl) (limbs_range hx) _ (List.mem_map.2 ⟨y, hy, rfl⟩)
  unfold key.KeyShare.encode
  simp only [zz_mut, zz_get, zz_new, bind_tc_ok, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index]
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨d, ed⟩
  step as ⟨e, ee⟩
  step as ⟨f, ef⟩
  step as ⟨f1, ef1⟩
  step as ⟨f2, ef2⟩
  step as ⟨g, eg⟩
  have lg : g.val.length = 2082 := by rw [← bytes_length, eg, groupBytes_length]
  have l0 : (alloc.vec.Vec.with_capacity U8 f2).val.length = 0 := rfl
  have lg' : g.deref.val.length = 2082 := by rw [deref_val, lg]
  step as ⟨v4, e4⟩
  have l4 : v4.val.length = 2082 := by rw [e4, List.length_append, l0, lg']
  step as ⟨v6, e6⟩
  have l6 : v6.val.length = 2083 := by simp [e6, l4]
  have : k.share.val.deref.length % 2 = 0 ∧ k.share.val.deref.length ≤ 2 ^ 24 := by
    rw [show k.share.val.deref.length = 92160 from (congrArg List.length (deref_val _)).trans hl]; norm_num
  obtain ⟨_, _⟩ := this
  have : ∀ y ∈ k.share.val.deref.val, y.val < 2 ^ 28 := deref_val k.share.val ▸ small
  step as ⟨z, ez⟩
  have lz : z.val.val.length = 322560 := by
    rw [← bytes_length, ez, pack_length, size_28, deref_val]; simp [hl]
  have lz' : z.val.deref.val.length = 322560 := by rw [deref_val, lz]
  step as ⟨v10, e10⟩
  have l10 : v10.val.length = 2083 + 322560 := by rw [e10, List.length_append, l6, lz']
  have lp : k.pair_keys.val.deref.val.length ≤ 4096 := by rw [deref_val]; omega
  step as ⟨v13, e13⟩
  have l13 : v13.val.length ≤ 2083 + 322560 + 4096 := by rw [e13, List.length_append, l10]; omega
  have : k.coin_key.val.to_slice.val.length = 32 := by simp
  step as ⟨v15, e15⟩
  have l15 : v15.val.length ≤ 2083 + 322560 + 4096 + 32 := by rw [e15, List.length_append]; simp; omega
  simp only [lift, bind_tc_ok]
  have : (Array.to_slice (core.num.U64.to_le_bytes k.order)).val.length = 8 := by simp
  step as ⟨v17, e17⟩
  have : k.committee.to_slice.val.length = 64 := by simp
  step as ⟨v19, e19⟩
  have : k.origin.to_slice.val.length = 64 := by simp
  step as ⟨v21, e21⟩
  · simp only [e19, e17, List.length_append]; simp; omega
  step as ⟨v23, e23⟩
  · simp only [e21, e19, e17, List.length_append]; simp; omega
  have mark : byte (UScalar.cast_fromBool .U8 k.mark) = if k.mark then 1 else 0 := by cases k.mark <;> rfl
  have ord : bytes (core.num.U64.to_le_bytes k.order).val = le 8 k.order.val := u64_to_le k.order
  simp [shareBytes, e23, e21, e19, e17, e15, e13, e10, e6, e4, eg, ez, alloc.vec.Vec.with_capacity, deref_val, mark, ord]

/-- The parts of a stored share, read from its bytes. -/
theorem shareBytes_parts {k : key.KeyShare} (h : ShareOk k) {x : List U8} (e : shareBytes k = bytes x) :
    groupBytes k.group = bytes (x.take 2082) ∧ x[2082]? = some k.party ∧
    x.length = 2083 + 322560 + 32 * k.group.parties.val + 32 + 137 ∧ (x.getLast? = some 0#u8 ∨ x.getLast? = some 1#u8) ∧
    InRange (fields 28 92160 (number (bytes ((x.drop 2083).take 322560)))) := by
  obtain ⟨-, -, -, ⟨y, hy⟩, hp⟩ := h
  have hl : (nats k.share.val.val).length = 92160 := by simpa using hy.1
  have lg := groupBytes_length k.group
  have lp : (pack (2 ^ 28) (nats k.share.val.val)).length = 322560 := by rw [pack_length, size_28, hl]
  simp only [shareBytes, List.append_assoc] at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bytes_take, ← e, List.take_left' lg]
  · have : (bytes x)[2082]? = some (byte k.party) := by rw [← e, List.getElem?_append_right lg.le, lg]; rfl
    simp only [bytes, List.getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨a, ha, hb⟩ := this
    rw [ha, byte_injective hb]
  · rw [← bytes_length, ← e]; simp only [List.length_append, lg, lp, bytes_length, hp]; simp; omega
  · have : (bytes x).getLast? = some (if k.mark then 1 else 0) := by
      rw [← e]; simp only [← List.append_assoc, List.getLast?_concat]
    simp only [bytes, List.getLast?_map, Option.map_eq_some_iff] at this
    obtain ⟨a, ha, hb⟩ := this
    rw [ha]; cases hm : k.mark <;> simp only [hm] at hb
    · exact Or.inl (congrArg _ (byte_injective (by rw [hb]; rfl : byte a = byte 0#u8)))
    · exact Or.inr (congrArg _ (byte_injective (by rw [hb]; rfl : byte a = byte 1#u8)))
  · rw [bytes_take, bytes_drop, ← e, ← List.append_assoc, List.drop_left' (by simp [lg]), List.take_left' lp]
    have := fields_pack (range_lt hl (limbs_range hy))
    rw [size_28, hl] at this
    rw [this]; exact limbs_range hy

theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp)
theorem zero_spec (x : Slice U8) : key.zero x ⦃ r => r.val = if AllZero x.val then 1 else 0 ⦄ := by
  have run : key.zero_loop ⟨0#usize, x.len⟩ x 0#u8 ⦃ s => (s.val = 0 ↔ AllZero x.val) ⦄ := by
    unfold key.zero_loop
    refine index_loop _ (fun k s => (s.val = 0 ↔ AllZero (x.val.take k))) _ _ _ _ (by simp) (by simp [AllZero]) ?_ ?_
    · intro i it it' s hi e h
      have hi' : i.val < x.val.length := by simpa using hi
      simp only [key.zero_loop.body, e, bind_tc_ok, lift]
      step as ⟨b, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, h, List.take_add_one, List.getElem?_eq_getElem hi', hb]
      simp only [AllZero, Option.toList_some, List.mem_append, List.mem_singleton]
      exact ⟨fun c b m => m.elim (c.1 b) (· ▸ c.2), fun c => ⟨fun b m => c b (.inl m), c _ (.inr rfl)⟩⟩
    · intro it it' s e h
      simp only [key.zero_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold key.zero
  step with run as ⟨s, hs⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  have lt : s.val < 256 := by scalar_tac
  have c : (UScalar.cast .U16 s).val = s.val := by scalar_tac
  rw [hr, core.num.U16.wrapping_sub_val_eq, c, Nat.shiftRight_eq_div_pow]
  simp only [UScalar.size, UScalarTy.numBits, show (1#u16).val = 1 from rfl]
  split
  · have := hs.2 ‹_›; omega
  · have := mt hs.1 ‹_›; omega
theorem partly_erased_spec (k : key.KeyShare) (ok : ShareOk k) : key.partly_erased k ⦃ b => (¬ b ↔ Unerased k) ⦄ := by
  obtain ⟨⟨-, -, hN⟩, -, -, -, hl⟩ := ok
  have := usize_big
  have run (n : Usize) (hn : n.val = k.group.parties.val) (e : U16) : key.partly_erased_loop ⟨0#usize, n⟩ k.group k.party k.share
      k.pair_keys k.coin_key k.order k.committee k.origin k.mark e ⦃ r => (r.val = 0 ↔ e.val = 0 ∧
      ∀ j < n.val, j + 1 ≠ k.party.val → ¬ AllZero ((k.pair_keys.val.val.drop (32 * j)).take 32)) ⦄ := by
    unfold key.partly_erased_loop
    refine index_loop _ (fun i r => (r.val = 0 ↔ e.val = 0 ∧
      ∀ j < i, j + 1 ≠ k.party.val → ¬ AllZero ((k.pair_keys.val.val.drop (32 * j)).take 32))) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' s hi q h
      simp only [key.partly_erased_loop.body, q, bind_tc_ok, lift, key.KeyShare.impl.party, key.KeyShare.impl.pair_keys,
        pads.PAIR_KEY, zz_get]
      step as ⟨i1, e1⟩
      have c : (UScalar.cast .Usize k.party).val = k.party.val := by scalar_tac
      split
      · rename_i ne
        have ne : i.val + 1 ≠ k.party.val := fun p => by
          rw [bne_iff_ne] at ne; exact ne (UScalar.eq_of_val_eq (by omega))
        step with piece_spec k.pair_keys.val.deref 32#usize i
          (by rw [Slice.length, deref_val, hl]; show 32 * _ ≤ _; omega) (by omega) as ⟨p, hp⟩
        step with zero_spec p as ⟨z, hz⟩
        refine ⟨_, rfl, ?_⟩
        rw [hp, deref_val] at hz
        rw [UScalar.val_or, Nat.or_eq_zero_iff, h, hz, Nat.forall_lt_succ_right, and_assoc]
        simp [ne]
      · rename_i eq
        have eq : i.val + 1 = k.party.val := by
          rw [bne_iff_ne, not_not] at eq; rw [← c, ← eq, e1]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [h, Nat.forall_lt_succ_right]
        simp [eq]
    · intro it it' s q h
      simp only [key.partly_erased_loop.body, q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  unfold key.partly_erased key.KeyShare.impl.coin_key key.KeyShare.impl.group
  have full (a : Str 32#usize) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
    .ok a.to_slice := rfl
  simp only [zz_get, bind_tc_ok, full, lift]
  step with zero_spec as ⟨a, ha⟩
  step with zero_spec as ⟨e, he⟩
  have c : (UScalar.cast .Usize k.group.parties).val = k.group.parties.val := by scalar_tac
  step with run _ c (a ||| e) as ⟨r, hr⟩
  simp only [core.hint.black_box, ct.open, bind_tc_ok]
  refine (spec_ok _).2 ?_
  rw [bne_iff_ne, not_not, show r = 0#u16 ↔ r.val = 0 from ⟨congrArg _, fun q => UScalar.eq_of_val_eq q⟩, hr, c, UScalar.val_or,
    Nat.or_eq_zero_iff, ha, he, to_slice_val, to_slice_val, Unerased, and_assoc]
  simp
/-- The bytes of a share in range give its fields. -/
theorem fields_of_bytes {k k' : key.KeyShare} (ok : ShareOk k) (ok' : ShareOk k') (h : shareBytes k = shareBytes k') :
    groupBytes k.group = groupBytes k'.group ∧ k.party.val = k'.party.val ∧ k.pair_keys.val.val = k'.pair_keys.val.val ∧
    k.coin_key.val.val = k'.coin_key.val.val ∧ k.order.val = k'.order.val ∧ k.committee.val = k'.committee.val ∧
    k.origin.val = k'.origin.val := by
  have g : groupBytes k.group = groupBytes k'.group := by
    simp only [shareBytes, List.append_assoc] at h
    exact (List.append_inj h (by rw [groupBytes_length, groupBytes_length])).1
  simp only [shareBytes] at h
  obtain ⟨h, -⟩ := List.append_inj' h (by simp)
  obtain ⟨h, origin⟩ := List.append_inj' h (by simp)
  obtain ⟨h, committee⟩ := List.append_inj' h (by simp)
  obtain ⟨h, order⟩ := List.append_inj' h (by simp)
  obtain ⟨h, coin⟩ := List.append_inj' h (by simp)
  obtain ⟨h, pairs⟩ := List.append_inj' h (by rw [bytes_length, bytes_length, ok.2.2.2.2, ok'.2.2.2.2, (groupBytes_sizes g).2])
  obtain ⟨h, -⟩ := List.append_inj h (by simp [groupBytes_length])
  have party := congrArg Fin.val (List.cons.inj (List.append_inj' h rfl).2).1
  have order := congrArg number order
  have a : k.order.val < 256 ^ 8 := by scalar_tac
  have b : k'.order.val < 256 ^ 8 := by scalar_tac
  rw [number_le, number_le, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at order
  exact ⟨g, party, bytes_injective pairs, bytes_injective coin, order, bytes_injective committee, bytes_injective origin⟩
theorem unerased_of_bytes {k k' : key.KeyShare} (ok : ShareOk k) (ok' : ShareOk k') (h : shareBytes k = shareBytes k') (d : Unerased k) :
    Unerased k' := by
  obtain ⟨g, a, b, c, -, e, -⟩ := fields_of_bytes ok ok' h
  unfold Unerased at d ⊢
  rwa [← (groupBytes_sizes g).2, ← a, ← b, ← c, ← e]
theorem last_test {r : key.KeyShare} {x : Bytes} (ok : ShareOk r) (e : shareBytes r = x) : (do
    let b ← key.partly_erased r
    if b then Result.ok (core.result.Result.Err Abort.Malformed) else Result.ok (core.result.Result.Ok r)) ⦃ out => match out with
    | .Ok k => ShareOk k ∧ Unerased k ∧ shareBytes k = x
    | .Err e => e = .Malformed ∧ ∀ k, ShareOk k → Unerased k → shareBytes k ≠ x ⦄ := by
  step with partly_erased_spec r ok as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun k hk u h => hb.2 (unerased_of_bytes hk ok (h.trans e.symm) u) ‹_›⟩
  · exact (spec_ok _).2 ⟨ok, hb.1 ‹_›, e⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem share_decode_spec (x : Slice U8) : key.KeyShare.decode x ⦃ out => match out with
    | .Ok k => ShareOk k ∧ Unerased k ∧ shareBytes k = bytes x.val
    | .Err e => e = .Malformed ∧ ∀ k, ShareOk k → Unerased k → shareBytes k ≠ bytes x.val ⦄ := by
  have := usize_big
  unfold key.KeyShare.decode pads.PAIR_KEY
  step as ⟨a, ea⟩
  step as ⟨at', eat⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun k hk _ h => ?_⟩
    have := (shareBytes_parts hk h).2.2.1
    scalar_tac
  have long : 2083 ≤ x.val.length := by scalar_tac
  step as ⟨b, eb⟩
  step as ⟨s, es, ls⟩
  have es' : s.val = x.val.take 2082 := by rw [es, eb]; simp [List.slice]
  step as ⟨r, hr⟩
  rcases r with g | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ⟨hr.1, fun k hk _ h => hr.2 k.group hk.1 ?_⟩
    rw [es']; exact (shareBytes_parts hk h).1
  obtain ⟨hg, eg⟩ := hr
  rw [es'] at eg
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨c, ec⟩
  step as ⟨p, ep⟩
  step as ⟨d, ed⟩
  step as ⟨kat, ekat⟩
  have same : ∀ k, ShareOk k → shareBytes k = bytes x.val → 1 ≤ p.val ∧ p.val ≤ g.parties.val ∧
      x.val.length = 2083 + 322560 + 32 * g.parties.val + 32 + 137 ∧
      (x.val.getLast? = some 0#u8 ∨ x.val.getLast? = some 1#u8) := fun k hk h => by
    obtain ⟨h1, h2, h3, h4, -⟩ := shareBytes_parts hk h
    have e1 := (groupBytes_sizes (h1.trans eg.symm)).2
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h2
    have e2 : p = k.party := by rw [ep, ← h2]; simp [ec]
    rw [e2, ← e1]; exact ⟨hk.2.1, hk.2.2.1, h3, h4⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun k hk _ h => by have := same k hk h; scalar_tac⟩
  rename_i hp1
  split
  · exact (spec_ok _).2 ⟨rfl, fun k hk _ h => by have := same k hk h; scalar_tac⟩
  rename_i hp2
  have hN : g.parties.val ≤ 128 := hg.2.2
  step as ⟨n, en⟩
  have en' : n.val = g.parties.val := by scalar_tac
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨tl, etl⟩
  step as ⟨i11, e11⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun k hk _ h => by have := same k hk h; scalar_tac⟩
  have len : x.val.length = 2083 + 322560 + 32 * g.parties.val + 32 + 137 := by scalar_tac
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  have last : x.val.getLast? = some i14 := by
    have : x.val.length - 1 = i13.val := by scalar_tac
    rw [List.getLast?_eq_getElem?, this, List.getElem?_eq_getElem (by scalar_tac), e14]
  split
  · refine (spec_ok _).2 ⟨rfl, fun k hk _ h => ?_⟩
    have := (same k hk h).2.2.2
    rw [last] at this
    rcases this with e | e <;> (rw [Option.some.injEq] at e; subst e; scalar_tac)
  rename_i hm1
  step as ⟨s1, es1, l1⟩
  have es1' : s1.val = (x.val.drop 2083).take 322560 := by
    rw [es1, List.slice, ekat, eat, ea, ed]
  have l1' : s1.val.length = 322560 := by scalar_tac
  step as ⟨deg, edeg⟩
  step as ⟨r1, hr1⟩
  rcases r1 with v | e
  swap
  · simp only [bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ⟨hr1.1, fun k hk _ h => hr1.2 ?_⟩
    rw [es1']; exact (shareBytes_parts hk h).2.2.2.2
  obtain ⟨ev, hv⟩ := hr1
  simp only [bind_tc_ok, zz_new, zz_mut, Array.to_slice_mut, lift]
  step as ⟨t1, et1⟩
  step as ⟨i18, e18⟩
  step as ⟨cat, ecat⟩
  step as ⟨t2, et2⟩
  step as ⟨tail, etail⟩
  have hxl : x.len.val = x.val.length := by simp
  have e2 : kat.val = 2083 + 322560 := by rw [ekat, eat, ea, ed]
  have ecat' : cat.val = kat.val + 32 * g.parties.val := by rw [ecat, e18, et1, hxl, len, e2]; omega
  have etail' : tail.val = cat.val + 32 := by rw [etail, et2, hxl, len, ecat']; omega
  have cl : cat.val ≤ tail.val ∧ tail.val + 137 = x.val.length := by omega
  step as ⟨s3, es3, l3⟩
  step as ⟨s4, es4⟩
  step as ⟨i21, e21⟩
  step as ⟨s6, es6, l6⟩
  step as ⟨s7, es7⟩
  step as ⟨i22, e22⟩
  step as ⟨i23, e23⟩
  step as ⟨s9, es9, l9⟩
  step as ⟨s10, es10⟩
  step as ⟨i24, e24⟩
  step as ⟨i25, e25⟩
  step as ⟨s12, es12, l12⟩
  step as ⟨s13, es13⟩
  step as ⟨s14, es14, l14⟩
  step as ⟨w, ew⟩
  step as ⟨i28, e28⟩
  step as ⟨i29, e29⟩
  have l3' : s3.val.length = 32 := by rw [es3]; simp [List.slice]; omega
  have l6' : s6.val.length = 8 := by rw [es6]; simp [List.slice]; omega
  have l9' : s9.val.length = 64 := by rw [es9]; simp [List.slice]; omega
  have l12' : s12.val.length = 64 := by rw [es12]; simp [List.slice]; omega
  have lw : w.val.length = 32 * g.parties.val := by rw [ew, es14]; simp [List.slice]; omega
  have lv : v.val.val.length = 92160 := by simpa using congrArg List.length ev
  have hlast : x.val.length - 1 = tail.val + 136 := by omega
  have i28v : i28.val = tail.val + 136 := by rw [e28, hxl]; omega
  have h13 : i13.val = i28.val := by rw [e13, i28v, hxl]; omega
  have h29 : i29 = i14 := by rw [e29, e14]; congr 1; exact h13.symm
  have h14 : i14.val ≤ 1 := by have := hm1; simp only [gt_iff_lt, not_lt] at this; exact this
  have p1 : 1 ≤ p.val := by have := hp1; simp only [not_lt] at this; exact this
  have p2 : p.val ≤ g.parties.val := by have := hp2; simp only [gt_iff_lt, not_lt] at this; exact this
  refine last_test ?_ ?_
  · exact ⟨hg, p1, p2, exists_limbs lv hv, by simpa using lw⟩
  have pk := pack_fields (m := 2 ^ 28) (n := 92160) (x := bytes s1.val) (by rw [size_28, bytes_length, l1'])
    (by rw [size_28, show 92160 * 28 = 8 * (bytes s1.val).length by rw [bytes_length, l1'], pow_mul]; exact number_lt _)
  rw [size_28, ← ev] at pk
  have mk : (if decide (i29 = 1#u8) = true then (1 : Fin 256) else 0) = byte (x.val[tail.val + 136]'(by omega)) := by
    have e' : x.val[tail.val + 136]'(by omega) = i14 := by rw [← h29, e29]; congr 1; exact i28v.symm
    rw [e', h29]
    rcases (by omega : i14.val = 0 ∨ i14.val = 1) with h | h
    · have : i14 = 0#u8 := UScalar.eq_of_val_eq (by simp [h])
      subst this; rfl
    · have : i14 = 1#u8 := UScalar.eq_of_val_eq (by simp [h])
      subst this; rfl
  have ord : le 8 (core.num.U64.from_le_bytes ((Array.repeat 8#usize 0#u8).from_slice s7)).val = bytes s6.val := by
    rw [u64_from_le, Array.from_slice_val _ _ (by rw [es7]; exact l6'), es7, ← l6', ← bytes_length, le_number]
  have hp' : p = x.val[2082]'(by omega) := by rw [ep]; congr 1
  have split (a b : ℕ) (h : a ≤ b) (hb : b ≤ x.val.length) : x.val.drop a = x.val.slice a b ++ x.val.drop b := by
    simp only [List.slice]
    conv_lhs => rw [← List.take_append_drop (b - a) (x.val.drop a)]
    rw [List.drop_drop, Nat.add_sub_cancel' h]
  have whole : x.val = x.val.take 2082 ++ [x.val[2082]'(by omega)] ++ x.val.slice 2083 kat.val ++ x.val.slice kat.val cat.val ++
      x.val.slice cat.val tail.val ++ x.val.slice tail.val (tail.val + 8) ++ x.val.slice (tail.val + 8) (tail.val + 72) ++
      x.val.slice (tail.val + 72) (tail.val + 136) ++ [x.val[tail.val + 136]'(by omega)] := by
    conv_lhs => rw [← List.take_append_drop 2082 x.val, List.drop_eq_getElem_cons (show 2082 < x.val.length by omega),
      split 2083 kat.val (by omega) (by omega), split kat.val cat.val (by omega) (by omega),
      split cat.val tail.val (by omega) (by omega), split tail.val (tail.val + 8) (by omega) (by omega),
      split (tail.val + 8) (tail.val + 72) (by omega) (by omega), split (tail.val + 72) (tail.val + 136) (by omega) (by omega),
      List.drop_eq_getElem_cons (show tail.val + 136 < x.val.length by omega), List.drop_of_length_le (by omega : x.val.length ≤ tail.val + 136 + 1)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append]
  have s1e : s1.val = x.val.slice 2083 kat.val := by rw [es1', List.slice, e2]
  simp only [shareBytes, eg, pk, ew, mk, ord, hp', s1e]
  rw [Array.from_slice_val _ _ (by rw [es4]; exact l3'), Array.from_slice_val _ _ (by rw [es10]; exact l9'),
    Array.from_slice_val _ _ (by rw [es13]; exact l12'), es4, es10, es13, es3, es6, es9, es12, es14, e21, e22, e23, e24, e25]
  conv_rhs => rw [whole]
  simp only [bytes_append, List.append_assoc]; rfl
@[step] theorem report_spec (o : U64) (c : Str 64#usize) (g : key.GroupKey) (h : Str 64#usize) :
    key.report o c g h ⦃ y => bytes y.val = le 8 o.val ++ bytes c.val ++ groupBytes g ++ bytes h.val ⦄ := by
  have := usize_big
  unfold key.report
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  have : (Array.to_slice (core.num.U64.to_le_bytes o)).val.length = 8 := by simp
  step as ⟨o1, e1⟩
  · simp [alloc.vec.Vec.with_capacity]; omega
  have l1 : o1.val.length = 8 := by simp [e1, alloc.vec.Vec.with_capacity]
  have : c.to_slice.val.length = 64 := by simp
  step as ⟨o2, e2⟩
  have l2 : o2.val.length = 72 := by simp [e2, l1]
  step as ⟨v, ev⟩
  have lv : v.deref.val.length = 2082 := by rw [deref_val, ← bytes_length, ev, groupBytes_length]
  step as ⟨o3, e3⟩
  have : h.to_slice.val.length = 64 := by simp
  step as ⟨o4, e4⟩
  simp [e4, e3, e2, e1, alloc.vec.Vec.with_capacity, deref_val, ev, u64_to_le]
end Keys

theorem keys : Keys := ⟨Keys.group_encode_spec, Keys.group_decode_spec, Keys.share_encode_spec, fun k =>
  ⟨by unfold key.KeyShare.report; exact Keys.report_spec _ _ _ _, by simp [key.KeyShare.set_mark], by simp [key.KeyShare.marked]⟩,
  fun g i s p c o h h' => by simp [key.KeyShare.new], Keys.share_decode_spec, Keys.zero_spec⟩
end Refine.Graupel
