import Refine.GlazeSamples.Statement.Load
import Refine.GlazeLasting.Proof.Store.Returns
/-! # The form, sizes, tags and the parts of a store -/
noncomputable section
namespace Refine.GlazeSamples.Load
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_samples Classical
open GlazeLasting (ZQ AreZ unpackZ Arith.Laws sameList_u8 unpackZ_length)
open GlazeLasting.Store (tag sec_new sec_deref sec_deref_mut zero_new zero_deref zero_deref_mut cast_one slice_bytes two_bytes tag_length)
open GlazeJoined (cut)
open Store (signed small side record owner size)

theorem form_eq : params.Form.SAMPLES = ⟨2#u8, 32#usize, 39#usize, Array.make 2#usize [6#usize, 5#usize]⟩ := by unfold params.Form.SAMPLES; rfl
theorem degree : params.DEGREE.val = 256 := by simp [params.DEGREE]
theorem columns : params.COLUMNS.val = 20 := by simp [params.COLUMNS]
@[step] theorem long_spec : params.Form.long params.Form.SAMPLES ⦃ r => r.val = 9984 ⦄ := by
  rw [form_eq]; unfold params.Form.long; have := degree; step*
@[step] theorem keyed_spec : params.Form.keyed params.Form.SAMPLES ⦃ r => r.val = 8192 ⦄ := by
  rw [form_eq]; unfold params.Form.keyed; have := degree; step*
@[step] theorem dealt_spec : params.Form.dealt params.Form.SAMPLES ⦃ r => r.val = 143360 ⦄ := by
  rw [form_eq]; unfold params.Form.dealt; have := degree; step*
@[step] theorem digit_spec : params.Form.digit params.Form.SAMPLES ⦃ r => r.val = 11 ⦄ := by
  have := usize_big
  rw [form_eq]; unfold params.Form.digit
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ha : a.val = 6 := by rw [ha]; rfl
  have hb : b.val = 5 := by rw [hb]; rfl
  step*
@[step] theorem bytes_spec : params.Form.bytes params.Form.SAMPLES ⦃ r => r.val = [2#u8, 32#u8, 39#u8, 6#u8, 5#u8] ⦄ := by
  have c (x : Usize) (y : U8) (h : x.val = y.val) : UScalar.cast .U8 x = y := by scalar_tac
  rw [form_eq]; unfold params.Form.bytes; simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [c _ 32#u8 rfl, c _ 39#u8 rfl, c a 6#u8 (by rw [ha]; rfl), c b 5#u8 (by rw [hb]; rfl)]; rfl
@[step] theorem read_form (b : Slice U8) : params.Form.read b ⦃ r => r = if b.val = [2#u8, 32#u8, 39#u8, 6#u8, 5#u8] then some params.Form.SAMPLES else none ⦄ := by
  unfold params.Form.read
  step as ⟨a, ha⟩
  have e : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 b a = ok (decide (b.val = a.val)) := by
    unfold Slice.Insts.CoreCmpPartialEqArray.eq; exact sameList_u8 _ _
  rw [e, ha]; by_cases h : b.val = [2#u8, 32#u8, 39#u8, 6#u8, 5#u8] <;> simp [h]
@[step] theorem head_spec : store.HEAD ⦃ r => r.val = 200 ⦄ := by unfold store.HEAD; step*
theorem tag_spec (own : Std.Array U8 32#usize) (l m : Slice U8) (s : String) (hl : bytes l.val = Glaze.label s) (ll : l.val.length < 2 ^ 10) :
    store.tag own l m ⦃ r => bytes r.val = tag (bytes own.val) s (bytes m.val) ⦄ := GlazeLasting.Store.tag_spec own l m s hl ll
theorem record_length (σ : Store) (k) : (σ.record k).length = 36 := by simp [record, tag_length]
theorem record_spec {s σ} (h : IsStore s σ) (marks : U32) : store.record s.own_key.val s.name s.party marks ⦃ r => bytes r.val = σ.record marks.val ⦄ := by
  have := usize_big
  have t : store.TAG.val = 32 := by simp [store.TAG]
  unfold store.record store.MARKS_BYTES
  simp only [zero_new, zero_deref_mut, zero_deref, lift, bind_tc_ok]
  step as ⟨i, _⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun a ha => ?_
  have la : a.val.length = 64 := by simp [ha]
  step as ⟨b, hb⟩
  have lb : b.val.length = 65 := by simp [hb, la]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun c hc => spec_bind (extend_spec _ _ (by simp; omega)) fun d hd => ?_
  have ld : d.val.length = 4 := by simp [hd]
  refine spec_bind (tag_spec _ _ _ "glaze-samples/marks" (by simp only [Array.val_to_slice, Array.make_val]; decide) (by simp)) fun e he => ?_
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun f hf => ?_
  obtain ⟨-, h1, -, h2⟩ := h.strings
  simp only [hf, hd, he, hc, hb, ha, deref_val, bytes_append, Array.val_to_slice, with_capacity_val, List.nil_append, u32_to_le, record, h1, h2, ← h.numbers.1, ← cast_one]
  rfl
theorem owner_spec (key : Std.Array U8 64#usize) (a b c : Usize) : store.owner params.Form.SAMPLES key (Array.make 3#usize [a, b, c]) ⦃ r =>
    bytes r.val = owner (bytes key.val) a.val b.val c.val ⦄ := by
  have := usize_big
  unfold store.owner
  simp only [lift, bind_tc_ok]
  step as ⟨f, hf⟩
  step as ⟨o, ho⟩
  have lo : o.val.length = 5 := by simp [ho, hf]
  step as ⟨o1, h1⟩
  have l1 : o1.val.length = 69 := by simp [h1, lo]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨o2, h2⟩
  simp only [h2, h1, ho, hf, hx, hy, hz, bytes_append, Array.val_to_slice, Array.make_val, owner, ← cast_one, List.append_assoc]
  rfl
theorem cut_at (w n : ℕ) (b : Common.Bytes) (i) (h : i < (cut w n b).length) : (cut w n b)[i] = (b.drop (w * i)).take w := by simp [cut]
theorem cut_length (w n : ℕ) (b : Common.Bytes) : (cut w n b).length = n := by simp [cut]

theorem byte_cast (y : U8) : (UScalar.hcast .I32 y).val = y.val := by
  have : y.val < 256 := by scalar_tac
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem or_bytes (x w : I32) (a b : ℕ) (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) (hx : x.val = a) (hw : w.val = (b * 2 ^ 8 : ℕ)) : (x ||| w).val = (a + b * 2 ^ 8 : ℕ) := by
  have nat (u : I32) (n : ℕ) (h : u.val = n) : u.bv.toNat = n := by
    have h' : u.bv.toInt = n := by rw [IScalar.bv_toInt_eq, h]
    have : u.bv.toNat < 2 ^ 32 := u.bv.isLt
    have := u.hBounds
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have e : (x.bv ||| w.bv).toNat = a + b * 2 ^ 8 := by
    rw [BitVec.toNat_or, nat x a hx, nat w _ hw, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]
  show (x.bv ||| w.bv).toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; show _ < 2 ^ 32; omega), e]
theorem set_get {α} [Inhabited α] (g : List α) (c k : ℕ) (x : α) (h : c < g.length) : (g.set c x)[k]! = if k = c then x else g[k]! := by
  split
  · next q => rw [q, getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · next q => rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
theorem get_small_spec (b : Slice U8) (bits : Usize) (off : U64) (half n : ℕ) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 16) (hh : half = 2 ^ (bits.val - 1)) (lb : b.val.length = 2 * n) :
    store.get_small b bits off ⦃ v o => v.val.length = n ∧ (o.val = 0 ↔ off.val = 0 ∧ (small half n (bytes b.val)).isSome) ∧
      ∀ y ∈ small half n (bytes b.val), v.val.map (·.val) = y ⦄ := by
  have := usize_big; have := b.property
  have h15 : half ≤ 2 ^ 15 := hh ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have two : 2 ^ bits.val = 2 * half := by rw [hh, ← pow_succ', Nat.sub_add_cancel h1]
  set D : ℕ → ℕ := fun c => number (((bytes b.val).drop (2 * c)).take 2) with hD
  have dd : (cut 2 n (bytes b.val)).map number = (List.range n).map D := by simp only [cut, hD, List.map_map]; rfl
  unfold store.get_small
  step as ⟨m, hm⟩
  have hm : m.val = n := by simp at hm; omega
  step as ⟨v, hv⟩
  simp only [sec_new, sec_deref, bind_tc_ok]
  have lv : v.val.length = n := by rw [hv, List.length_replicate, hm]
  unfold store.get_small_loop
  refine index_loop _ (fun k (x : U64 × alloc.vec.Vec I32) => x.2.val.length = n ∧ (∀ c < k, x.2.val[c]!.val = (D c : ℤ) - half) ∧ (x.1.val = 0 ↔ off.val = 0 ∧ ∀ c < k, D c < 2 * half))
    _ _ _ _ (by simp) ⟨lv, by simp, by simp⟩ ?_ ?_
  · intro c it it' ⟨o, g⟩ hc e ⟨lg, I, J⟩
    have hc : c.val < n := by simpa [lv] using hc
    dsimp only at lg I J
    simp only [store.get_small_loop.body, e, bind_tc_ok, lift, sec_deref_mut]
    step as ⟨i1, m1⟩
    step as ⟨y, hy⟩
    step as ⟨i3, m3⟩
    step as ⟨i4, m4⟩
    step as ⟨z, hz⟩
    have y8 : y.val < 2 ^ 8 := by scalar_tac
    have z8 : z.val < 2 ^ 8 := by scalar_tac
    step as ⟨w, hw⟩
    have ew : w.val = (z.val * 2 ^ 8 : ℕ) := by
      rw [hw, byte_cast, Int.shiftLeft_eq]; push_cast
      exact Int.bmod_eq_of_le (by simp [I32.size, I32.numBits]; omega) (by simp [I32.size, I32.numBits]; omega)
    have dg : (UScalar.hcast .I32 y ||| w).val = (D c.val : ℕ) := by
      rw [or_bytes _ _ _ _ y8 z8 (byte_cast y) ew, hD]
      dsimp only
      rw [two_bytes _ _ (by omega), hy, hz]
      simp only [show i1.val = 2 * c.val by omega, show i4.val = 2 * c.val + 1 by omega]
    have d16 : D c.val < 2 ^ 16 := by have := or_bytes _ _ _ _ y8 z8 (byte_cast y) ew; omega
    generalize UScalar.hcast .I32 y ||| w = value at dg
    step as ⟨t, ht⟩
    step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    step as ⟨_, back, _, hb⟩
    subst hb
    have eu : u.val = half := by
      rw [hu, hk, Int.shiftLeft_eq, one_mul, show (2 : ℤ) ^ (bits.val - 1) = half by rw [hh]; norm_cast]
      exact Int.bmod_eq_of_le (by simp [I32.size, I32.numBits] <;> omega) (by simp [I32.size, I32.numBits]; omega)
    have et : (IScalar.hcast .U64 t).val = D c.val / (2 * half) := by
      have le : D c.val / (2 * half) ≤ D c.val := Nat.div_le_self ..
      rw [IScalar.hcast_val_eq, ht, dg, shr_eq, show (2 : ℤ) ^ bits.val = (2 * half : ℕ) by rw [← two]; norm_cast, ← Int.natCast_div]
      generalize D c.val / (2 * half) = q at le
      rw [Int.emod_eq_of_lt (by omega) (by simp; omega)]; rfl
    refine ⟨_, rfl, by simpa using lg, fun q hq => ?_, ?_⟩
    · simp only [alloc.vec.Vec.set_val_eq]
      rw [set_get _ _ _ _ (by omega)]
      split
      · next s =>
        rw [s, core.num.I32.wrapping_sub, IScalar.wrapping_sub_val_eq, dg, eu]
        exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
      · exact I q (by omega)
    · have : 0 < half := by rw [hh]; positivity
      rw [UScalar.val_or, Nat.or_eq_zero_iff, J, et, Nat.forall_lt_succ_right, Nat.div_eq_zero_iff, and_assoc]
      exact and_congr_right fun _ => and_congr_right fun _ => by omega
  · intro it it' ⟨o, g⟩ e ⟨lg, I, J⟩
    simp only [store.get_small_loop.body, e, bind_tc_ok, spec_ok]
    simp only [vec_len_val, lv] at I J lg
    refine ⟨_, rfl, lg, by rw [J, small, dd]; simp, fun y hy => ?_⟩
    simp only [small, dd, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hy
    rw [← hy.2]
    refine List.ext_getElem (by simpa using lg) fun c h1 h2 => ?_
    have := I c (by simpa using h2)
    rw [getElem!_pos g.val c (by simpa using h1)] at this
    simpa using this
theorem signed_spec (x y z : U8) : (UScalar.hcast .I32 (core.num.U32.from_le_bytes (Array.make 4#usize [0#u8, x, y, z])) >>> 8#i32 : Result I32) ⦃ r => r.val = signed [byte x, byte y, byte z] ⦄ := by
  have : x.val < 256 := by scalar_tac
  have : y.val < 256 := by scalar_tac
  have : z.val < 256 := by scalar_tac
  step as ⟨r, hr⟩
  have n : number [byte x, byte y, byte z] = x.val + 256 * y.val + 65536 * z.val := by simp [number, Nat.ofDigits_cons]; omega
  have n' : number (bytes [0#u8, x, y, z]) = 256 * (x.val + 256 * y.val + 65536 * z.val) := by simp [bytes, number, Nat.ofDigits_cons]; omega
  rw [hr, UScalar.hcast_val_eq, u32_from_le, Array.make_val, n', shr_eq, signed, n, Int.bmod_def]
  simp only [IScalarTy.I32_numBits_eq]
  split_ifs <;> omega
variable [Arith.Laws]
theorem get_spec (b : Slice U8) (off : U64) (lb : b.val.length = 734208) :
    store.get params.Form.SAMPLES b off ⦃ v o => (o.val = 0 ↔ off.val = 0 ∧ (side (bytes b.val)).isSome) ∧
      ∀ y ∈ side (bytes b.val), v.1.val.map (·.val) = y.long ∧ AreZ v.2.val y.joined ⦄ := by
  have := usize_big; have := columns
  set D : ℕ → ℤ := fun c => signed (((bytes b.val).drop (3 * c)).take 3) with hD
  unfold store.get
  step as ⟨l, hl⟩
  have : params.COLUMNS.val * l.val = 199680 := by rw [hl, columns]
  step as ⟨m, hm⟩
  step as ⟨v, hv⟩
  simp only [sec_new, sec_deref, bind_tc_ok, lift]
  have lv : v.val.length = 199680 := by rw [hv, List.length_replicate]; omega
  unfold store.get_loop
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec I32) => x.val.length = 199680 ∧ ∀ c < k, x.val[c]!.val = D c)
    (fun x => x.val.length = 199680 ∧ ∀ c < 199680, x.val[c]!.val = D c) _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_) ?_
  · intro c it it' g hc e ⟨lg, I⟩
    have hc : c.val < 199680 := by rw [← lv]; simpa using hc
    simp only [store.get_loop.body, e, bind_tc_ok, lift, sec_deref_mut]
    step as ⟨i1, m1⟩
    step as ⟨x, hx⟩
    step as ⟨i2, m2⟩
    step as ⟨i3, m3⟩
    step as ⟨y, hy⟩
    step as ⟨i4, m4⟩
    step as ⟨i5, m5⟩
    step as ⟨z, hz⟩
    step with signed_spec x y z as ⟨r, hr⟩
    step as ⟨_, back, _, hb⟩
    subst hb
    refine ⟨_, rfl, by simpa using lg, fun q hq => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    rw [set_get _ _ _ _ (by omega)]
    split
    · next s =>
      rw [s, hr, hD]
      dsimp only
      rw [← bytes_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), hx, hy, hz]
      simp only [show i1.val = 3 * c.val by omega, show i3.val = 3 * c.val + 1 by omega, show i5.val = 3 * c.val + 1 + 1 by omega]
      rfl
    · exact I q (by omega)
  · intro it it' g e ⟨lg, I⟩
    simp only [store.get_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, lg, by rwa [vec_len_val, lv] at I⟩
  rintro g ⟨lg, I⟩
  step as ⟨i, hi⟩
  rw [vec_len_val, lg] at hi
  step as ⟨s, hs, ls⟩
  step as ⟨k, hk⟩
  step with GlazeLasting.Arith.unpack_masked_spec s k (by simp only [Slice.length] at *; omega) as ⟨j, past, _, u1, u2⟩
  rw [hs, bytes_drop, hk, show i.val = 599040 by omega] at u1 u2
  refine ⟨by rw [UScalar.val_or, Nat.or_eq_zero_iff, u1, side, Option.isSome_map], fun y hy => ?_⟩
  simp only [side, Option.mem_def, Option.map_eq_some_iff] at hy
  obtain ⟨w, ew, rfl⟩ := hy
  refine ⟨List.ext_getElem (by rw [List.length_map, List.length_map, cut_length, lg]) fun c h1 h2 => ?_, u2 w ew⟩
  rw [List.length_map] at h1
  have := I c (by omega)
  rw [getElem!_pos g.val c h1] at this
  rw [List.getElem_map, List.getElem_map, cut_at, this]
@[step] theorem part_spec : store.part params.Form.SAMPLES ⦃ r => r.val = 734208 ⦄ := by
  have := usize_big; have := columns
  unfold store.part
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have : a.val * b.val = 599040 := by rw [ha, hb, columns]
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  omega
theorem size_spec (n : Usize) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 32) : store.Store.size params.Form.SAMPLES n ⦃ r => r.val = size n.val ⦄ := by
  have := usize_big; have := columns
  have t : store.TAG.val = 32 := by simp [store.TAG]
  unfold store.Store.size
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  have y : m.val = 1468456 := by omega
  have : i.val * m.val ≤ 31 * 1468456 := by rw [y]; omega
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  step as ⟨u, hu⟩
  rw [y, hi] at hz
  rw [size]; omega
end Refine.GlazeSamples.Load
