import Sylvanite.Gen.Tokens.B64
import Sylvanite.Proof.Impl.Tokens.Bytes
import Sylvanite.Proof.Math.Tokens.Base64
/-! b64.rs. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

def aboveB (k x v : BitVec 32) : BitVec 32 := (k - x) >>> 8 &&& v
def withinB (lo hi c s : BitVec 32) : BitVec 32 := aboveB lo c 255 &&& ~~~aboveB hi c 255 &&& (c - s)

@[step] theorem above_spec (k x v : U32) : b64.above k x v ⦃ r => r.bv = aboveB k.bv x.bv v.bv ⦄ := by
  unfold b64.above
  step*
  show i2.bv &&& v.bv = _
  rw [i2_post, show i1.bv = i.bv >>> 8 from i1_post1, i_post]; rfl

@[step] theorem within_spec (lo hi c s : U32) :
    b64.within lo hi c s ⦃ r => r.bv = withinB lo.bv hi.bv c.bv s.bv ⦄ := by
  unfold b64.within
  simp only [lift, bind_tc_ok]
  step*
  show i.bv &&& ~~~i1.bv &&& (c.bv - s.bv) = _
  rw [i_post, i1_post]; rfl

theorem digit_all : ∀ n < 64, let x := BitVec.ofNat 32 n
    (x + 65 + aboveB 25 x 6 + aboveB 62 x 49 - aboveB 51 x 75 - aboveB 61 x 13).setWidth 8 = b64Digit n := by
  decide +kernel

@[step] theorem digit_spec (y : U32) : b64.digit y ⦃ r => r.bv = b64Digit y.val ⦄ := by
  unfold b64.digit
  step as ⟨x, hx⟩
  simp only [lift, bind_tc_ok]
  step*
  have hx : x.val = y.val % 64 := by rw [hx]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have e : x.bv = BitVec.ofNat 32 (y.val % 64) := by rw [← hx]; simp
  rw [← digit_mod, ← digit_all _ (Nat.mod_lt _ (by decide))]
  show (x.bv + 65 + i1.bv + i3.bv - i4.bv - i6.bv).setWidth 8 = _
  rw [i1_post, i3_post, i4_post, i6_post, ← e]; rfl

theorem value_all : ∀ b : BitVec 8, let c := b.setWidth 32
    (withinB 64 90 c 65 ||| withinB 96 122 c 71 ||| withinB 47 57 c 252 ||| withinB 44 45 c 239 |||
      withinB 94 95 c 32).toNat = b64Value b := by
  decide +kernel

@[step] theorem value_spec (b : U8) : b64.value b ⦃ r => r.val = b64Value b.bv ⦄ := by
  unfold b64.value
  simp only [lift, bind_tc_ok]
  step*
  rw [← value_all]
  show (i.bv ||| i1.bv ||| i2.bv ||| i4.bv ||| i6.bv).toNat = _
  rw [i_post, i1_post, i2_post, i4_post, i6_post]; rfl

theorem or_shift (a b k : ℕ) (hb : b < 2 ^ k) (ha : a % 2 ^ k = 0) : a ||| b = a + b := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  exact (Nat.two_pow_add_eq_or_of_lt hb c).symm

@[step] theorem put_spec (out : alloc.vec.Vec U8) (a b c : U8) (h : out.length + 4 ≤ Usize.max) :
    b64.put out a b c ⦃ r => bytesV r.val = bytesV out.val ++ b64Group a.bv b.bv c.bv ∧
      r.length = out.length + 4 ⦄ := by
  unfold b64.put
  step*
  · rw [out1_post]; simp; scalar_tac
  · rw [out2_post, out1_post]; simp; scalar_tac
  · rw [out3_post, out2_post, out1_post]; simp; scalar_tac
  have : a.val < 256 ∧ b.val < 256 ∧ c.val < 256 := by scalar_tac
  have e1 : i1.val = a.val * 2 ^ 16 := by rw [i1_post, i_post]; simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; omega
  have e3 : i3.val = b.val * 2 ^ 8 := by rw [i3_post, i2_post]; simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; omega
  have e5 : i5.val = c.val := by scalar_tac
  have e : x.val = a.val * 2 ^ 16 + b.val * 2 ^ 8 + c.val := by
    rw [x_post, UScalar.val_or, i4_post, UScalar.val_or, e1, e3, e5,
      or_shift (a.val * 2 ^ 16) _ 16 (by omega) (by omega), or_shift _ _ 8 (by omega) (by omega)]
  refine ⟨?_, by simp [alloc.vec.Vec.length, r_post, out3_post, out2_post, out1_post]⟩
  simp only [r_post, out3_post, out2_post, out1_post, bytesV_app, bytesV_cons, bytesV_nil, i7_post, i9_post,
    i11_post, i12_post, i6_post, i8_post, i10_post, e, Nat.shiftRight_eq_div_pow, b64Group, UScalar.bv_toNat]
  simp

theorem drop3 (l : List U8) (i : ℕ) (h : i + 2 < l.length) :
    l.drop i = l[i] :: l[i + 1] :: l[i + 2] :: l.drop (i + 3) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
    List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega)]

@[step] theorem encode_spec (b : Slice U8) (h : 4 * ((b.length + 2) / 3) ≤ Usize.max) :
    b64.encode b ⦃ r => bytesV r.val = b64 (bytesV b.val) ⦄ := by
  unfold b64.encode
  have : b64.encode_loop b (alloc.vec.Vec.new U8) 0#usize ⦃ o i => i.val ≤ b.length ∧ b.length < i.val + 3 ∧
      3 * o.length = 4 * i.val ∧ bytesV o.val ++ b64 (bytesV (b.val.drop i.val)) = b64 (bytesV b.val) ⦄ := by
    unfold b64.encode_loop
    apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U8 × Usize) => b.length - p.2.val)
      (fun p => p.2.val ≤ b.length ∧ 3 * p.1.length = 4 * p.2.val ∧
        bytesV p.1.val ++ b64 (bytesV (b.val.drop p.2.val)) = b64 (bytesV b.val))
    · rintro ⟨o, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold b64.encode_loop.body
      step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [← h3, drop3 _ i.val (by scalar_tac), out1_post, i8_post, i3_post, i5_post, i7_post]
      simp only [bytesV_cons, b64, i4_post, i6_post, List.append_assoc]
    · simp
  step with this as ⟨o, i, h1, h2, h3, h4⟩
  have hs : ∀ (l : List U8) (k : ℕ) (x : U8), bytesV (l.set k x) = (bytesV l).set k x.bv :=
    fun _ _ _ => List.map_set
  have hl : (bytesV o.val).length = o.len.val := by simp
  step as ⟨d, hd⟩
  split
  · step*
    rw [← h4, List.drop_eq_getElem_cons (by scalar_tac), List.drop_eq_getElem_cons (i := i.val + 1) (by scalar_tac),
      List.drop_eq_nil_of_le (by scalar_tac), index_mut_back_post, alloc.vec.Vec.set_val_eq, hs, out1_post, i6_post, ← hl,
      List.set_append_right _ _ (by omega)]
    simp [b64, b64Group, i3_post, i5_post, i4_post]
  · step as ⟨d', hd'⟩
    split
    · step as ⟨x, hx⟩
      step as ⟨o1, g1, g2⟩
      step as ⟨k, hk⟩
      step as ⟨_, back, _, hb⟩
      subst hb
      step as ⟨k', hk'⟩
      have : (o1.set k 61#u8).length = o1.length := by simp
      step as ⟨_, back', _, hb'⟩
      rw [← h4, List.drop_eq_getElem_cons (by scalar_tac), List.drop_eq_nil_of_le (by scalar_tac), hb',
        alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, hs, hs, g1, hk, hk', ← hl,
        List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
      simp [b64, b64Group, hx]
    · simp only [WP.spec_ok]
      rw [← h4, List.drop_eq_nil_of_le (by scalar_tac)]; simp [b64]

@[step] theorem loose_spec (s : Slice U8) : b64.loose s ⦃ r => bytesV r.val = loose (bytesV s.val) ⦄ := by
  unfold b64.loose b64.loose_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U8 × Usize) => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ 4 * p.1.val.length = 3 * p.2.val ∧
      bytesV p.1.val ++ loose (bytesV (s.val.drop p.2.val)) = loose (bytesV s.val))
  · rintro ⟨o, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold b64.loose_loop.body
    step*
    · rw [out1_post]; simp; scalar_tac
    · rw [out2_post, out1_post]; simp; scalar_tac
    · have l3 : out3.val.length = o.val.length + 3 := by simp [out3_post, out2_post, out1_post]
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have v1 := value_lt i3.bv; have v2 := value_lt i7.bv; have v3 := value_lt i12.bv; have v4 := value_lt i17.bv
      have e5 : i5.val = b64Value i3.bv * 2 ^ 18 := by
        rw [i5_post, i4_post]; simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; omega
      have e9 : i9.val = b64Value i7.bv * 2 ^ 12 := by
        rw [i9_post, i8_post]; simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; omega
      have e14 : i14.val = b64Value i12.bv * 2 ^ 6 := by
        rw [i14_post, i13_post]; simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; omega
      have e : x.val = b64Value i3.bv * 2 ^ 18 + b64Value i7.bv * 2 ^ 12 + b64Value i12.bv * 2 ^ 6 +
          b64Value i17.bv := by
        rw [x_post, UScalar.val_or, i15_post, UScalar.val_or, i10_post, UScalar.val_or, e5, e9, e14, i18_post,
          or_shift (b64Value i3.bv * 2 ^ 18) _ 18 (by omega) (by omega),
          or_shift _ (b64Value i12.bv * 2 ^ 6) 12 (by omega) (by omega), or_shift _ _ 6 (by omega) (by omega)]
      have b1 : i20.bv = BitVec.ofNat 8 (x.val / 2 ^ 16) :=
        bv_of_val (by rw [i20_post, UScalar.cast_val_eq, i19_post, Nat.shiftRight_eq_div_pow]; rfl)
      have b2 : i22.bv = BitVec.ofNat 8 (x.val / 2 ^ 8) :=
        bv_of_val (by rw [i22_post, UScalar.cast_val_eq, i21_post, Nat.shiftRight_eq_div_pow]; rfl)
      have b3 : i23.bv = BitVec.ofNat 8 x.val := bv_of_val (by rw [i23_post, UScalar.cast_val_eq]; rfl)
      rw [← h3, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), drop3 _ (i.val + 1) (by scalar_tac),
        out3_post, out2_post, out1_post, i24_post]
      simp only [bytesV_app, bytesV_cons, bytesV_nil, b1, b2, b3, e, loose, looseGroup]
      simp [i3_post, i7_post, i12_post, i17_post, i6_post, i11_post, i16_post]
    · rw [← h3]
      have : (bytesV (s.val.drop i.val)).length < 4 := by simp; scalar_tac
      have := length_loose (bytesV (s.val.drop i.val))
      have e : loose (bytesV (s.val.drop i.val)) = [] := List.length_eq_zero_iff.1 (by omega)
      rw [e, List.append_nil]
  · simp

/-- `decode` returns `b` exactly if the string is the encoding of `b`. -/
@[step] theorem decode_spec (s : Slice U8) : b64.decode s ⦃ r => match r with
    | none => ∀ b, bytesV s.val ≠ b64 b
    | some v => bytesV s.val = b64 (bytesV v.val) ⦄ := by
  unfold b64.decode
  dsimp only
  have hp : (if s.len < 4#usize then Result.ok 0#usize else do
      let i ← s.len - 2#usize
      let i1 ← Slice.index_usize s i
      let b ← sylvanite_ct.public_bool (i1 = 61#u8)
      if b then Result.ok 2#usize else
        let i2 ← s.len - 1#usize
        let i3 ← Slice.index_usize s i2
        let b1 ← sylvanite_ct.public_bool (i3 = 61#u8)
        if b1 then Result.ok 1#usize else Result.ok 0#usize) ⦃ p => p.val = pads (bytesV s.val) ⦄ := by
    have q : ∀ (k : ℕ) (u : Usize) (hu : u.val < s.val.length), u.val = k →
        ((bytesV s.val)[k]! = 61 ↔ s.val[u.val] = 61#u8) := by
      rintro _ u hu rfl
      rw [bytesV_get, getElem!_pos s.val _ hu]
      exact ⟨U8.bv_eq_imp_eq _ _, fun e => e ▸ rfl⟩
    unfold pads
    rw [bytesV_len]
    split
    · simp only [WP.spec_ok]; rw [if_pos (by scalar_tac)]; rfl
    · rw [if_neg (show ¬ s.val.length < 4 by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨x, hx⟩
      step as ⟨b, hb⟩
      simp only [q (s.val.length - 2) i (by scalar_tac) (by scalar_tac), ← hx]
      split
      · simp_all
      · step as ⟨j, hj⟩
        step as ⟨y, hy⟩
        step as ⟨c, hc⟩
        simp only [q (s.val.length - 1) j (by scalar_tac) (by scalar_tac), ← hy]
        split <;> simp_all
  step with hp as ⟨p, hp'⟩
  step as ⟨a, ha⟩
  have la : a.val.length = 3 * (s.val.length / 4) := by
    rw [← bytesV_len, ha, length_loose, bytesV_len]
  have lp : p.val ≤ 2 ∧ (s.val.length < 4 → p.val = 0) := by
    rw [hp', pads, bytesV_len]; split_ifs <;> omega
  step as ⟨n, hn⟩
  step as ⟨t, ht, lt⟩
  step with to_vec_spec as ⟨o, ho⟩
  have eo : bytesV o.val = guess (bytesV s.val) := by
    rw [ho, ht, guess, ← ha, ← hp', bytesV_len, ← bytesV_take, hn]; simp [List.slice]
  have d : ∀ v : alloc.vec.Vec U8, v.deref.val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have lo : o.deref.length = n.val := by rw [Slice.length, d, ho]; scalar_tac
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  rw [d] at hb hv
  split
  · simp only [WP.spec_ok]; simp_all
  · simp only [WP.spec_ok]
    intro x e
    rename_i hne
    rw [hb, hv, eo, e, guess_b64] at hne
    simp at hne

end Sylvanite.Impl.Tok
