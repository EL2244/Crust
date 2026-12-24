import Refine.RangeKeys.Proof.Loops
import Refine.Nilas.Proof.Strings
/-! # Values at 23 bits -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (field number_take_succ)

theorem le_snoc (m T : ℕ) : le (m + 1) T = le m T ++ [Fin.ofNat 256 (T / 256 ^ m)] := by simp [le, List.range_succ]
theorem le_add_mul (m T c : ℕ) : le m (T + 256 ^ m * c) = le m T := by
  refine List.map_congr_left fun i hi => Fin.ext ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (List.mem_range.1 hi)
  show (T + 256 ^ (i + d + 1) * c) / 256 ^ i % 256 = T / 256 ^ i % 256
  rw [show 256 ^ (i + d + 1) * c = 256 ^ i * (256 * (256 ^ d * c)) by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]
theorem byte_cast8 {ty : UScalarTy} (x : UScalar ty) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val :=
  Fin.ext (UScalar.cast_val_eq .U8 x)
theorem pow_split {m b t : ℕ} (h : 8 * m + b = t) : 2 ^ t = 256 ^ m * 2 ^ b := by
  rw [← h, pow_add, pow_mul]; norm_num
/-- The number whose digits at 23 bits are the first k values. -/
def upTo (l : List ℕ) (k : ℕ) : ℕ := Nat.ofDigits (2 ^ 23) (l.take k)
theorem upTo_succ (l : List ℕ) (k : ℕ) (h : k < l.length) : upTo l (k + 1) = upTo l k + 2 ^ (23 * k) * l[k]! := by
  rw [upTo, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, Nat.ofDigits_append, List.length_take,
    min_eq_left h.le, pow_mul, upTo]
  simp [h]
theorem upTo_lt (l : List ℕ) (hl : ∀ i : ℕ, l[i]! < 2 ^ 23) (k : ℕ) (h : k ≤ l.length) : upTo l k < 2 ^ (23 * k) := by
  induction k with
  | zero => simp [upTo]
  | succ k ih =>
    have := hl k
    rw [upTo_succ l k h, Nat.mul_succ, pow_add]
    have := ih (by omega)
    nlinarith
theorem upTo_digit (l : List ℕ) (hl : ∀ i : ℕ, l[i]! < 2 ^ 23) (i k : ℕ) (hi : i < k) (h : k ≤ l.length) :
    upTo l k / 2 ^ (23 * i) % 2 ^ 23 = l[i]! := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [upTo_succ l k h, Nat.add_comm]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt c
      rw [show 2 ^ (23 * (i + d + 1)) * l[i + d + 1]! = 2 ^ (23 * i) * (2 ^ 23 * (2 ^ (23 * d) * l[i + d + 1]!)) by ring,
        Nat.mul_add_div (by positivity), Nat.mul_add_mod, ih c (by omega)]
    · rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (upTo_lt l hl i (by omega)), Nat.add_zero,
        Nat.mod_eq_of_lt (hl i)]
theorem val_lt (v : Vals) (i : ℕ) : (v.map ZMod.val)[i]! < 2 ^ 23 := by
  by_cases h : i < v.length
  · have := ZMod.val_lt v[i]
    simp only [getElem!_pos (v.map ZMod.val) i (by simpa using h), List.getElem_map]
    exact this.trans (by decide)
  · simp [h]
theorem map_val_fq {l : List U32} (h : Red l) : (fq l).map ZMod.val = nats l := by
  simp only [fq, nats, List.map_map]
  exact List.map_congr_left fun x hx => val_cast (h x hx)
theorem pack_eq (v : Vals) : pack v = le (packedLen v.length) (upTo (v.map ZMod.val) v.length) := by
  rw [pack, upTo, List.take_of_length_le (by simp)]

@[simp] theorem pack_length (v : Vals) : (pack v).length = packedLen v.length := by simp [pack]
theorem unpack_pack (v : Vals) : unpack (pack v) v.length = .ok v := by
  have lt := upTo_lt _ (val_lt v) v.length (by simp)
  have e : number (pack v) = upTo (v.map ZMod.val) v.length := by
    rw [pack_eq, number_le, Nat.mod_eq_of_lt]
    refine lt.trans_le ?_
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold packedLen; omega)
  have f : ∀ i < v.length, field 23 (pack v) i = (v[i]!).val := fun i hi => by
    rw [field, e, upTo_digit _ (val_lt v) i _ hi (by simp)]; simp [hi]
  rw [unpack, if_pos ⟨pack_length v, fun i hi => by rw [f i hi]; exact ZMod.val_lt _, e ▸ lt⟩]
  congr 1
  refine list_ext! (by simp) fun i hi => ?_
  have hi' : i < v.length := by simpa using hi
  rw [range_map_get _ hi', f i hi', ZMod.natCast_zmod_val]

@[step] theorem packed_spec (n : Usize) (h : 23 * n.val + 7 ≤ Usize.max) : wire.packed n ⦃ r => r.val = packedLen n.val ⦄ := by
  unfold wire.packed packedLen
  step*

theorem put_inner (out : alloc.vec.Vec U8) (held : U64) (bits : I32) (pre : Bytes) (T t m : ℕ)
    (h1 : bytes out.val = pre ++ le m T) (h2 : held.val = T / 256 ^ m) (h3 : 8 * m + bits.val = t) (h4 : 0 ≤ bits.val)
    (hc : pre.length + t / 8 ≤ Usize.max) :
    wire.put_values_loop0_loop0 out held bits ⦃ o h b => ∃ m : ℕ, bytes o.val = pre ++ le m T ∧ h.val = T / 256 ^ m ∧
      8 * m + b.val = t ∧ 0 ≤ b.val ∧ b.val < 8 ⦄ := by
  unfold wire.put_values_loop0_loop0
  refine loop.spec_decr_nat (fun s => s.2.2.val.toNat)
    (fun s : alloc.vec.Vec U8 × U64 × I32 => ∃ m : ℕ, bytes s.1.val = pre ++ le m T ∧ s.2.1.val = T / 256 ^ m ∧
      8 * m + s.2.2.val = t ∧ 0 ≤ s.2.2.val)
    _ _ _ ?_ ⟨m, h1, h2, h3, h4⟩
  rintro ⟨o, h, b⟩ ⟨m, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  have hl : o.val.length = pre.length + m := by simpa using congrArg List.length h1
  unfold wire.put_values_loop0_loop0.body
  split
  · have h8 : 8 ≤ b.val := by scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨o1, e1⟩
    step as ⟨g, e2, _⟩
    step as ⟨b1, e3⟩
    refine ⟨⟨m + 1, ?_, ?_, by push_cast; omega, by omega⟩, by omega⟩
    · rw [e1, bytes_append, h1, le_snoc, List.append_assoc, bytes_cons, byte_cast8, h2]; rfl
    · rw [e2, Nat.shiftRight_eq_div_pow, h2, Nat.div_div_eq_div_mul, pow_succ 256 m]
  · exact (WP.spec_ok _).2 ⟨m, h1, h2, h3, h4, by scalar_tac⟩

@[step] theorem put_values_spec (out : alloc.vec.Vec U8) (v : Slice U32) (hv : Red v.val)
    (h : out.val.length + packedLen v.val.length ≤ Usize.max) :
    wire.put_values out v ⦃ r => bytes r.val = bytes out.val ++ pack (fq v.val) ⦄ := by
  unfold wire.put_values wire.put_values_loop0
  have hl : ∀ i : ℕ, (nats v.val)[i]! < 2 ^ 23 := fun i => by rw [nats_get]; exact (hv.get i).trans (by decide)
  unfold packedLen at h
  have lv : v.len.val = v.val.length := Slice.len_val v
  have big := usize_big
  dsimp only
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  unfold packedLen at hd
  step as ⟨e, he⟩
  rw [alloc.vec.Vec.reserve, if_pos (by omega), bind_tc_ok]
  let I (k : ℕ) (s : alloc.vec.Vec U8 × U64 × I32) : Prop := ∃ m : ℕ, bytes s.1.val = bytes out.val ++ le m (upTo (nats v.val) k) ∧
    s.2.1.val = upTo (nats v.val) k / 256 ^ m ∧ 8 * m + s.2.2.val = (23 * k : ℕ) ∧ 0 ≤ s.2.2.val ∧ s.2.2.val < 8
  apply spec_bind (index_loop _ I (I v.val.length) 0#usize v.len (out, 0#u64, 0#i32) (by simp)
    ⟨0, by simp [le], by simp [upTo], by simp, by simp, by simp⟩ ?_ ?_)
  · rintro ⟨o, g, b⟩ ⟨m, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    have lo : o.val.length = out.val.length + m := by simpa using congrArg List.length h1
    rw [pack_eq, map_val_fq hv, fq_length]
    show WP.spec (ite _ _ _) _
    split
    · have : 0 < b.val := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨o1, e1⟩
      rw [e1, bytes_append, h1, show packedLen v.val.length = m + 1 by unfold packedLen; omega, le_snoc, List.append_assoc,
        bytes_cons, byte_cast8, h2]; rfl
    · have : b.val ≤ 0 := by scalar_tac
      exact (WP.spec_ok _).2 (by rw [h1, show packedLen v.val.length = m by unfold packedLen; omega])
  · rintro k it it' ⟨o, g, b⟩ hk hn ⟨m, h1, h2, h3, h4, h5⟩
    have hk' : k.val < v.val.length := by simpa using hk
    dsimp only at h1 h2 h3 h4 h5
    unfold wire.put_values_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨x, ex⟩
    simp only [lift, bind_tc_ok]
    step as ⟨y, ey, _⟩
    have hx : x.val = (nats v.val)[k.val]! := by rw [nats_get]; simp [ex, hk']
    have hx' := hx ▸ hl k.val
    have sp := pow_split (show 8 * m + b.val.toNat = 23 * k.val by omega)
    have pb : 2 ^ b.val.toNat ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ey' : y.val = x.val * 2 ^ b.val.toNat := by
      rw [ey, Nat.shiftLeft_eq]
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show x.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by rw [U64.size_eq]; nlinarith)]
    have lt := upTo_lt _ hl k.val (by simpa using hk'.le)
    have hg : g.val < 2 ^ b.val.toNat := by rw [h2]; exact Nat.div_lt_of_lt_mul (sp ▸ lt)
    have up := upTo_succ (nats v.val) k.val (by simpa using hk')
    rw [sp, ← hx, mul_assoc] at up
    step as ⟨b1, eb⟩
    apply spec_bind (put_inner o (g ||| y) b1 (bytes out.val) (upTo (nats v.val) (k.val + 1)) (23 * (k.val + 1)) m
      (by rw [up, le_add_mul, h1]) (by rw [Scalar.or_high hg ey', up, Nat.add_mul_div_left _ _ (by positivity), h2, mul_comm])
      (by push_cast at h3 ⊢; omega) (by omega) (by simp; omega))
    rintro ⟨o1, g1, b2⟩ hr
    exact (WP.spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' ⟨o, g, b⟩ hn hs
    unfold wire.put_values_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

theorem get_inner (x : Slice U8) (held : U64) (bits : I32) (a : Usize) (t : ℕ)
    (h1 : 8 * a.val = t + bits.val) (h2 : held.val = number ((bytes x.val).take a.val) / 2 ^ t) (h3 : 0 ≤ bits.val)
    (h4 : bits.val < 31) (h5 : a.val ≤ x.val.length) (hc : t + 23 ≤ 8 * x.val.length) :
    wire.get_values_loop0_loop0 x held bits a ⦃ h b c => 8 * c.val = t + b.val ∧
      h.val = number ((bytes x.val).take c.val) / 2 ^ t ∧ 23 ≤ b.val ∧ b.val < 31 ∧ c.val ≤ x.val.length ⦄ := by
  unfold wire.get_values_loop0_loop0
  refine loop.spec_decr_nat (fun s => (31 - s.2.1.val).toNat)
    (fun s : U64 × I32 × Usize => 8 * s.2.2.val = t + s.2.1.val ∧ s.1.val = number ((bytes x.val).take s.2.2.val) / 2 ^ t ∧ 0 ≤ s.2.1.val ∧
      s.2.1.val < 31 ∧ s.2.2.val ≤ x.val.length) _ _ _ ?_ ⟨h1, h2, h3, h4, h5⟩
  rintro ⟨h, b, c⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5 ⊢
  unfold wire.get_values_loop0_loop0.body
  split
  · have h23 : b.val < 23 := by scalar_tac
    have hc' : c.val < x.val.length := by omega
    step as ⟨u, eu⟩
    simp only [lift, bind_tc_ok]
    step as ⟨y, ey, _⟩
    have hu : u.val < 2 ^ 8 := u.hBounds
    have pb : 2 ^ b.val.toNat ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ey' : y.val = u.val * 2 ^ b.val.toNat := by
      rw [ey, Nat.shiftLeft_eq]
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show u.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by rw [U64.size_eq]; nlinarith)]
    have sp : 256 ^ c.val = 2 ^ t * 2 ^ b.val.toNat := by
      rw [← pow_add, show 256 = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; omega
    have lt := number_lt ((bytes x.val).take c.val)
    rw [List.length_take, bytes_length, min_eq_left h5, sp] at lt
    have hg : h.val < 2 ^ b.val.toNat := by rw [h2]; exact Nat.div_lt_of_lt_mul lt
    step as ⟨c1, ec⟩
    step as ⟨b1, eb⟩
    refine ⟨by omega, ?_, by omega, by omega, by omega, by omega⟩
    rw [Scalar.or_high hg ey', ec, number_take_succ _ _ (by simpa using hc'), sp, mul_left_comm,
      Nat.add_mul_div_left _ _ (by positivity), h2, eu]
    simp [bytes]
  · exact (WP.spec_ok _).2 ⟨h1, h2, by scalar_tac, h4, h5⟩

theorem field_of_take (x : Bytes) (c k b : ℕ) (h : 8 * c = 23 * k + b) (hb : 23 ≤ b) (hc : c ≤ x.length) :
    number (x.take c) / 2 ^ (23 * k) % 2 ^ 23 = field 23 x k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  have e : number x = number (x.take c) + 2 ^ (23 * k) * (2 ^ 23 * (2 ^ d * number (x.drop c))) := by
    conv_lhs => rw [← List.take_append_drop c x, number, List.map_append, Nat.ofDigits_append, List.length_map,
      List.length_take, min_eq_left hc, show 256 ^ c = 2 ^ (8 * c) by rw [pow_mul]; norm_num, h]
    simp only [number]; ring
  rw [field, e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

@[step] theorem get_values_spec (x : Slice U8) (n : Usize) (h : 23 * n.val + 7 ≤ Usize.max) :
    wire.get_values x n ⦃ r => match r with
      | .Ok v => unpack (bytes x.val) n.val = .ok (fq v.val) ∧ Red v.val ∧ v.val.length = n.val
      | .Err k => unpack (bytes x.val) n.val = .error k ⦄ := by
  unfold wire.get_values wire.get_values_loop0
  step as ⟨p, hp⟩
  split
  · have : x.val.length ≠ packedLen n.val := by scalar_tac
    exact (WP.spec_ok _).2 (by simp [unpack, this])
  have hl : x.val.length = packedLen n.val := by scalar_tac
  have hl' := hl
  unfold packedLen at hl'
  let J (k : ℕ) (v : alloc.vec.Vec U32) (good : Bool) : Prop := v.val.length = k ∧
    (∀ i < k, (v.val[i]!).val = field 23 (bytes x.val) i) ∧ (good = true ↔ ∀ i < k, field 23 (bytes x.val) i < q)
  apply spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × U64 × I32 × Usize × Bool) => J k s.1 s.2.2.2.2 ∧
      8 * s.2.2.2.1.val = (23 * k : ℕ) + s.2.2.1.val ∧ s.2.1.val = number ((bytes x.val).take s.2.2.2.1.val) / 2 ^ (23 * k) ∧
      0 ≤ s.2.2.1.val ∧ s.2.2.1.val < 8 ∧ s.2.2.2.1.val ≤ x.val.length)
    (fun s : alloc.vec.Vec U32 × U64 × Bool => J n.val s.1 s.2.2 ∧ s.2.1.val = number (bytes x.val) / 2 ^ (23 * n.val))
    0#usize n (alloc.vec.Vec.with_capacity U32 n, 0#u64, 0#i32, 0#usize, true) (by simp)
    ⟨⟨rfl, by simp, by simp⟩, by simp, by simp [number], by simp, by simp, by simp⟩ ?_ ?_)
  · rintro ⟨v, g, good⟩ ⟨⟨j1, j2, j3⟩, hg⟩
    dsimp only at j1 j2 j3 hg
    have z : g = 0#u64 ↔ number (bytes x.val) < 2 ^ (23 * n.val) := by
      rw [← Nat.div_eq_zero_iff_lt (by positivity), ← hg]
      exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
    show WP.spec (ite _ _ _) _
    split
    · split
      · rename_i c1 c2
        refine (WP.spec_ok _).2 ⟨?_, red_of_get fun i hi => ?_, j1⟩
        · rw [unpack, if_pos ⟨by simpa using hl, j3.1 c1, z.1 c2⟩, fq_eq_map j1 fun i hi => by rw [j2 i hi]]
        · rw [j2 i (j1 ▸ hi)]; exact j3.1 c1 i (j1 ▸ hi)
      · rename_i c1 c2
        exact (WP.spec_ok _).2 (if_neg fun c => c2 (z.2 c.2.2))
    · rename_i c1
      exact (WP.spec_ok _).2 (if_neg fun c => c1 (j3.2 c.2.1))
  · rintro k it it' ⟨v, g, b, a, good⟩ hk hn ⟨⟨j1, j2, j3⟩, h1, h2, h3, h4, h5⟩
    dsimp only at j1 j2 j3 h1 h2 h3 h4 h5
    unfold wire.get_values_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    apply spec_bind (get_inner x g b a (23 * k.val) h1 h2 h3 (by omega) h5 (by omega))
    rintro ⟨g1, b1, a1⟩ ⟨m1, m2, m3, m4, m5⟩
    have ef := field_of_take (bytes x.val) a1.val k.val b1.val.toNat (by omega) (by omega) (by simpa using m5)
    have ev : (UScalar.cast .U32 (g1 &&& 8388607#u64)).val = field 23 (bytes x.val) k.val := by
      rw [UScalar.cast_val_eq, UScalar.val_and, ← ef, ← m2]
      have : g1.val &&& 8388607 = g1.val % 2 ^ 23 := Nat.and_two_pow_sub_one_eq_mod g1.val 23
      simp only [UScalarTy.numBits, UScalar.ofNatCore_val_eq] at this ⊢
      omega
    have hQ := Refine.Mldsa.Q_val
    have fin : ∀ good1 : Bool, (good1 = true ↔ good = true ∧ field 23 (bytes x.val) k.val < q) →
        (do let values1 ← alloc.vec.Vec.push v (UScalar.cast .U32 (g1 &&& 8388607#u64))
            let held2 ← g1 >>> 23#i32
            let bits2 ← b1 - 23#i32
            ok (cont (it', values1, held2, bits2, a1, good1))) ⦃
          (r : ControlFlow (Span × alloc.vec.Vec U32 × U64 × I32 × Usize × Bool) (alloc.vec.Vec U32 × U64 × Bool)) =>
          ∃ s', r = cont (it', s') ∧ J (k.val + 1) s'.1 s'.2.2.2.2 ∧
            8 * s'.2.2.2.1.val = (23 * (k.val + 1) : ℕ) + s'.2.2.1.val ∧
            s'.2.1.val = number ((bytes x.val).take s'.2.2.2.1.val) / 2 ^ (23 * (k.val + 1)) ∧
            0 ≤ s'.2.2.1.val ∧ s'.2.2.1.val < 8 ∧ s'.2.2.2.1.val ≤ x.val.length ⦄ := by
      intro good1 hgood
      step as ⟨v1, e1⟩
      step as ⟨g2, e2, _⟩
      step as ⟨b2, e3⟩
      refine ⟨_, rfl, ⟨by simp [e1, j1], fun i hi => ?_, ?_⟩, by push_cast at m1 ⊢; omega, ?_,
        by dsimp only; omega, by dsimp only; omega, m5⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
        · rw [← j2 i c, e1]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (j1 ▸ c)]
        · rw [← ev, e1]; simp [← j1]
      · rw [hgood, j3, Nat.forall_lt_succ_right]
      · dsimp only
        rw [e2, Nat.shiftRight_eq_div_pow, m2, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ]
    show WP.spec (lift _ >>= _) _
    simp only [lift, bind_tc_ok]
    split
    · simp only [bind_tc_ok]
      exact fin false (by simp only [Bool.false_eq_true, false_iff, not_and, not_lt, q_val]; intro; scalar_tac)
    · simp only [bind_tc_ok]
      exact fin good ⟨fun c => ⟨c, by rw [q_val]; scalar_tac⟩, fun c => c.1⟩
  · rintro it it' ⟨v, g, b, a, good⟩ hn ⟨j, h1, h2, h3, h4, h5⟩
    dsimp only at j h1 h2 h3 h4 h5
    unfold wire.get_values_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, j, ?_⟩
    rw [h2, List.take_of_length_le (by simp; omega)]

end Refine.RangeKeys
