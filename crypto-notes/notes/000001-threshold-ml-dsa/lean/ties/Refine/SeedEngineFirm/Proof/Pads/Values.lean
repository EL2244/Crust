import Refine.SeedEngineFirm.Proof.Pads.Raw
import Refine.SeedEngine.Proof.Pads.Short
/-! # The values of the streams of pads -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256 pad)
open Refine.Mldsa (st read cshakeHead Gives)
open Start Reader
namespace Pads

/-- Byte i of a stream, in bytes that begin it. -/
theorem byte_at {b : Slice U8} {t : Tape} {n : ℕ} (h : bytes b.val = read t 0 n) (i : ℕ) (hi : i < b.val.length) : (b.val[i]).val = (t i).val := by
  have hn : b.val.length = n := by rw [← bytes_length, h, read_length]
  rw [← bytes_getD hi, h, getD_read _ _ _ _ (by omega), Nat.zero_add]
theorem number_read (t : Tape) (i n : ℕ) : number (read t i (n + 1)) = (t i).val + 256 * number (read t (i + 1) n) := by
  rw [show n + 1 = 1 + n by omega, read_add, show read t i 1 = [t i] by simp [Refine.Mldsa.read], List.singleton_append, number_cons]
theorem number_read_zero (t : Tape) (i : ℕ) : number (read t i 0) = 0 := by simp [Refine.Mldsa.read, number]
theorem cast_byte (x : U8) : (UScalar.cast .U32 x).val = x.val := by scalar_tac
/-- The top bit stays clear only if the value lies under the end. -/
theorem over_step {o x e e1 o' : U32} (he : e1.val + 1 = e.val) (h1 : e.val < 2 ^ 31) (h2 : x.val < 2 ^ 31)
    (ho : o' = o ||| core.num.U32.wrapping_sub e1 x) (h : o'.val < 2 ^ 31) : o.val < 2 ^ 31 ∧ x.val < e.val := by
  have := Scalar.top_of_sub (x := e1) (y := x) (k := 31) rfl (by omega) h2
  have l1 : o.val ≤ o'.val := by rw [ho, UScalar.val_or]; exact Nat.left_le_or
  have l2 : (core.num.U32.wrapping_sub e1 x).val ≤ o'.val := by rw [ho, UScalar.val_or]; exact Nat.right_le_or
  refine ⟨by omega, by_contra fun c => ?_⟩
  rw [if_pos (by omega), Nat.shiftRight_eq_div_pow] at this
  change (UScalar.wrapping_sub e1 x).val ≤ _ at l2
  omega
theorem tens_spec (W : Words64) (bs : Slice U8) (out : Slice U32) (t : Tape) (n : ℕ) (h : bytes bs.val = read t 0 n) (e : Usize)
    (he : e.val ≤ out.val.length) (hb : 4 * ((e.val + 2) / 3) ≤ bs.val.length) : firm.pads.values_loop0 ⟨0#usize, e⟩ bs out 0#u32 ⦃ r o =>
      r.val.length = out.val.length ∧ ∀ i < e.val, (r.val[i]!).val = ten t i ∧ (o.val < 2 ^ 31 → ten t i < 1021) ⦄ := by
  unfold firm.pads.values_loop0
  have hm := usize_max W
  have := bs.property
  refine index_loop _ (fun k (q : Slice U32 × U32) => q.1.val.length = out.val.length ∧
    ∀ i < k, (q.1.val[i]!).val = ten t i ∧ (q.2.val < 2 ^ 31 → ten t i < 1021)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e' ⟨h1, h2⟩
    dsimp only at h1 h2
    have hp := SeedEngine.Proof.Pads.mod_val
    simp only [firm.pads.values_loop0.body, e', bind_tc_ok]
    step*
    have l4 : b.val.length = 4 := by scalar_tac
    have g : ∀ k (hk : k < 4), (b.val[k]).val = (t (4 * (i.val / 3) + k)).val := fun k hk => by
      rw [← byte_at h _ (by omega)]; simp [b_post, List.slice, i2_post, i1_post]
    have e10 : i10 = core.num.U32.from_le_bytes (Array.make 4#usize [i6, i7, i8, i9]) := Scalar.ueq i10_post
    have v : i14.val = ten t i.val := by
      rw [ten, i14_post, UScalar.val_and, i13_post, e10, u32_from_le, i12_post, i11_post, Nat.shiftRight_eq_div_pow,
        show (1023#u32 : U32).val = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      congr 2
      simp only [Array.make_val, bytes_cons, bytes_nil, number_cons, number_read, number_read_zero, byte_val, i6_post, i7_post, i8_post, i9_post,
        g _ (by omega : 0 < 4), g _ (by omega : 1 < 4), g _ (by omega : 2 < 4), g _ (by omega : 3 < 4)]
      simp [number, Nat.add_assoc]
    have w : i16 = i14 := by simp [i16_post, out1_post]
    refine ⟨_, rfl, by simp [out1_post, h1], fun j hj => ?_⟩
    have st := fun c => over_step (o := o) (x := i14) (e := fp.MOD) (e1 := i15) (o' := over1) (by omega) (by omega)
      (by rw [v, ten]; omega) (by rw [← w, ← i17_post]; exact UScalar.eq_of_val_eq over1_post) c
    by_cases c : j = i.val
    · subst c; exact ⟨by simp [out1_post, h1, ← v]; rw [List.getElem?_set_self (by omega)]; rfl, fun c => by rw [← v, ← hp]; exact (st c).2⟩
    · obtain ⟨k1, k2⟩ := h2 j (by omega)
      exact ⟨by rw [← k1]; simp [out1_post, List.getElem!_eq_getElem?_getD, Ne.symm c], fun c => k2 (st c).1⟩
  · rintro it it' ⟨x, o⟩ e' h
    simp only [firm.pads.values_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem triples_spec (W : Words64) (b : Slice U8) (out : Slice U32) (o0 : U32) (t : Tape) (n : ℕ) (h : bytes b.val = read t 0 n) (e : Usize)
    (he : e.val ≤ out.val.length) (hb : 3 * e.val ≤ b.val.length) : firm.pads.values_loop1 ⟨0#usize, e⟩ b out o0 ⦃ r o =>
      r.val.length = out.val.length ∧ (e.val = 0 → r = out ∧ o = o0) ∧
      ∀ i < e.val, (r.val[i]!).val = triple t (3 * i) ∧ (o.val < 2 ^ 31 → triple t (3 * i) < q) ⦄ := by
  unfold firm.pads.values_loop1
  have hm := usize_max W
  have := b.property
  refine index_loop _ (fun k (z : Slice U32 × U32) => z.1.val.length = out.val.length ∧ (k = 0 → z.1 = out ∧ z.2 = o0) ∧
    ∀ i < k, (z.1.val[i]!).val = triple t (3 * i) ∧ (z.2.val < 2 ^ 31 → triple t (3 * i) < q)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e' ⟨h1, -, h2⟩
    dsimp only at h1 h2
    have hp := Refine.Mldsa.Q_val
    simp only [firm.pads.values_loop1.body, e', bind_tc_ok]
    step*
    have b0 := byte_at h i1.val (by omega)
    have b1 := byte_at h i5.val (by omega)
    have b2 := byte_at h i11.val (by omega)
    have v : i16.val = triple t (3 * i.val) := by
      have e14 : i14.val = (t (3 * i.val + 2)).val % 2 ^ 7 := by
        rw [i14_post, UScalar.val_and, show (127#u32 : U32).val = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, i13_post, cast_byte, i12_post, b2,
          i11_post, i10_post]
      have e3 : i3.val = (t (3 * i.val)).val := by rw [i3_post, cast_byte, i2_post, b0, i1_post]
      have e7 : i7.val = (t (3 * i.val + 1)).val := by rw [i7_post, cast_byte, i6_post, b1, i5_post, i4_post]
      have l0 := (t (3 * i.val)).isLt
      have l1 := (t (3 * i.val + 1)).isLt
      have l2 := (t (3 * i.val + 2)).isLt
      have e9 : i9.val = i3.val + i7.val * 2 ^ 8 := by
        rw [i9_post]; exact Scalar.or_high (by omega) (by rw [i8_post, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega)
      have e16 : i16.val = i9.val + i14.val * 2 ^ 16 := by
        rw [i16_post]; exact Scalar.or_high (by omega) (by rw [i15_post, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega)
      simp only [triple, number_read, number_read_zero, Nat.add_assoc, Nat.reduceAdd]
      omega
    have w : i18 = i16 := by simp [i18_post, out1_post]
    refine ⟨_, rfl, by simp [out1_post, h1], by simp, fun j hj => ?_⟩
    have st := fun c => over_step (o := o) (x := i16) (e := mldsa.ring.Q) (e1 := i17) (o' := over1) (by omega) (by omega)
      (by rw [v, triple]; omega) (by rw [← w, ← i19_post]; exact UScalar.eq_of_val_eq over1_post) c
    by_cases c : j = i.val
    · subst c; exact ⟨by simp [out1_post, h1, ← v]; rw [List.getElem?_set_self (by omega)]; rfl, fun c => by rw [← v]; exact (st c).2.trans_eq hp⟩
    · obtain ⟨k1, k2⟩ := h2 j (by omega)
      exact ⟨by rw [← k1]; simp [out1_post, List.getElem!_eq_getElem?_getD, Ne.symm c], fun c => k2 (st c).1⟩
  · rintro it it' ⟨x, o⟩ e' h
    simp only [firm.pads.values_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- String number i, and the end of good strings. -/
def stringAt (t : Tape) (short : Bool) (i : ℕ) : ℕ := if short then ten t i else triple t (3 * i)
def endOf (short : Bool) : ℕ := if short then 1021 else q
theorem values_spec (W : Words64) (b : Slice U8) (short : Bool) (out : Slice U32) (t : Tape) (n : ℕ) (h : bytes b.val = read t 0 n)
    (hb : (if short then 4 * ((out.val.length + 2) / 3) else 3 * out.val.length) ≤ b.val.length) : firm.pads.values b short out ⦃ any r =>
      r.val.length = out.val.length ∧ ∀ i < out.val.length, (r.val[i]!).val = stringAt t short i ∧ (any = false → stringAt t short i < endOf short) ⦄ := by
  unfold firm.pads.values
  have top : ∀ o i : U32, i.val = o.val >>> 31 → decide (i = 1#u32) = false → o.val < 2 ^ 31 := fun o i e c => by
    have : i.val ≠ 1 := fun k => by simp [show i = 1#u32 from UScalar.eq_of_val_eq (by simpa using k)] at c
    rw [Nat.shiftRight_eq_div_pow] at e
    scalar_tac
  cases short <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, stringAt, endOf] at hb ⊢
  · step with tens_spec W b out t n h 0#usize (by simp) (by simp) as ⟨r, o, h1, _⟩
    step with triples_spec W b r o t n h r.len (by simp) (by simp; omega) as ⟨r2, o2, k1, _, k3⟩
    step*
    exact ⟨by omega, fun i hi => ⟨(k3 i (by simp; omega)).1, fun c => (k3 i (by simp; omega)).2 (top _ _ i2_post (i3_post ▸ c))⟩⟩
  · step with tens_spec W b out t n h out.len (by simp) (by simpa) as ⟨r, o, h1, h2⟩
    step with triples_spec W b r o t n h 0#usize (by simp) (by simp) as ⟨r2, o2, k1, k2, _⟩
    obtain ⟨e1, e2⟩ := k2 trivial
    step as ⟨i2, p2, _⟩
    step as ⟨i3, p3⟩
    rw [e1]
    exact ⟨h1, fun i hi => ⟨(h2 i (by simpa)).1, fun c => (h2 i (by simpa)).2 (top _ _ (e2 ▸ p2) (p3 ▸ c))⟩⟩
theorem pad_label : Label "seed-engine/firm-pad" := ⟨by decide, by decide +kernel⟩
theorem spare_spec (W : Words64) (blk : Array U8 136#usize) (key : Array U8 32#usize) (B : U32) (a : Usize) (short : Bool) {x y : Bytes} {c : Fin 256}
    (hx : x.length = 64) (hb : Between x (c :: y) 4 blk) (ha : a.val < 2 ^ 60) :
    firm.pads.spare blk key B a short ⦃ r => r.val = padSpare (bytes key.val) (x ++ le 4 B.val ++ [c]) short a.val ⦄ := by
  unfold firm.pads.spare firm.pads.PAD
  obtain ⟨z, hz, hb⟩ := hb
  have := usize_cast_u64 a
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, hs, _⟩
  step as ⟨s2, hs2, _⟩
  step with prf_spec key _ _ pad_label as ⟨u, hu⟩
  simp only [Array.to_slice_mut]
  step with squeeze_array u (Array.repeat 128#usize 0#u8) hu as ⟨u1, v, hv, _⟩
  step with first_good_spec (Array.from_slice (Array.repeat 128#usize 0#u8) v).to_slice short (by simp) as ⟨o, ho⟩
  refine spec_bind (wipe_bytes _) fun _ _ => (spec_ok _).2 ?_
  have e1 : bytes s.val = x := by rw [hs, List.slice, List.drop_zero, bytes_take, to_slice_val, hb, List.append_assoc, List.take_left' (by simpa)]
  have e2 : bytes s2.val = [c] := by
    rw [hs2, List.slice, bytes_take, bytes_drop, to_slice_val, hb, List.drop_left' (by simp [hx, hz])]; rfl
  rw [to_slice_val, hv] at ho
  simp only [joined, Rust.parts, to_slice_val, Array.make_val, List.map_cons, List.map_nil, e1, e2, u32_to_le, u64_to_le, List.flatten_cons,
    List.flatten_nil, List.append_nil] at ho
  rw [padSpare, padTape, show a.val + 1 = i1.val by scalar_tac, List.append_assoc, List.append_assoc]
  refine Eq.trans ?_ (congrArg (·.getD 0) ho)
  cases o <;> simp [core.option.Option.unwrap_or]
/-- Value i under a key, where x ends with the set and the class. -/
def goodAt (key x : Bytes) (short : Bool) (i : ℕ) : ℕ :=
  if stringAt (padTape key x 0) short i < endOf short then stringAt (padTape key x 0) short i else padSpare key x short i
theorem good_spec (W : Words64) (blk : Array U8 136#usize) (key : Array U8 32#usize) (B : U32) (b : Slice U8) (count : Usize) (short : Bool)
    {x y : Bytes} {c : Fin 256} {n : ℕ} (hx : x.length = 64) (hb : Between x (c :: y) 4 blk) (hc : count.val < 2 ^ 40)
    (h : bytes b.val = read (padTape (bytes key.val) (x ++ le 4 B.val ++ [c]) 0) 0 n)
    (hl : (if short then 4 * ((count.val + 2) / 3) else 3 * count.val) ≤ b.val.length) : firm.pads.good blk key B b count short ⦃ r =>
      nats r.val = (List.range count.val).map (goodAt (bytes key.val) (x ++ le 4 B.val ++ [c]) short) ⦄ := by
  unfold firm.pads.good
  step as ⟨out, _, ho⟩
  refine spec_bind (Pₘ := fun e : U32 => e.val = endOf short) (by cases short <;> simp [endOf, SeedEngine.Proof.Pads.mod_val, Refine.Mldsa.Q_val]) fun e he => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have ho' : out.slice.val.length = count.val := ho
  step with values_spec W b short out.slice _ n h (by rwa [ho']) as ⟨any, s, h1, h2⟩
  rw [ho'] at h1 h2
  have main : ∀ z : Usize, z.val ≤ count.val → firm.pads.good_loop ⟨0#usize, z⟩ blk key B short ⟨s⟩ e ⦃ r => r.val.length = count.val ∧
      (∀ j < z.val, (r.val[j]!).val = goodAt (bytes key.val) (x ++ le 4 B.val ++ [c]) short j) ∧ ∀ j, z.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
    intro z hz
    unfold firm.pads.good_loop
    refine spec_mono (set_loop (fun v : alloc.vec.Vec U32 => v.val) _ (fun j v => v.val = goodAt (bytes key.val) (x ++ le 4 B.val ++ [c]) short j) (fun _ => True) _ z ⟨s⟩
      (by simp) (by simp; omega) trivial ?_ ?_) fun r k => ⟨k.1.trans h1, fun j hj => k.2.2.1 j (by simp) hj, fun j hj => k.2.2.2 j (.inr hj)⟩
    · intro i it it' v _ hi e' hl _ hv
      have hl' : v.val.length = count.val := hl.trans h1
      simp only [firm.pads.good_loop.body, e', bind_tc_ok]
      step as ⟨u, hu⟩
      have eu : u.val = stringAt (padTape (bytes key.val) (x ++ le 4 B.val ++ [c]) 0) short i.val := by
        rw [← (h2 i.val (by omega)).1, hu, ← getElem!_pos v.val i.val (by omega), hv]; rfl
      step as ⟨p, hp⟩
      split
      · step with spare_spec W blk key B i short hx hb (by omega) as ⟨w, hw⟩
        step as ⟨_, back, _, hback⟩
        exact ⟨_, w, rfl, by simp [hback], by rw [hw, goodAt, if_neg (by scalar_tac)]⟩
      · exact (spec_ok _).2 ⟨_, u, rfl, by rw [hu, List.set_getElem_self], by rw [goodAt, if_pos (by scalar_tac), eu]⟩
    · intro it it' v e'
      simp [firm.pads.good_loop.body, e']
  cases any <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok]
  · refine spec_mono (main _ (by simp)) fun r ⟨k1, _, k3⟩ => map_of_get k1 fun j hj => ?_
    rw [k3 j (by simp), (h2 j hj).1, goodAt, if_pos ((h2 j hj).2 rfl)]
  · exact spec_mono (main _ le_rfl) fun r ⟨k1, k2, _⟩ => map_of_get k1 k2
theorem halves_spec (W : Words64) (b : Slice U8) (count : Usize) {t : Tape} {n : ℕ} (h : bytes b.val = read t 0 n) (hl : 2 * count.val ≤ b.val.length) :
    firm.pads.halves b count ⦃ r => nats r.val = (List.range count.val).map fun i => number (read t (2 * i) 2) ⦄ := by
  unfold firm.pads.halves firm.pads.halves_loop
  have hm := usize_max W
  have := b.property
  step as ⟨out, _, ho⟩
  refine spec_mono (set_loop (·.val) _ (fun j (v : U32) => v.val = number (read t (2 * j) 2)) (fun _ => True) _ count out
    (by simp) ho.ge trivial ?_ ?_) fun r k => map_of_get (k.1.trans ho) fun j hj => k.2.2.1 j (by simp) hj
  · intro i it it' v _ hi e' hl _ _
    have hl' : v.val.length = count.val := hl.trans ho
    simp only [firm.pads.halves_loop.body, e', bind_tc_ok]
    step*
    have e3 : i3.val = (t (2 * i.val)).val := by rw [i3_post, cast_byte, i2_post, byte_at h i1.val (by omega), i1_post]
    have e7 : i7.val = (t (2 * i.val + 1)).val := by rw [i7_post, cast_byte, i6_post, byte_at h i5.val (by omega), i5_post, i4_post]
    have l0 := (t (2 * i.val)).isLt
    have l1 := (t (2 * i.val + 1)).isLt
    have e9 : i9.val = i3.val + i7.val * 2 ^ 8 := by
      rw [i9_post]; exact Scalar.or_high (by omega) (by rw [i8_post, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega)
    refine ⟨_, i9, rfl, by simp [index_mut_back_post], ?_⟩
    simp only [number_read, number_read_zero]; omega
  · intro it it' v e'
    simp [firm.pads.halves_loop.body, e']

end Pads
end Refine.SeedEngineFirm.Proof
