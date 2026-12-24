import Refine.Mldsa.Abs
import Refine.Mldsa.Proof.KeccakEncode
import Refine.Mldsa.Proof.KeccakRound
import Rust.Std.Spec
import Fips204.Proof.Keccak
import Refine.Mldsa.Proof.KeccakSponge
/-! # The sponge -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust Sponge

theorem shake256_eq : spongeP 136 24 0x1F = real.H := (shake256_form.trans (sponge_eq_spongeP _ _)).symm
theorem shake128_eq : spongeP 168 24 0x1F = real.G := (shake128_form.trans (sponge_eq_spongeP _ _)).symm
theorem read_h (M : Bytes) (n : ℕ) : read (spongeP 136 24 0x1F M) 0 n = real.h M n := by
  simp only [read, Xof.h, shake256_eq, Nat.zero_add]
theorem labelled_eq (S X : Bytes) (h : S ≠ []) : spongeP 136 24 0x04 (cshakeHead [] S ++ X) = cshake256 S X := by
  rw [cshake256, cshake256N, if_neg (fun c => h c.2), sponge_eq_spongeP, cshakeHead]
theorem cshake_eq (N S X : Bytes) (h : ¬ (N = [] ∧ S = [])) : spongeP 136 24 0x04 (cshakeHead N S ++ X) = cshake256N N S X := by
  rw [cshake256N, if_neg h, sponge_eq_spongeP, cshakeHead]
theorem kmac_eq (K S X : Bytes) : spongeP 136 24 0x04 (kmacHead K S ++ X ++ [0, 1]) = kmacXof256 K X S := by
  rw [kmacXof256, ← cshake_eq _ _ _ (by simp), kmacHead, show rightEncode 0 = [0, 1] by rewrite [Fips204.Keccak.rightEncode_fun]; decide +kernel]
  simp only [List.append_assoc]
@[step] theorem keccak_p_spec (a : Array U64 25#usize) (n : Usize) (h : n.val ≤ 24) :
    keccak.keccak_p a n ⦃ r => st r = keccakP n.val (st a) ⦄ := keccak_p_run a n h

/-! ## Steps of the sponge -/
theorem xof_xor_spec (x : keccak.Xof) (p : Usize) (b : U8) (hp : p.val < 200) :
    keccak.Xof.xor x p b ⦃ y => st y.state = xorByte (st x.state) p.val (byte b) ∧ y.rate = x.rate ∧ y.rounds = x.rounds ∧
      y.suffix = x.suffix ∧ y.pos = x.pos ⦄ := by
  unfold keccak.Xof.xor
  step*
  rw [a_post, st_set, xorByte, i4_post,
    show i6.bv = i5.bv ^^^ i3.bv from i6_post1, lane_of i5_post, i4_post, show i3.bv = i.bv <<< i2.val from i3_post1,
    i2_post, i1_post, i_post]
  congr 3
  apply BitVec.eq_of_toNat_eq; simp [byte]
/-- A new sponge has taken nothing. -/
theorem xof_new_spec (r n : Usize) (d : U8) (hr : Rate r.val) (hn : n.val ≤ 24) (hd : d.val < 128) :
    keccak.Xof.new r n d ⦃ x => Took x r.val n.val (byte d) [] ⦄ := by
  unfold keccak.Xof.new
  refine (WP.spec_ok _).2 ⟨hr, hn, hd, rfl, rfl, rfl, by simp, ?_⟩
  rw [st_zero]; simp [absorbP, xorBlock]
theorem keccak_load_spec (data : Slice U8) (a : Usize) (h : a.val + 8 ≤ data.val.length) :
    keccak.load data a ⦃ v => ∀ j < 64, v.bv.getLsbD j = ((bytes data.val).getD (a.val + j / 8) 0).val.testBit (j % 8) ⦄ := by
  unfold keccak.load
  step*
  have hb : b.val.length = 8 := by rw [b_post, List.slice, List.length_take, List.length_drop]; omega
  have e1 : ∀ j < 64, (UScalar.bv i2).getLsbD j = (((bytes b.val).take 1).getD (j / 8) 0).val.testBit (j % 8) :=
    load_step 0 (UScalar.bv i2) (UScalar.bv i2) i1 b.val 0 (by omega) i1_post (by rw [i2_post]; simp) (by simp)
      (fun j hj => by simp)
  have e2 := load_step _ (UScalar.bv i5) (UScalar.bv i6) i3 b.val 1 (by omega) i3_post
    (by rw [i5_post1, i4_post]) i6_post1 e1
  have e3 := load_step _ (UScalar.bv i9) (UScalar.bv i10) i7 b.val 2 (by omega) i7_post
    (by rw [i9_post1, i8_post]) i10_post1 e2
  have e4 := load_step _ (UScalar.bv i13) (UScalar.bv i14) i11 b.val 3 (by omega) i11_post
    (by rw [i13_post1, i12_post]) i14_post1 e3
  have e5 := load_step _ (UScalar.bv i17) (UScalar.bv i18) i15 b.val 4 (by omega) i15_post
    (by rw [i17_post1, i16_post]) i18_post1 e4
  have e6 := load_step _ (UScalar.bv i21) (UScalar.bv i22) i19 b.val 5 (by omega) i19_post
    (by rw [i21_post1, i20_post]) i22_post1 e5
  have e7 := load_step _ (UScalar.bv i25) (UScalar.bv i26) i23 b.val 6 (by omega) i23_post
    (by rw [i25_post1, i24_post]) i26_post1 e6
  have e8 := load_step _ (UScalar.bv i29) (UScalar.bv (i26 ||| i29)) i27 b.val 7 (by omega) i27_post
    (by rw [i29_post1, i28_post]) (by simp) e7
  intro j hj
  rw [e8 j hj, List.take_of_length_le (by simp; omega), b_post]
  congr 2
  simp only [List.slice, bytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]
theorem absorb_loop_spec {r n d M} (x : keccak.Xof) (data : Slice U8) (a : Usize) (ha : a.val ≤ data.val.length)
    (h : Took x r n d (M ++ (bytes data.val).take a.val)) :
    keccak.Xof.absorb_loop x data a ⦃ y => Took y r n d (M ++ bytes data.val) ⦄ := by
  unfold keccak.Xof.absorb_loop
  apply loop.spec_decr_nat (fun q => data.val.length - q.2.val)
    (fun q => q.2.val ≤ data.val.length ∧ Took q.1 r n d (M ++ (bytes data.val).take q.2.val))
  · rintro ⟨y, b⟩ ⟨hb, hy⟩
    simp only at hb hy ⊢
    unfold keccak.Xof.absorb_loop.body
    have hr := hy.1
    have hp : y.pos.val < r := by rw [hy.2.2.2.2.2.2.1]; exact Nat.mod_lt _ hr.1
    have hyr : y.rate.val = r := hy.2.2.2.1
    obtain ⟨hr0, hr8, hr200⟩ := hr
    dsimp only
    split
    · rename_i hlt
      have hlt : b.val < data.val.length := by scalar_tac
      step as ⟨i1, hi1⟩
      apply WP.spec_bind (Pₘ := fun (q : Array U64 25#usize × Usize × Usize × U8 × Usize × Usize) =>
        ∃ k, 0 < k ∧ q.2.2.2.2.2.val = b.val + k ∧ q.2.2.2.2.2.val ≤ data.val.length ∧ q.2.2.2.2.1.val = y.pos.val + k ∧
          q.2.2.2.2.1.val ≤ r ∧ st q.1 = xorAt (st y.state) y.pos.val (part (bytes data.val) b.val k) ∧
          q.2.1 = y.rate ∧ q.2.2.1 = y.rounds ∧ q.2.2.2.1 = y.suffix)
      · split
        · rename_i c0
          have c0 : y.pos.val % 8 = 0 := by rw [← hi1, c0]; rfl
          step as ⟨i7, hi7⟩
          split
          · rename_i c8
            have c8 : b.val + 8 ≤ data.val.length := by scalar_tac
            step with keccak_load_spec data b c8 as ⟨i8, hi8⟩
            step*
            refine ⟨8, by omega, by omega, by omega, by omega, by omega, ?_⟩
            rw [a1_post, st_set, i9_post, show i11.bv = i10.bv ^^^ i8.bv from i11_post1, lane_of i10_post, i9_post,
              xorAt_word _ _ _ (by simp [part]; omega) c0 i8.bv fun j hj => by
                rw [hi8 j hj, part_getD _ _ _ _ (by omega)]]
          · step as ⟨i8, h8⟩
            step with xof_xor_spec y y.pos i8 (by omega) as ⟨y1, s1, s2, s3, s4, s5⟩
            step*
            refine ⟨1, by omega, by omega, by omega, by rw [s5] at *; omega, by rw [s5] at *; omega,
              by rw [s1, ← xorAt_one, xorAt_byte data b hlt i8 h8], s2, s3, s4⟩
        · step as ⟨i8, h8⟩
          step with xof_xor_spec y y.pos i8 (by omega) as ⟨y1, s1, s2, s3, s4, s5⟩
          step*
          refine ⟨1, by omega, by omega, by omega, by rw [s5] at *; omega, by rw [s5] at *; omega,
            by rw [s1, ← xorAt_one, xorAt_byte data b hlt i8 h8], s2, s3, s4⟩
      · rintro ⟨a1, i2, i3, i4, i5, at1⟩ ⟨k, hk0, e1, e2, e3, e4, e5, e6, e7, e8⟩
        simp only at e1 e2 e3 e4 e5 e6 e7 e8
        have ht : (M ++ (bytes data.val).take b.val) ++ part (bytes data.val) b.val k = M ++ (bytes data.val).take at1.val := by
          simp only [e1, List.take_add, List.append_assoc, part]
        have hkl : (part (bytes data.val) b.val k).length = k := by simp [part]; omega
        step*
        · have hc : i5.val = r := by rw [‹i5 = i2›, e6, hyr]
          refine ⟨e2, ?_, by omega⟩
          rw [← ht]
          exact took_run_end hy _ (by show st a1 = _; rw [a1_post, e5, e7, hy.2.2.2.2.1]) e6 e7 e8 rfl (by omega)
        · have hc : i5.val ≠ r := fun e => ‹¬ i5 = i2› (by scalar_tac)
          refine ⟨e2, ?_, by omega⟩
          rw [← ht]
          exact took_run hy _ e5 e6 e7 e8 (by simp only; omega) (by simp only; omega)
    · step*
      have : b.val = data.val.length := by scalar_tac
      rw [this, List.take_of_length_le (by simp)] at hy
      exact hy
  · exact ⟨ha, h⟩
@[step] theorem shake128_spec : keccak.Xof.shake128 ⦃ x => Took x 168 24 0x1F [] ⦄ := by
  unfold keccak.Xof.shake128; exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
@[step] theorem shake256_spec : keccak.Xof.shake256 ⦃ x => Took x 136 24 0x1F [] ⦄ := by
  unfold keccak.Xof.shake256; exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
@[step] theorem sha3_224_spec : keccak.Xof.sha3_224 ⦃ x => Took x 144 24 0x06 [] ⦄ := by
  unfold keccak.Xof.sha3_224; exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
@[step] theorem sha3_256_spec : keccak.Xof.sha3_256 ⦃ x => Took x 136 24 0x06 [] ⦄ := by
  unfold keccak.Xof.sha3_256; exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
@[step] theorem sha3_384_spec : keccak.Xof.sha3_384 ⦃ x => Took x 104 24 0x06 [] ⦄ := by
  unfold keccak.Xof.sha3_384; exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
@[step] theorem sha3_512_spec : keccak.Xof.sha3_512 ⦃ x => Took x 72 24 0x06 [] ⦄ := by
  unfold keccak.Xof.sha3_512; exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
@[step] theorem turbo_shake128_spec (d : U8) (h1 : 1 ≤ d.val) (h : d.val < 128) :
    keccak.Xof.turbo_shake128 d ⦃ x => Took x 168 12 (byte d) [] ⦄ := by
  unfold keccak.Xof.turbo_shake128
  step*
  exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) h
@[step] theorem turbo_shake256_spec (d : U8) (h1 : 1 ≤ d.val) (h : d.val < 128) :
    keccak.Xof.turbo_shake256 d ⦃ x => Took x 136 12 (byte d) [] ⦄ := by
  unfold keccak.Xof.turbo_shake256
  step*
  exact xof_new_spec _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) h
@[step] theorem absorb_spec {r n d M} (x : keccak.Xof) (data : Slice U8) (h : Took x r n d M) :
    keccak.Xof.absorb x data ⦃ y => Took y r n d (M ++ bytes data.val) ⦄ := by
  unfold keccak.Xof.absorb; exact absorb_loop_spec x data 0#usize (by simp) (by simpa using h)
@[step] theorem with_spec {r n d M} (x : keccak.Xof) (data : Slice U8) (h : Took x r n d M) :
    keccak.Xof.with x data ⦃ y => Took y r n d (M ++ bytes data.val) ⦄ := by
  unfold keccak.Xof.with; exact absorb_spec x data h
/-- Zeros to the end of the block. -/
theorem fill_block_spec {r n d M} (x : keccak.Xof) (h : Took x r n d M) :
    keccak.Xof.fill_block x ⦃ y => Took y r n d (M ++ List.replicate ((r - M.length % r) % r) 0) ⦄ := by
  have hr := h.1
  have hp : x.pos.val = M.length % r := h.2.2.2.2.2.2.1
  have hlt := Nat.mod_lt M.length hr.1
  unfold keccak.Xof.fill_block
  split
  · rename_i c
    have c : x.pos.val ≠ 0 := by simpa using c
    step*
    refine took_run_end h _ (by show st a = _; rw [a_post, xorAt_zeros, h.2.2.2.2.1]) rfl rfl rfl rfl ?_
    rw [List.length_replicate, Nat.mod_eq_of_lt (by omega)]; omega
  · rename_i c
    have c : M.length % r = 0 := by rw [← hp]; simpa using c
    rw [c, Nat.sub_zero, Nat.mod_self, List.replicate_zero, List.append_nil]
    exact (WP.spec_ok _).2 h
@[step] theorem finish_spec {r n d M} (x : keccak.Xof) (h : Took x r n d M) :
    keccak.Xof.finish x ⦃ s => Gives s (spongeP r n d M) 0 ⦄ := by
  obtain ⟨hr, hn, hd, e1, e2, e3, e4, e5⟩ := h
  have hlt := Nat.mod_lt M.length hr.1
  unfold keccak.Xof.finish
  step with xof_xor_spec x x.pos x.suffix (by have := hr.2.2; omega) as ⟨y1, s1, s2, s3, s4, s5⟩
  step as ⟨i, hi⟩
  step with xof_xor_spec y1 i 128#u8 (by have := hr.2.2; rw [hi, s2]; omega) as ⟨y2, t1, t2, t3, t4, t5⟩
  step with keccak_p_spec y2.state y2.rounds (by rw [t3, s3, e2]; exact hn) as ⟨a, ha⟩
  refine ⟨by rw [t2, s2, e1]; exact hr, by rw [t3, s3, e2]; exact hn, by simp, absorbP r n (pad r d M), 0,
    fun j => by rw [t2, s2, e1, t3, s3, e2, spongeP], ?_, by simp⟩
  rw [Function.iterate_zero_apply, absorbP_pad hr.1 n d hd M]
  show st a = _
  rw [ha, t1, s1, t3, s3, e2, hi, s2, e1, e3, e4, show st x.state = taken r n M from e5]
  rfl
theorem keccak_store_spec (out : Slice U8) (a : Usize) (w : U64) (h : a.val + 8 ≤ out.val.length) :
    keccak.store out a w ⦃ o => o.val.length = out.val.length ∧
      (∀ j, j < a.val ∨ a.val + 8 ≤ j → o.val[j]! = out.val[j]!) ∧
      ∀ k < 8, (o.val[a.val + k]!).val = (w.bv >>> (8 * k)).toNat % 256 ⦄ := by
  unfold keccak.store
  step as ⟨i, hi⟩
  step as ⟨b, back, hb0, hb1, hb2⟩
  have hb : b.val.length = 8 := by rw [hb0, List.slice, List.length_take, List.length_drop]; omega
  step*
  all_goals try (subst_vars; simp; omega)
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, hx⟩ : ∃ x0 x1 x2 x3 x4 x5 x6 x7, b.val = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    match b.val, hb with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  have e : b8.val = [i1, i3, i5, i7, i9, i11, i13, i15] := by subst_vars; simp [hx]
  rw [hb2, Slice.setSlice!_val, e]
  refine ⟨by simp, fun j hj => ?_, fun k hk => ?_⟩
  · rcases hj with hj | hj
    · rw [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hj, ← List.getElem!_eq_getElem?_getD]
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by simpa using hj)
  · rw [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by simp; omega, by omega⟩,
      Nat.add_sub_cancel_left]
    interval_cases k <;> simp [*]
theorem gives_byte {s : keccak.Stream} {f i} (h : Gives s f i) (hp : s.pos.val < s.rate.val) (x : U64) (y : U8)
    (hx : x.bv = lane (st s.state) (s.pos.val / 8) >>> (8 * (s.pos.val % 8))) (hy : y.val = x.val % 256) : byte y = f i := by
  have := Gives.read h 0 (by omega)
  simp only [Nat.add_zero] at this
  rw [this]; exact readByte_cast _ _ x y hx hy
theorem squeeze_loop_spec {f i} (s : keccak.Stream) (out : Slice U8) (a : Usize) (ha : a.val ≤ out.val.length)
    (h : Gives s f (i + a.val)) (ho : ∀ j < a.val, byte (out.val[j]!) = f (i + j)) :
    keccak.Stream.squeeze_loop s out a ⦃ t y => y.val.length = out.val.length ∧
      (∀ j < out.val.length, byte (y.val[j]!) = f (i + j)) ∧ Gives t f (i + out.val.length) ⦄ := by
  unfold keccak.Stream.squeeze_loop
  apply loop.spec_decr_nat (fun q => out.val.length - q.2.2.val)
    (fun q => q.2.1.val.length = out.val.length ∧ q.2.2.val ≤ out.val.length ∧ Gives q.1 f (i + q.2.2.val) ∧
      ∀ j < q.2.2.val, byte (q.2.1.val[j]!) = f (i + j))
  · rintro ⟨y, o, b⟩ ⟨hl, hb, hy, hj⟩
    simp only at hl hb hy hj ⊢
    unfold keccak.Stream.squeeze_loop.body
    have hr := hy.1
    obtain ⟨hr0, hr8, hr200⟩ := hr
    have hpr : y.pos.val ≤ y.rate.val := hy.2.2.1
    dsimp only
    split
    · rename_i hlt
      have hlt : b.val < out.val.length := by scalar_tac
      apply WP.spec_bind (Pₘ := fun (p : Array U64 25#usize × Usize) => p.2.val < y.rate.val ∧
        Gives { state := p.1, rate := y.rate, rounds := y.rounds, pos := p.2 } f (i + b.val))
      · split
        · rename_i c
          step*
          exact ⟨by simp; omega, Gives.next hy c ‹st _ = keccakP _ _› rfl rfl rfl⟩
        · rename_i c
          have c : y.pos.val < y.rate.val := by have : y.pos.val ≠ y.rate.val := fun e => c (by scalar_tac); omega
          exact (WP.spec_ok _).2 ⟨c, hy⟩
      · rintro ⟨a1, p⟩ ⟨hp, g⟩
        simp only at hp g
        have g1 := g.1
        step*
        · have c0 : p.val % 8 = 0 := by rw [← i2_post, ‹i2 = 0#usize›]; rfl
          have c8 : b.val + 8 ≤ o.val.length := by scalar_tac
          step with keccak_store_spec o b i6 c8 as ⟨out1, s1, s2, s3⟩
          step*
          have hp8 : p.val + 8 ≤ y.rate.val := by omega
          refine ⟨by rw [s1, hl], by omega, ?_, fun j hj' => ?_, by omega⟩
          · rw [at1_post, ← Nat.add_assoc]
            exact Gives.move g 8 rfl rfl rfl (by simp [i7_post]) (by simp [i7_post]; omega)
          · by_cases e : j < b.val
            · rw [s2 j (.inl e)]; exact hj j e
            · obtain ⟨k, rfl⟩ : ∃ k, j = b.val + k := ⟨j - b.val, by omega⟩
              have hk : k < 8 := by omega
              have := Gives.read g k (by simp; omega)
              simp only at this
              rw [← Nat.add_assoc, this]
              apply Fin.ext
              rw [byte_val, s3 k hk, readByte, show (p.val + k) / 8 = p.val / 8 by omega,
                show (p.val + k) % 8 = k by omega, show i6.bv = lane (st a1) (p.val / 8) by rw [lane_of i6_post, i5_post]]
              simp
        all_goals
          have hb10 : byte i10 = f (i + b.val) := gives_byte g hp i9 i10
            (by rw [show i9.bv = i6.bv >>> i8.val from i9_post1, lane_of i6_post, i5_post, i8_post, i7_post])
            (by rw [i10_post]; simp)
          refine ⟨by rw [s_post]; simp [hl], by omega, ?_, fun j hj' => ?_, by omega⟩
          · rw [at1_post, ← Nat.add_assoc]
            exact Gives.move g 1 rfl rfl rfl (by simp [i11_post]) (by simp [i11_post]; omega)
          · rw [s_post]
            by_cases e : j = b.val
            · subst e; simp [hl, hlt, hb10]
            · have := hj j (by omega)
              simp only [List.getElem!_eq_getElem?_getD] at this ⊢
              simp [Ne.symm e, this]
    · step*
  · exact ⟨rfl, ha, h, ho⟩
@[step] theorem byte_spec {f i} (s : keccak.Stream) (h : Gives s f i) :
    keccak.Stream.byte s ⦃ b t => byte b = f i ∧ Gives t f (i + 1) ⦄ := by
  have hp : s.pos.val ≤ s.rate.val := h.2.2.1
  unfold keccak.Stream.byte
  split
  · rename_i c
    step*
    have g := Gives.next (t := { state := x, rate := s.rate, rounds := s.rounds, pos := 0#usize }) h c x_post rfl rfl rfl
    have hr := h.1.1
    refine ⟨gives_byte g (by simp; omega) i5 byte ?_ (by rw [byte_post]; simp), Gives.move g 1 rfl rfl rfl (by simp [i6_post])
      (by simp [i6_post]; omega)⟩
    rw [show i5.bv = i2.bv >>> i4.val from i5_post1, lane_of i2_post, i1_post, i4_post, i3_post]
    simp
  · rename_i c
    have c : s.pos.val < s.rate.val := by have : s.pos.val ≠ s.rate.val := fun e => c (by scalar_tac); omega
    step*
    refine ⟨gives_byte h c i5 byte ?_ (by rw [byte_post]; simp), Gives.move h 1 rfl rfl rfl (by simp [i6_post])
      (by simp [i6_post]; omega)⟩
    rw [show i5.bv = i2.bv >>> i4.val from i5_post1, lane_of i2_post, i1_post, i4_post, i3_post]
@[step] theorem squeeze_spec {f i} (s : keccak.Stream) (out : Slice U8) (h : Gives s f i) :
    keccak.Stream.squeeze s out ⦃ t y => y.val.length = out.val.length ∧ bytes y.val = read f i out.val.length ∧
      Gives t f (i + out.val.length) ⦄ := by
  unfold keccak.Stream.squeeze
  apply spec_mono (squeeze_loop_spec s out 0#usize (by simp) (by simpa using h) (by simp))
  rintro ⟨t, y⟩ ⟨h1, h2, h3⟩
  refine ⟨h1, List.ext_getElem (by simp [read, h1]) fun j j1 j2 => ?_, h3⟩
  have := h2 j (by simpa [h1] using j1)
  rw [getElem!_pos y.val j (by simpa using j1)] at this
  simp [bytes, read, this]
@[step] theorem digest32_spec {r n d M} (x : keccak.Xof) (h : Took x r n d M) :
    keccak.Xof.digest32 x ⦃ y => bytes y.val = read (spongeP r n d M) 0 32 ⦄ := by
  unfold keccak.Xof.digest32
  step with finish_spec x h as ⟨s, hs⟩
  step*
  have l1 : s1.val.length = s.val.length := ‹_›
  have l2 : bytes s1.val = read (spongeP r n d M) 0 s.val.length := ‹_›
  have l3 : s.val.length = 32 := by rw [s_post]; simp
  rw [to_slice_mut_back_post]
  simp only [Array.from_slice]
  rw [dif_pos (by rw [l1, l3]; rfl)]
  simpa [l3] using l2
@[step] theorem digest64_spec {r n d M} (x : keccak.Xof) (h : Took x r n d M) :
    keccak.Xof.digest64 x ⦃ y => bytes y.val = read (spongeP r n d M) 0 64 ⦄ := by
  unfold keccak.Xof.digest64
  step with finish_spec x h as ⟨s, hs⟩
  step*
  have l1 : s1.val.length = s.val.length := ‹_›
  have l2 : bytes s1.val = read (spongeP r n d M) 0 s.val.length := ‹_›
  have l3 : s.val.length = 64 := by rw [s_post]; simp
  rw [to_slice_mut_back_post]
  simp only [Array.from_slice]
  rw [dif_pos (by rw [l1, l3]; rfl)]
  simpa [l3] using l2
@[step] theorem xof_clone_spec (x : keccak.Xof) : keccak.Xof.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := by
  unfold keccak.Xof.Insts.CoreCloneClone.clone
  step*
  subst a_post
  simp [core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU8.clone, lift]
@[step] theorem absorb_number_spec {r n d M} (x : keccak.Xof) (a : U64) (h : Took x r n d M) :
    keccak.Xof.absorb_number x a ⦃ y => Took y r n d (M ++ leftEncode a.val) ⦄ :=
  Encode.absorb_number_of x a _ fun s e => e ▸ absorb_spec x s h
@[step] theorem absorb_string_spec {r n d M} (x : keccak.Xof) (s : Slice U8) (h : Took x r n d M) (hs : s.val.length < 2 ^ 61) :
    keccak.Xof.absorb_string x s ⦃ y => Took y r n d (M ++ encodeString (bytes s.val)) ⦄ := by
  unfold keccak.Xof.absorb_string
  step as ⟨c, ec⟩
  have hc : c.val = s.val.length := by rw [ec]; simp
  step as ⟨m, em⟩
  step with absorb_number_spec x m h as ⟨y, hy⟩
  step with absorb_spec y s hy as ⟨z, hz⟩
  rwa [encodeString, bytes_length, ← List.append_assoc, ← hc, ← em]
@[step] theorem cshake256_spec (N S : Slice U8) (hN : N.val.length < 2 ^ 61) (hS : S.val.length < 2 ^ 61) :
    keccak.Xof.cshake256 N S ⦃ x => if N.val = [] ∧ S.val = [] then Took x 136 24 0x1F []
      else Took x 136 24 0x04 (cshakeHead (bytes N.val) (bytes S.val)) ⦄ := by
  have main : (do
      let x ← keccak.Xof.new 136#usize 24#usize 4#u8
      let s ← lift (Array.to_slice (Array.make 2#usize [1#u8, 136#u8]))
      let x1 ← keccak.Xof.absorb x s
      let x2 ← keccak.Xof.absorb_string x1 N
      let x3 ← keccak.Xof.absorb_string x2 S
      keccak.Xof.fill_block x3) ⦃ x => Took x 136 24 0x04 (cshakeHead (bytes N.val) (bytes S.val)) ⦄ := by
    step with Encode.cshake_new as ⟨x, hx⟩
    step as ⟨s, es⟩
    step with absorb_spec x s hx as ⟨x1, h1⟩
    step with absorb_string_spec x1 N h1 hN as ⟨x2, h2⟩
    step with absorb_string_spec x2 S h2 hS as ⟨x3, h3⟩
    rw [es, List.append_assoc] at h3
    refine spec_mono (fill_block_spec x3 h3) fun y hy => ?_
    rw [cshakeHead, ← List.nil_append (bytepad _ _), ← Encode.bytepad_eq [] _ rfl]
    exact hy
  unfold keccak.Xof.cshake256
  step as ⟨b, eb⟩
  split
  · step as ⟨c, ec⟩
    have hn : N.val = [] := List.length_eq_zero_iff.1 (by rwa [← Slice.length, ← eb])
    split
    · have hs : S.val = [] := List.length_eq_zero_iff.1 (by rwa [← Slice.length, ← ec])
      simp only [hn, hs, and_self, if_true]
      exact shake256_spec
    · have hs : S.val ≠ [] := fun e => by simp_all
      simp only [hs, and_false, if_false]
      exact main
  · have hn : N.val ≠ [] := fun e => by simp_all
    simp only [hn, false_and, if_false]
    exact main
@[step] theorem labelled_spec (S : Slice U8) (h : S.val ≠ []) (hS : S.val.length < 2 ^ 61) :
    keccak.Xof.labelled S ⦃ x => Took x 136 24 0x04 (cshakeHead [] (bytes S.val)) ⦄ := by
  unfold keccak.Xof.labelled
  step as ⟨b, eb⟩
  have hb : ¬ b = true := by simp_all
  step
  step as ⟨s, es⟩
  step as ⟨x, hx⟩
  rw [if_neg fun c => h c.2, es] at hx
  exact hx
@[step] theorem kmac256_spec (K S : Slice U8) (hK : K.val.length < 2 ^ 61) (hS : S.val.length < 2 ^ 61) :
    keccak.Xof.kmac256 K S ⦃ x => Took x 136 24 0x04 (kmacHead (bytes K.val) (bytes S.val)) ⦄ := by
  unfold keccak.Xof.kmac256
  step as ⟨s, es⟩
  step as ⟨x, hx⟩
  rw [es, if_neg fun c => by simp at c] at hx
  step as ⟨t, et⟩
  step with absorb_spec x t hx as ⟨x1, h1⟩
  step with absorb_string_spec x1 K h1 hK as ⟨x2, h2⟩
  rw [et] at h2
  refine spec_mono (fill_block_spec x2 h2) fun y hy => ?_
  rw [kmacHead, cshakeHead, ← Encode.bytepad_eq _ _ (Encode.bytepad_length _)]
  exact hy
@[step] theorem finish_kmac_xof_spec {r n d M} (x : keccak.Xof) (h : Took x r n d M) :
    keccak.Xof.finish_kmac_xof x ⦃ s => Gives s (spongeP r n d (M ++ [0, 1])) 0 ⦄ := by
  unfold keccak.Xof.finish_kmac_xof
  step as ⟨s, es⟩
  step with absorb_spec x s h as ⟨y, hy⟩
  step with finish_spec y hy as ⟨z, hz⟩
  subst es
  exact hz

end Refine.Mldsa
