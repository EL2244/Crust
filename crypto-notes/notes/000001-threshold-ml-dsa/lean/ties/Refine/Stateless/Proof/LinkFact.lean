import Refine.Stateless.Proof.LinkRead
import Refine.Nunatak.Proof.Gf
/-! # Facts, cookies and directed MACs -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (bitsAt)
open nunatak_stateless

@[step] theorem fact_clone_spec (f : link.Fact) : link.Fact.Insts.CoreCloneClone.clone f ⦃ r => r = f ⦄ := by
  cases f <;> simp [link.Fact.Insts.CoreCloneClone.clone, vec_clone, lift]
theorem vec_ext {T : Type} {a b : alloc.vec.Vec T} (h : a.val = b.val) : a = b := by
  first | exact alloc.vec.Vec.ext a b h | (cases a; cases b; exact congrArg _ (Slice.ext _ _ h)) | (ext1; exact h)
theorem vec_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) :=
  Eq.trans (b := core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref)
    (by simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv])
    (by simpa using slice_eq a.deref b.deref)
@[step] theorem fact_eq_spec (f g : link.Fact) : link.Fact.Insts.CoreCmpPartialEqFact.eq f g ⦃ r => r = true ↔ f = g ⦄ := by
  have e (a b : alloc.vec.Vec U8) : a.val = b.val ↔ a = b := ⟨vec_ext, fun h => h ▸ rfl⟩
  cases f <;> cases g <;> simp [link.Fact.Insts.CoreCmpPartialEqFact.eq, read_discriminant, link.Fact.read_discriminant,
    lift, vec_eq, e, UScalar.eq_equiv] <;> split <;> simp_all [e]
/-- A fact of the crate names one fact of the statement, and back. -/
theorem IsTold.eq_iff {f g : link.Fact} {x y : Told} (h : IsTold f x) (h' : IsTold g y) : f = g ↔ x = y := by
  cases f <;> cases x <;> simp only [IsTold] at h <;> cases g <;> cases y <;> simp only [IsTold] at h' <;>
    simp only [link.Fact.Rounding.injEq, link.Fact.Low.injEq, link.Fact.High.injEq, Told.rounding.injEq, Told.low.injEq,
      Told.high.injEq, reduceCtorEq, UScalar.eq_equiv]
  · obtain ⟨rfl, h⟩ := h; obtain ⟨rfl, h'⟩ := h'
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
    · subst e
      funext i
      exact ZMod.val_injective _ (((Nunatak.below_iff.1 h).2 i).symm.trans ((Nunatak.below_iff.1 h').2 i))
    · subst e
      exact vec_ext (List.map_injective_iff.2 (fun a b e => UScalar.eq_equiv a b |>.2 e) (h.trans h'.symm))
  · obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'; rfl
  · rw [h, h']

theorem rounding_bytes : link.ROUNDING_BYTES ⦃ r => r.val = 480 ⦄ := by
  unfold link.ROUNDING_BYTES
  have : params.NONCE_LEN.val = 1280 := by simp [global_simps]
  have := usize_big
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega
/-- The bytes of three bits shifted to place 3 i. -/
theorem byte_of_shift (v i k : ℕ) (hv : v < 8) : v * 2 ^ (3 * i) / 2 ^ (8 * k) % 2 ^ 8 =
    if k = 3 * i / 8 then v * 2 ^ (3 * i % 8) % 2 ^ 8 else if k = 3 * i / 8 + 1 then v / 2 ^ (8 - 3 * i % 8) else 0 := by
  have e : 3 * i = 8 * (3 * i / 8) + 3 * i % 8 := (Nat.div_add_mod _ _).symm
  have hs : 3 * i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize 3 * i / 8 = a at *
  generalize 3 * i % 8 = s at *
  rw [e]
  have hv' : v * 2 ^ s < 2 ^ 11 := by interval_cases s <;> omega
  rcases Nat.lt_trichotomy k a with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg (by omega), if_neg (by omega), show v * 2 ^ (8 * (k + d + 1) + s) = 2 ^ (8 * k) * (2 ^ 8 * (v * 2 ^ (8 * d + s))) by ring,
      Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]
  · rw [if_pos rfl, show v * 2 ^ (8 * k + s) = 2 ^ (8 * k) * (v * 2 ^ s) by ring, Nat.mul_div_cancel_left _ (by positivity)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg (by omega), show v * 2 ^ (8 * a + s) = 2 ^ (8 * a) * (v * 2 ^ s) by ring,
      show 2 ^ (8 * (a + d + 1)) = 2 ^ (8 * a) * 2 ^ (8 * (d + 1)) by ring, Nat.mul_div_mul_left _ _ (by positivity)]
    rcases d with _ | d
    · rw [if_pos rfl]; interval_cases s <;> omega
    · rw [if_neg (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by norm_num) (by omega))), Nat.zero_mod]
theorem or_step (N i k : ℕ) : N % 2 ^ (3 * (i + 1)) / 2 ^ (8 * k) % 2 ^ 8 =
    (N % 2 ^ (3 * i) / 2 ^ (8 * k) % 2 ^ 8) ||| (N / 2 ^ (3 * i) % 2 ^ 3 * 2 ^ (3 * i) / 2 ^ (8 * k) % 2 ^ 8) := by
  rw [← Nat.or_mod_two_pow, ← Nat.or_div_two_pow, Nat.mul_add, Nat.mul_one, Nunatak.mod_step, Nat.or_comm,
    Nat.mul_comm (N / _ % _), ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), Nat.add_comm]
theorem bytes_digits (l : List U8) (n N : ℕ) (hl : l.length = n) (h : ∀ k < n, (l[k]!).val = N / 2 ^ (8 * k) % 2 ^ 8) :
    bytes l = le n N := by
  refine List.ext_getElem (by rw [bytes_length, hl, le_length]) fun k h1 h2 => Fin.ext ?_
  have hk : k < n := by rwa [bytes_length, hl] at h1
  have := h k hk
  rw [getElem!_pos l k (by omega)] at this
  simp only [bytes, List.getElem_map, byte_val, this, le, List.getElem_range, Fin.val_ofNat, pow_mul]
  rfl
theorem rounding_pack (g packed : alloc.vec.Vec U8) (lg : g.val.length = 1280) (hg : ∀ x ∈ nats g.val, x < 2 ^ 3)
    (l0 : packed.val.length = 480) (h0 : ∀ k < 480, (packed.val[k]!).val = 0) :
    link.Fact.encode_loop ⟨0#usize, params.NONCE_LEN⟩ g packed ⦃ r =>
      bytes r.val = le 480 (Nat.ofDigits (2 ^ 3) (nats g.val)) ⦄ := by
  have nl : params.NONCE_LEN.val = 1280 := by simp [global_simps]
  set N := Nat.ofDigits (2 ^ 3) (nats g.val)
  have := usize_big
  unfold link.Fact.encode_loop
  refine index_loop _ (fun i p => p.val.length = 480 ∧ ∀ k < 480, (p.val[k]!).val = N % 2 ^ (3 * i) / 2 ^ (8 * k) % 2 ^ 8)
    _ _ _ _ (by simp) ⟨l0, fun k hk => by rw [h0 k hk]; simp [Nat.mod_one]⟩ ?_ ?_
  · rintro i it it' p hi e ⟨lp, hp⟩
    rw [nl] at hi
    simp only [link.Fact.encode_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨bit, hbit⟩
    step with Nunatak.vec_read g i (by omega) as ⟨x, hx⟩
    have hx' : x.val = N / 2 ^ (3 * i.val) % 2 ^ 3 := by
      rw [Nunatak.ofDigits_digit 3 _ hg i.val (by rw [nats_length]; omega), hx, getElem!_pos g.val i.val (by omega)]
      simp only [nats, List.getElem_map]
    have hx8 : x.val < 8 := hx' ▸ Nat.mod_lt _ (by norm_num)
    step as ⟨y, hy⟩
    have hy' : y.val = x.val := by
      rw [hy, Scalar.and_low (k := 3) (by simp)]; exact Nat.mod_eq_of_lt hx8
    step as ⟨v, hv⟩
    have hv' : v.val = x.val := by rw [hv, ← hy']; simp
    step as ⟨s, hs⟩
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    step as ⟨k0, hk0⟩
    have hu' : u.val = x.val * 2 ^ (3 * i.val % 8) % 2 ^ 8 := by
      rw [hu, UScalar.cast_val_eq, hw, hv', hs, hbit, Nat.shiftLeft_eq]
      simp only [U16.size, U16.numBits, UScalarTy.numBits]
      exact Nat.mod_mod_of_dvd _ (by norm_num)
    step with Nunatak.vec_write p k0 (by omega) as ⟨o, back, ho, hback⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs'⟩
    have step0 : ∀ k < 480, N % 2 ^ (3 * (i.val + 1)) / 2 ^ (8 * k) % 2 ^ 8 = (p.val[k]!).val |||
        if k = 3 * i.val / 8 then x.val * 2 ^ (3 * i.val % 8) % 2 ^ 8 else
          if k = 3 * i.val / 8 + 1 then x.val / 2 ^ (8 - 3 * i.val % 8) else 0 := fun k hk => by
      rw [or_step, ← hx', byte_of_shift _ _ _ hx8, hp k hk]
    split
    · step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨d, hd⟩
      step as ⟨k1, hk1⟩
      step as ⟨k2, hk2⟩
      have h5 : 5 < 3 * i.val % 8 := by scalar_tac
      have hk : 3 * i.val / 8 + 1 < 480 := by omega
      have ek : k2.val = 3 * i.val / 8 + 1 := by rw [hk2, hk1, hbit]
      step with Nunatak.vec_write (back z) k2 (by rw [hback]; simp; omega) as ⟨o', back', ho', hback'⟩
      step as ⟨z', hz'⟩
      refine ⟨_, rfl, by simp [hback', hback, lp], fun k hk => ?_⟩
      have hd' : d.val = x.val / 2 ^ (8 - 3 * i.val % 8) := by
        rw [hd, UScalar.cast_val_eq, hc, hv', hb, ha, hbit, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by simp [UScalarTy.numBits]; omega))
      rw [step0 k hk, hback', Nunatak.set_at _ _ _ _ (by rw [hback]; simp; omega), hback,
        Nunatak.set_at _ _ _ _ (by omega)]
      split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 <;> try omega
      · rw [hz', UScalar.val_or, ho', hback, Nunatak.set_at _ _ _ _ (by omega), if_neg (by omega), hd', c1]
      · rw [hz, UScalar.val_or, ho, hu', c4]
      · simp
    · have h5 : 3 * i.val % 8 ≤ 5 := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, by simp [hback, lp], fun k hk => ?_⟩
      rw [step0 k hk, hback, Nunatak.set_at _ _ _ _ (by omega)]
      split_ifs with c1 c2 c3 c4 c5 <;> try omega
      · rw [hz, UScalar.val_or, ho, hu', c1]
      · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx8 (Nat.pow_le_pow_right (n := 2) (i := 3) (by norm_num) (by omega)))]; simp
      · simp
  · rintro it it' p e ⟨lp, hp⟩
    simp only [link.Fact.encode_loop.body, e, bind_tc_ok]
    have key := bytes_digits p.val 480 N lp fun k hk => by rw [hp k hk, nl, Nunatak.window_mod _ _ _ _ (by omega)]
    exact ⟨p, rfl, key⟩
theorem u32_bytes (x : U32) : bytes (core.num.U32.to_le_bytes x).to_slice.val = le 4 x.val := by
  rw [to_slice_val, u32_to_le]
@[step] theorem fact_encode_spec (f : link.Fact) (y : Told) (h : IsTold f y) :
    link.Fact.encode f ⦃ b => bytes b.val = y.bytes ⦄ := by
  have := usize_big
  cases f <;> cases y <;> simp only [IsTold] at h <;> unfold link.Fact.encode <;> simp only [lift, bind_tc_ok]
  · rename_i nu g _ _
    obtain ⟨rfl, h⟩ := h
    step as ⟨o, ho⟩
    have lo : o.val.length = 1 := by simp [ho]
    step as ⟨o1, ho1⟩
    step with rounding_bytes as ⟨n, hn⟩
    step with Nunatak.zeros core.clone.CloneU8 (fun _ => rfl) 0#u8 n as ⟨p, hp⟩
    have hb : ∀ x ∈ nats g.val, x < 2 ^ 3 := fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (h ▸ hx)
      exact ZMod.val_lt _
    step with rounding_pack g p h.length hb (by rw [hp, hn, List.length_replicate])
      (fun k hk => by rw [hp, hn, getElem!_pos _ k (by rwa [List.length_replicate]), List.getElem_replicate]; rfl) as ⟨p1, hp1⟩
    have l1 : p1.val.length = 480 := by rw [← bytes_length, hp1, le_length]
    rw [show nats g.val = _ from h, ← Nunatak.bitPack_eq 3 (n := 5 * 256)] at hp1
    step with extend_spec o1 p1.deref (by simp [ho1, ho, l1]; omega) as ⟨r, hr⟩
    rw [hr, ho1, ho, bytes_append, bytes_append, u32_bytes, deref_val, hp1]; rfl
  · obtain ⟨rfl, rfl⟩ := h
    step as ⟨o, ho⟩
    have lo : o.val.length = 1 := by simp [ho]
    step as ⟨o1, ho1⟩
    have lo1 : o1.val.length = 5 := by simp [ho1, lo]
    step as ⟨r, hr⟩
    rw [hr, ho1, ho, bytes_append, bytes_append, u32_bytes, u32_bytes]; rfl
  · subst h
    step as ⟨o, ho⟩
    have lo : o.val.length = 1 := by simp [ho]
    step as ⟨r, hr⟩
    rw [hr, ho, bytes_append, u32_bytes]; rfl
theorem told_length (y : Told) : y.bytes.length ≤ 485 := by cases y <;> simp [Told.bytes]
theorem fact_code_spec (Z : Seals) (kd mu : Std.Array U8 64#usize) (f : link.Fact) (y : Told) (hd : bytes kd.val = Z.kd)
    (h : IsTold f y) : link.fact_code kd mu f ⦃ r => bytes r.val = Z.code (bytes mu.val) y ∧ r.val.length ≤ 621 ⦄ := by
  have := usize_big
  have := told_length y
  unfold link.fact_code
  simp only [lift, bind_tc_ok]
  step with code_fixed_spec (alloc.vec.Vec.new U8) kd.to_slice (by simp; omega) as ⟨a, ha⟩
  have la : a.val.length = 64 := by simpa using congrArg List.length ha
  step with code_fixed_spec a mu.to_slice (by simp; omega) as ⟨b, hb⟩
  have lb : b.val.length = 128 := by simpa [la] using congrArg List.length hb
  step with fact_encode_spec f y h as ⟨v, hv⟩
  have lv : v.val.length = y.bytes.length := by simpa using congrArg List.length hv
  step with code_string_spec b v.deref (by simp; omega) as ⟨r, hr⟩
  have lr := congrArg List.length hr
  simp only [bytes_length, List.length_append, le_length, deref_val] at lr
  refine ⟨?_, by omega⟩
  rw [hr, hb, ha, deref_val, hv, lv, to_slice_val, to_slice_val, hd]; simp [Seals.code]
theorem le_cast (x : Usize) : le 4 (UScalar.cast .U32 x).val = le 4 x.val := by
  rw [UScalar.cast_val_eq]; exact Nunatak.Gf.le_mod 4 x.val
variable [nunatak_stateless.Ext] {O : Oracles}
/-- The cookie under any key. With Z.mac = O.mac, Z.kd and Z.cookie e as the keys, it is Z.cookieOf. -/
theorem cookie_spec (R : Runs O) (Z : Seals) (e : ℕ) (k : Std.Array U8 32#usize) (kd mu : Std.Array U8 64#usize)
    (f : link.Fact) (y : Told) (hm : Z.mac = O.mac) (hd : bytes kd.val = Z.kd) (hk : bytes k.val = Z.cookie e)
    (h : IsTold f y) : link.cookie k kd mu f ⦃ r => bytes r.val = Z.cookieOf (bytes mu.val) e y ⦄ := by
  unfold link.cookie
  simp only [lift, bind_tc_ok]
  step with fact_code_spec Z kd mu f y hd h as ⟨v, hv, lv⟩
  refine spec_mono (R.mac _ _ _ (by simp [Brief]) (by simp [Brief]; omega)) fun r hr => ?_
  rw [hr, hk, deref_val, hv, Seals.cookieOf, hm]; rfl
theorem directed_spec (R : Runs O) (Z : Seals) («by» : ℕ) (k : Std.Array U8 32#usize) (kd mu : Std.Array U8 64#usize)
    (o e : Usize) (f : link.Fact) (y : Told) (hm : Z.mac = O.mac) (hd : bytes kd.val = Z.kd)
    (hk : bytes k.val = Z.pair «by» (if «by» = o.val then e.val else o.val)) (h : IsTold f y) :
    link.directed k kd mu o e f ⦃ r => bytes r.val = Z.directed (bytes mu.val) «by» o.val e.val y ⦄ := by
  have := usize_big
  unfold link.directed
  simp only [lift, bind_tc_ok]
  step with fact_code_spec Z kd mu f y hd h as ⟨v, hv, lv⟩
  step with code_number_spec v _ (by omega) as ⟨a, ha⟩
  have la : a.val.length = v.val.length + 4 := by simpa using congrArg List.length ha
  step with code_number_spec a _ (by omega) as ⟨b, hb⟩
  have lb : b.val.length = a.val.length + 4 := by simpa using congrArg List.length hb
  refine spec_mono (R.mac _ _ _ (by simp [Brief]) (by simp [Brief]; omega)) fun r hr => ?_
  rw [hr, hk, deref_val, hb, ha, hv, le_cast, le_cast, Seals.directed, hm]; rfl

end Refine.Stateless
