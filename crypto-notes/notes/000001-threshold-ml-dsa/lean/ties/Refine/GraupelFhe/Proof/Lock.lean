import Refine.GraupelFhe.Proof.Digits
/-! # The products with the lock secrets -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {ρ : Roots} {l : lock.Lock} {A : ℕ → RingOk} {B : ℕ → ℕ → RingOk}

theorem Lock.add_products_spec (hl : LockInv l ρ B) (out digits : Slice U32) (key half i : Usize) (hk : key.val < 5) (hh : half.val < 2)
    (hi : i.val < 8) (hd : Wide ρ 4 digits.val A) (ho : out.val = List.replicate 15360 0#u32) :
    lock.Lock.add_products l out digits key half i ⦃ r =>
      Own ρ i.val r.val (digit (∑ g ∈ range 4, A g * B (4 * key.val + g) half.val)) ⦄ := by
  have l1 := hd.1
  have l2 := hl.2.1
  have hL0 : ρ.At i.val (l.limbs.val[i.val]'(by have := hl.1.1; omega)) := hl.1.2 _ _
  unfold lock.Lock.add_products lock.Lock.add_products_loop
  refine Rust.index_loop _ (fun k v => Own ρ i.val v.val (digit (∑ g ∈ range k, A g * B (4 * key.val + g) half.val))) _ _ _ _ (by simp)
    ?_ ?_ ?_
  · refine ho ▸ (res_zeros 15360).congr fun s _ => ?_
    obtain ⟨ev, he⟩ := hL0.hom s
    rw [← he]; simp
  · intro g it it' v hg e hv
    have hg' : g.val < 4 := by simpa using hg
    simp only [lock.Lock.add_products_loop.body, e, bind_tc_ok, degree_eq, wide_eq]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨dg, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨row, e12⟩
    step with vec_limb_at hl.1 as ⟨L, hL⟩
    step as ⟨i14, e14⟩
    step with chunk_read (w := 15360) (j := 8 * g.val + i.val) as ⟨s, hs⟩
    step as ⟨i16, e16⟩
    step with vec_chunk_read (w := 15360) (j := 8 * (2 * (4 * key.val + g.val) + half.val) + i.val) as ⟨s1, hs1⟩
    have p1 := hd.at hg' hi
    have p2 := hl.2.at (g := 2 * (4 * key.val + g.val) + half.val) (by omega) hi
    rw [show (2 * (4 * key.val + g.val) + half.val) / 2 = 4 * key.val + g.val by omega,
      show (2 * (4 * key.val + g.val) + half.val) % 2 = half.val by omega, ← hs1] at p2
    rw [← hs] at p1
    step with Kernel.mac_spec hL.modulus v s s1 15360 _ _ _ (by norm_num) hv (Res.pre p1) (Res.pre p2) as ⟨v', hv'⟩
    refine ⟨v', rfl, hv'.congr fun s _ => ?_⟩
    obtain ⟨ev, he⟩ := hL.hom s
    have : Fact (prime i.val).Prime := ⟨hL.modulus.prime⟩
    have := two32_ne hL.modulus
    simp only [← he, sum_range_succ, map_add, map_mul]
    generalize (2 ^ 32 : ZMod (prime i.val)) = R at this ⊢
    field_simp
  · intro it it' v e hv
    simp only [lock.Lock.add_products_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩

theorem Lock.divided_spec (hρ : HasRoots l.limbs.val ρ) (x : alloc.vec.Vec U32) (y : RingOk) (hx : Wide ρ 1 x.val fun _ => y) :
    lock.Lock.divided l x ⦃ r => Slots r.val.val (coefficients.symm fun j => quotient (digit y) j) ⦄ := by
  have lx := hx.1
  have own (i : ℕ) (hi : i < 8) : Own ρ i (chunk 15360 i x.val) (digit y) := by simpa using hx.at (g := 0) one_pos hi
  unfold lock.Lock.divided lock.Lock.divided_loop
  simp only [degree_eq, limbs_eq, bind_tc_ok]
  step as ⟨i1, e1⟩
  step with vec_from_read as ⟨s1, hs1⟩
  step with Centred.from_slots_spec (ρ := ρ) 2#usize (alloc.vec.Vec.deref l.limbs) 6#usize s1 (digit y)
    (by rw [deref_val]; exact hρ) (by simp) (by simp) (by rw [hs1, List.length_drop]; simp; omega) (fun i hi => by
      have hi' : i < 2 := hi
      rw [show chunk 15360 i s1.val = chunk 15360 (6 + i) x.val from List.ext_getElem? fun k => by
        simp only [hs1, chunk, List.getElem?_take, List.getElem?_drop]
        split_ifs <;> first | rfl | omega | (congr 1; omega)]
      exact own (6 + i) (by omega)) as ⟨rest, hc⟩
  replace hc : IsCentred rest (from' 6) fun j => (digit y j : ZMod lockSpecial).valMinAbs := by rw [← special_eq]; exact hc
  step as ⟨i3, e3⟩
  step as ⟨o, eo⟩
  have lo : o.val.val.length = 6 * 15360 := by rw [eo, List.length_replicate]; omega
  step as ⟨m0, hm0, _⟩
  let P (i : ℕ) (t : List U32) : Prop := Res t 15360 fun s => 2 ^ 32 * slotOf i s fun k => ((quotient (digit y) k).val : ℕ)
  refine Rust.index_loop _ (fun k (z : alloc.vec.Vec U32 × Words × alloc.vec.Vec U32) => z.1.val.length = 8 * 15360 ∧
    (∀ j, k ≤ j → chunk 15360 j z.1.val = chunk 15360 j x.val) ∧ Chunks 15360 k P z.2.1.val.val o.val.val ∧ z.2.2.val.length = 15360)
    _ _ _ _ (by simp) ⟨lx, fun _ _ => rfl, Chunks.zero, by rw [hm0, List.length_replicate]⟩ ?_ ?_
  · rintro i it it' ⟨u, out, moved⟩ hi e ⟨lu, hu, hout, lm⟩
    dsimp only at lu hu hout lm
    have hi' : i.val < 6 := by simpa using hi
    have lout : out.val.val.length = 6 * 15360 := hout.1.trans lo
    simp only [lock.Lock.divided_loop.body, e, bind_tc_ok, degree_eq, special_two, zz_mut, alloc.vec.Vec.deref_mut, lift]
    step with vec_limb_at hρ as ⟨L, hL⟩
    step with vec_limb_at hρ as ⟨L', hL'⟩
    step with Kernel.p_spec hL'.modulus as ⟨p, hp⟩
    step with Centred.on_spec rest L moved.slice _ _ i.val (by simp) hc hL lm as ⟨s1, h1⟩
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    step as ⟨a5, f5⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s2, bk, hs2, hbk⟩
    have p2 : Own ρ i.val s2.val (digit y) := by rw [hs2, hu _ le_rfl]; exact own _ (by omega)
    step with Kernel.sub_spec hL.modulus s2 (alloc.vec.Vec.deref ⟨s1⟩) 15360 _ _ (by norm_num) p2
      (by rw [deref_val]; exact Res.pre h1) as ⟨s4, h4⟩
    have q1 := hbk s4 h4.1
    have := q1.1
    step as ⟨a7, f7⟩
    step as ⟨a8, f8⟩
    step as ⟨a10, f10⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s5, bk1, hs5, hbk1⟩
    rw [q1.2.1] at hs5
    have b1 := hL.modulus.large
    step as ⟨i11, e11⟩
    have h5 : p.val.Prime := hp ▸ hL.modulus.prime
    step as ⟨i12, e12⟩
    step with Kernel.smul_spec hL.modulus s5 i12 15360 _ (by norm_num) (hs5 ▸ h4) as ⟨s7, h7⟩
    have q2 := q1.trans (hbk1 s7 h7.1)
    have := q2.1
    step as ⟨a14, f14⟩
    step as ⟨a15, f15⟩
    step as ⟨a17, f17⟩
    step with vec_chunk_read (w := 15360) (j := i.val) as ⟨s8, hs8⟩
    rw [q2.2.1] at hs8
    step as ⟨a19, f19⟩
    step as ⟨a20, f20⟩
    step as ⟨a22, f22⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s9, bk2, hs9, hbk2⟩
    have l9 : s9.val.length = 15360 := by rw [hs9]; exact chunk_length (by omega)
    have : Fact (prime i.val).Prime := ⟨hL.modulus.prime⟩
    have e13 : (i12.val : ZMod (prime i.val)) = (lockSpecial : ZMod (prime i.val))⁻¹ := by
      rw [e12, inv_cast hp, e11, Array.val_to_slice, rest.primes.property, but_congr hc.1, hp, ZMod.natCast_mod]
      exact congrArg (fun n : ℕ => (n : ZMod (prime i.val))⁻¹) ((one_mul _).trans ((but_all _ 2).trans special_eq))
    have p8 : Res s8.val 15360 fun s => 2 ^ 32 * wholeValue (ρ.ψ i.val) (ρ.z i.val) (ρ.u i.val)
        (fun k => (((quotient (digit y) k).val : ℕ) : ZMod (prime i.val))) s := hs8 ▸ h7.congr fun s _ => by
      simp only [e13, down_quotient hi', Roots.value, wholeValue, valueAt, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    step with to_common_order_spec hL s8 s9 _ _ p8 l9 as ⟨s10, h10⟩
    exact ⟨_, rfl, q2.1.trans lu, fun j hj => (q2.2.2 j (by omega)).trans (hu j (by omega)), hout.step (hbk2 s10 h10.1) h10, h1.1⟩
  · rintro it it' ⟨u, out, moved⟩ e ⟨-, -, hout, -⟩
    simp only [lock.Lock.divided_loop.body, e, bind_tc_ok]
    refine ⟨out, rfl, slots_iff.2 ⟨hout.1.trans lo, fun i hi => (hout.2.1 i hi).congr fun s _ => congrArg _ (valueAt_congr fun k hk => ?_)⟩⟩
    rw [limbOf, coefficient, dif_pos (show k < 60 * 256 from hk), LinearEquiv.apply_symm_apply]

theorem Lock.half_spec (hl : LockInv l ρ B) (digits : Slice U32) (key half : Usize) (hk : key.val < 5) (hh : half.val < 2)
    (hd : Wide ρ 4 digits.val A) : lock.Lock.half l digits key half ⦃ r =>
      Slots r.val.val (coefficients.symm fun j => quotient (digit (∑ g ∈ range 4, A g * B (4 * key.val + g) half.val)) j) ⦄ := by
  unfold lock.Lock.half lock.Lock.half_loop
  simp only [degree_eq, wide_eq, bind_tc_ok]
  step as ⟨i2, e2⟩
  step as ⟨s0, h0, _⟩
  have l0 : s0.val.length = 8 * 15360 := by rw [h0, List.length_replicate]; omega
  let P (i : ℕ) (t : List U32) : Prop := Own ρ i t (digit (∑ g ∈ range 4, A g * B (4 * key.val + g) half.val))
  apply spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => Chunks 15360 8 P v.val s0.val)
  swap
  · intro v hv
    exact Lock.divided_spec hl.1 v _ ⟨hv.1.trans l0, fun m hm => by rw [Nat.mod_eq_of_lt hm]; exact hv.2.1 m hm⟩
  refine Rust.index_loop _ (fun k v => Chunks 15360 k P v.val s0.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro i it it' v hi e hv
    have hi' : i.val < 8 := by simpa using hi
    have hvl := hv.1
    simp only [lock.Lock.half_loop.body, e, bind_tc_ok, degree_eq]
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    step as ⟨a5, f5⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s, bk, hs, hbk⟩
    rw [hv.2.2 _ le_rfl, h0, chunk_replicate (by omega)] at hs
    step with Lock.add_products_spec hl s digits key half i hk hh hi' hd hs as ⟨s1, h1⟩
    exact ⟨_, rfl, hv.step (hbk s1 h1.1) h1⟩
  · intro it it' v e hv
    simp only [lock.Lock.half_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩

theorem Lock.product_spec {T : Table} (hl : LockInv l ρ (rowElement T)) (digits : alloc.vec.Vec U32) (key : Usize) (k : Fin 5)
    (both : Bool) (ct : Graupel.Ciphertext) (hk : key.val = k.val) (hd : Wide ρ 4 digits.val (digitElement ct)) :
    lock.Lock.product l (alloc.vec.Vec.deref digits) key both ⦃ c =>
      HoldsHalves both c (T.timesLockSecret k ct) ∧ (both = false → c.c0.val.val = []) ⦄ := by
  rw [← deref_val] at hd
  have hk' : key.val < 5 := by omega
  unfold lock.Lock.product
  rw [times_eq, halfProduct, halfProduct, ← hk]
  cases both
  · simp only [Bool.false_eq_true, if_false]
    step as ⟨c0, h0⟩
    step with Lock.half_spec hl _ key 1#usize hk' (by simp) hd as ⟨c1, h1⟩
    exact ⟨⟨nofun, h1⟩, h0⟩
  · simp only [if_true]
    step with Lock.half_spec hl _ key 0#usize hk' (by simp) hd as ⟨c0, h0⟩
    step with Lock.half_spec hl _ key 1#usize hk' (by simp) hd as ⟨c1, h1⟩
    exact ⟨⟨fun _ => h0, h1⟩, nofun⟩

@[step] theorem Lock.products_spec (l : lock.Lock) (T : Table) (delta reject : opening.Ciphertext) (first : Bool)
    (d e : Graupel.Ciphertext) (hl : IsLock l T) (hd : HoldsCiphertext delta d) (he : HoldsCiphertext reject e) :
    lock.Lock.products l delta reject first ⦃ out => ∀ k : Fin 5, ∃ c, out.val[k.val]? = some c ∧
      HoldsHalves first c (T.timesLockSecret k (if k = 4 then e else d)) ∧ (first = false → c.c0.val.val = []) ⦄ := by
  obtain ⟨rows, hr, el⟩ := hl
  obtain ⟨l', el', ρ, hl⟩ := spec_imp_exists (Lock.from_rows_spec rows T hr)
  obtain rfl : l' = l := by simpa using el'.symm.trans el
  unfold lock.Lock.products
  step with Lock.digits_spec hl.1 delta d hd as ⟨u, hu⟩
  step with Lock.digits_spec hl.1 reject e he as ⟨v, hv⟩
  step with Lock.product_spec hl u 0#usize 0 first d rfl hu as ⟨c0, h0⟩
  step with Lock.product_spec hl u 1#usize 1 first d rfl hu as ⟨c1, h1⟩
  step with Lock.product_spec hl u 2#usize 2 first d rfl hu as ⟨c2, h2⟩
  step with Lock.product_spec hl u 3#usize 3 first d rfl hu as ⟨c3, h3⟩
  step with Lock.product_spec hl v 4#usize 4 first e rfl hv as ⟨c4, h4⟩
  intro k
  fin_cases k
  · exact ⟨c0, rfl, by exact ⟨h0, ‹_›⟩⟩
  · exact ⟨c1, rfl, by exact ⟨h1, ‹_›⟩⟩
  · exact ⟨c2, rfl, by exact ⟨h2, ‹_›⟩⟩
  · exact ⟨c3, rfl, by exact ⟨h3, ‹_›⟩⟩
  · exact ⟨c4, rfl, by exact ⟨h4, ‹_›⟩⟩

end Refine.GraupelFhe
