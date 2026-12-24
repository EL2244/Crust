import Refine.GraupelKeygen.Proof.Rounds
import Refine.Graupel.Proof.Fips
import Refine.Graupel.Proof.Residues
import Refine.MoulinUnaided.Proof.WireCode
/-! # src/upload.rs: the seeds and t -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X

/-- The number that four words hold. -/
def wide (a : Array U64 4#usize) : ℕ := Nat.ofDigits (2 ^ 64) (nats a.val)
theorem four (a : Array U64 4#usize) : ∃ w x y z, a.val = [w, x, y, z] := by
  have := a.property
  match a.val, this with
  | [w, x, y, z], _ => exact ⟨w, x, y, z, rfl⟩
theorem carry_spec (p : U64) (hp : p.val < 2 ^ 44) (s : Array U64 4#usize) (c : U128) (hc : c.val < 2 ^ 64) :
    upload.powers_sum_loop0_loop0 ⟨0#usize, 4#usize⟩ p s c ⦃ r => wide r = (wide s * p.val + c.val) % 2 ^ 256 ⦄ := by
  unfold upload.powers_sum_loop0_loop0
  refine index_loop _ (fun k (x : Array U64 4#usize × U128) => x.2.val < 2 ^ 64 ∧ x.1.val.drop k = s.val.drop k ∧
    Nat.ofDigits (2 ^ 64) (nats (x.1.val.take k)) + (2 ^ 64) ^ k * x.2.val = Nat.ofDigits (2 ^ 64) (nats (s.val.take k)) * p.val + c.val)
    _ _ _ _ (by simp) ⟨hc, rfl, by simp [nats]⟩ ?_ ?_
  · rintro k it it' ⟨x, d⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < 4 := by simpa using hk
    have lx : x.val.length = 4 := x.property
    have ls : s.val.length = 4 := s.property
    simp only [upload.powers_sum_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨p1, hp1⟩
    have e1 : a1.val = a.val := by rw [ha1]; scalar_tac
    have e2 : p1.val = p.val := by rw [hp1]; scalar_tac
    have la : a.val < 2 ^ 64 := by scalar_tac
    have m : a.val * p.val < 2 ^ 64 * 2 ^ 44 := Nat.mul_lt_mul'' la hp
    have m' : a1.val * p1.val < 2 ^ 108 := by rw [e1, e2]; omega
    step as ⟨t, ht⟩
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    step as ⟨x', hx'⟩
    step as ⟨d', hd'⟩
    have eu : u.val = d.val + a.val * p.val := by rw [hu, ht, e1, e2]
    have ew : w.val = u.val % 2 ^ 64 := by rw [hw, UScalar.cast_val_eq]; rfl
    have ed : d'.val = u.val / 2 ^ 64 := by rw [hd', Nat.shiftRight_eq_div_pow]
    have sa : s.val[k.val] = a := by
      have := congrArg (·[0]?) h2
      rw [ha]
      simpa [List.getElem?_drop, hk, lx, ls] using this.symm
    refine ⟨_, rfl, by show d'.val < _; omega, ?_, ?_⟩
    · show x'.val.drop _ = _
      rw [hx', Array.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, h2, List.drop_drop]
    · show Nat.ofDigits _ (nats (x'.val.take _)) + _ * d'.val = _
      rw [hx', Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl, List.take_add_one, List.getElem?_set_self (by omega),
        List.getElem?_eq_getElem (show k.val < s.val.length by omega), sa, Option.toList_some, Option.toList_some, nats_append, nats_append,
        Nat.ofDigits_append, Nat.ofDigits_append]
      simp only [nats_length, List.length_take, lx, ls, show min k.val 4 = k.val by omega, nats, List.map_cons, List.map_nil,
        Nat.ofDigits_singleton, List.length_map] at h3 ⊢
      have := Nat.mod_add_div u.val (2 ^ 64)
      rw [ew, ed]
      generalize (2 ^ 64 : ℕ) = W at this h3 ⊢
      have h5 : W ^ k.val * (u.val % W + W * (u.val / W)) = W ^ k.val * (d.val + a.val * p.val) := by rw [this, ← eu]
      rw [pow_succ]
      linarith
  · rintro it it' ⟨x, d⟩ e ⟨-, -, h3⟩
    simp only [upload.powers_sum_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have lx : x.val.length = 4 := x.property
    have ls : s.val.length = 4 := s.property
    dsimp only at h3
    rw [List.take_of_length_le (by simp [lx]), List.take_of_length_le (by simp [ls])] at h3
    have lt : wide x < (2 ^ 64) ^ (nats x.val).length := Nat.ofDigits_lt_base_pow_length (by norm_num) fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; scalar_tac
    rw [nats_length, lx] at lt
    rw [wide, wide, ← h3, show ((2 : ℕ) ^ 64) ^ (4#usize : Usize).val = 2 ^ 256 from by simp, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by simpa [wide] using lt)]
theorem powers_sum_spec (c : Slice U64) (p : U64) (hp : p.val < 2 ^ 44) :
    upload.powers_sum c p ⦃ y => bytes y.val = Wire.le 32 (Nat.ofDigits p.val (nats c.val)) ⦄ := by
  unfold upload.powers_sum upload.powers_sum_loop0 upload.powers_sum_loop1
  refine spec_bind (Pₘ := fun s => wide s = Nat.ofDigits p.val (nats c.val) % 2 ^ 256) (index_loop _
    (fun k s => wide s = Nat.ofDigits p.val (nats (c.val.drop (c.val.length - k))) % 2 ^ 256) _ _ _ _ (by simp)
    (by simp [wide, nats, Array.repeat, Nat.ofDigits]) ?_ ?_) fun s hs => ?_
  · intro k it it' s hk e h
    have hk : k.val < c.val.length := by simpa using hk
    simp only [upload.powers_sum_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨x, hx⟩
    step as ⟨d, hd⟩
    have ed : d.val = x.val := by rw [hd]; scalar_tac
    step with carry_spec p hp s d (by scalar_tac) as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    have eb : b.val = c.val.length - (k.val + 1) := by scalar_tac
    rw [hr, h, ed, ← eb, List.drop_eq_getElem_cons (i := b.val) (by omega), ← hx, show b.val + 1 = c.val.length - k.val by omega]
    simp only [nats, List.map_cons, Nat.ofDigits_cons]
    rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, add_comm, mul_comm]
  · intro it it' s e h
    simp only [upload.powers_sum_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  refine index_loop _ (fun k (y : Array U8 32#usize) => bytes (y.val.take (8 * k)) = ((s.val.take k).flatMap fun w => Rust.le 8 w.val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' y hk e h
    have hk : k.val < 4 := by simpa using hk
    have ls : s.val.length = 4 := s.property
    have ly : y.val.length = 32 := y.property
    simp only [upload.powers_sum_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨t, back, ht, lt, hback⟩
    step as ⟨w, hw⟩
    rw [show lift (core.num.U64.to_le_bytes w) = ok (core.num.U64.to_le_bytes w) from rfl, bind_tc_ok]
    generalize hz : core.num.U64.to_le_bytes w = z
    step as ⟨z1, hz1⟩
    have l1 : z1.val.length = 8 := by rw [hz1]; simp
    have : t.length = z1.length := by scalar_tac
    step as ⟨z2, hz2⟩
    refine ⟨_, rfl, ?_⟩
    have l2 : z2.val.length = 8 := hz2 ▸ l1
    have e2 : bytes z2.val = Rust.le 8 w.val := by rw [hz2, hz1, to_slice_val, ← hz, u64_to_le]
    rw [List.take_add_one, List.flatMap_append, ← h, List.getElem?_eq_getElem (by omega), ← hw, Option.toList_some, List.flatMap_singleton,
      ← e2, ← bytes_append, hback]
    congr 1
    simp only [List.setSlice!, ha, l2, ly, show min 8 (32 - 8 * k.val) = 8 by omega]
    rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega), List.take_of_length_le (l := z2.val) (by omega)]
  · intro it it' y e h
    simp only [upload.powers_sum_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at h
    obtain ⟨w0, w1, w2, w3, e4⟩ := four s
    have b0 : w0.val < 2 ^ 64 := by scalar_tac
    have b1 : w1.val < 2 ^ 64 := by scalar_tac
    have b2 : w2.val < 2 ^ 64 := by scalar_tac
    have b3 : w3.val < 2 ^ 64 := by scalar_tac
    rw [wide, e4, show nats [w0, w1, w2, w3] = [w0.val, w1.val, w2.val, w3.val] from rfl] at hs
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil] at hs
    rw [h, e4, le_eq, show 32 = 8 + (8 + (8 + 8)) from rfl, Refine.Graupel.le_add, Refine.Graupel.le_add, Refine.Graupel.le_add]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    generalize Nat.ofDigits p.val (nats c.val) = N at hs ⊢
    refine congrArg₂ _ (Refine.Graupel.le_congr ?_) (congrArg₂ _ (Refine.Graupel.le_congr ?_) (congrArg₂ _ (Refine.Graupel.le_congr ?_)
      (Refine.Graupel.le_congr ?_))) <;> omega
theorem seeds_spec (c : Array U64 12#usize) (p : U64) (v : Public) (hc : Holding c.val (v.coin 0)) (hp : p.val = Moulin.P) :
    upload.seeds c p ⦃ r => fixed 32 r.1.val = v.rho ∧ bytes r.2.val = v.seed ⦄ := by
  have h44 : p.val < 2 ^ 44 := by rw [hp]; norm_num
  unfold upload.seeds
  step as ⟨s, hs⟩
  step with powers_sum_spec s p h44 as ⟨a, ha⟩
  step as ⟨s1, hs1⟩
  step with powers_sum_spec s1 p h44 as ⟨b, hb⟩
  refine ⟨?_, ?_⟩
  · rw [Rust.fixed, ha, hp, Public.rho, List.map_take, ← hc]
    congr 3
    simp [hs, nats, List.slice, List.map_take]
  · rw [hb, hp, Public.seed, ← hc, hs1, to_slice_val]

theorem t_part_spec [graupel_keygen.Ext] (h : Hashes U) (ρ) (s : Slice I64) (ξ : ℕ → ℤ) (hs : ints s.val = part ξ At.s 2816)
    (small : ∀ k, |ξ k| < 2 ^ 52) : upload.t_part ρ s ⦃ v => Below q v.val (tPart U ξ (fixed 32 ρ.val)) ⦄ := by
  have ls : s.val.length = 2816 := by simpa [part] using congrArg List.length hs
  have gs (i : ℕ) (hi : i < 2816) : (s.val[i]'(ls ▸ hi)).val = ξ (At.s + i) := by
    have := congrArg (·[i]?) hs
    simpa [ints, part, upTo, hi, ls] using this
  have qv : graupel.fips.Q ⦃ x => x.val = q ⦄ := by
    unfold graupel.fips.Q; step*; rw [UScalar.cast_val_eq, Mldsa.Q_val]; rfl
  unfold upload.t_part
  simp only [Refine.Graupel.Residues.zz_new, Refine.Graupel.Residues.zz_get, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨s2, h2, l2⟩
  step with qv as ⟨p, hp⟩
  have g2 (i) (hi : i < s2.val.length) : s2.val[i].val = ξ (At.s + i) := by
    rw [← gs i (by scalar_tac)]; simp only [h2, List.slice, List.getElem_take, List.getElem_drop, Nat.zero_add]
  step with residues_spec s2 p (by rw [hp]; decide) (fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [g2]; exact (small _).trans (by norm_num)) as ⟨low, hlow⟩
  have ll : low.val.val.length = 1280 := by have := congrArg List.length hlow; simp at this; scalar_tac
  have gl (i) (hi : i < 1280) : low.val.val[i]!.val = ((ξ (At.s + i) : ℤ) : Fq).val := by
    have := congrArg (·[i]?) hlow
    have hi' : i < s2.val.length := by scalar_tac
    simp only [nats, ints, List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (show i < low.val.val.length by omega),
      Option.map_some, Option.some.injEq, g2 i hi'] at this
    rw [getElem!_pos _ _ (by omega), this, hp]
  refine spec_bind (Pₘ := fun z : zeroize.Zeroizing (Array (Array U32 256#usize) 5#usize) =>
    ∀ r < 5, ∀ j < 256, (z.val.val[r]!).val[j]! = low.val.val[256 * r + j]!) ?_ fun z hz => ?_
  · unfold upload.t_part_loop0
    refine index_loop _ (fun k (z : zeroize.Zeroizing (Array (Array U32 256#usize) 5#usize)) =>
      ∀ r < k, ∀ j < 256, (z.val.val[r]!).val[j]! = low.val.val[256 * r + j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' z hk e g
      have hk : k.val < 5 := by simpa using hk
      have lz : z.val.val.length = 5 := z.val.property
      simp only [upload.t_part_loop0.body, e, bind_tc_ok, Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get]
      step as ⟨a, back, ha, hback⟩
      step as ⟨t, back1, ht, hback1⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨u, hu, lu⟩
      have : t.length = u.length := by rw [Slice.length, ht]; simp; scalar_tac
      step as ⟨w, hw⟩
      refine ⟨_, rfl, fun r hr j hj => ?_⟩
      simp only [hback, Array.set_val_eq]
      rcases (show r < k.val ∨ r = k.val by omega) with c | rfl
      · rw [Refine.Graupel.get_set_ne _ _ (by omega)]; exact g r c j hj
      · rw [Refine.Graupel.get_set_eq _ _ _ (by omega), hback1, Array.from_slice_val _ _ (by scalar_tac), hw, hu, hi]
        simp_lists [List.slice]
    · intro it it' z e g
      simp only [upload.t_part_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
  refine spec_bind (h.matrix ρ) ?_
  rintro m ⟨B, hB, hA⟩
  rw [Refine.Graupel.index_full, bind_tc_ok, Refine.Graupel.Residues.zz_mut, bind_tc_ok]
  step with Refine.Graupel.index_mut_full as ⟨s1, back1, hs1, hback1⟩
  have hred : Mldsa.AllRed z.val.to_slice.val 5 := by
    refine ⟨by simp, fun i hi j hj => ?_⟩
    rw [to_slice_val, hz i hi j hj, gl _ (by omega)]; exact ZMod.val_lt _
  have h6 : s1.val.length = 6 := by rw [hs1]; simp
  step with Mldsa.times_spec m B _ s1 hB hred h6.ge as ⟨s5, hr, hv, hsame⟩
  have l5 : s5.val.length = 6 := hsame.1.trans h6
  have e2 (n) (hn : n < 1536) : (U.matrix (fixed 32 ρ.val)).app (modq fun i : Fin (5 * 256) => ξ (At.s + i)) ⟨n, hn⟩ =
      ((s5.val[n / 256]!).val[n % 256]!.val : Fq) := by
    have hvq : Fips204.flat (Mldsa.vq z.val.to_slice.val 5) = modq fun i : Fin (5 * 256) => ξ (At.s + i) := by
      funext c
      simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn]
      rw [to_slice_val, hz _ c.divNat.isLt _ c.modNat.isLt, gl _ (by simp only [Fin.coe_divNat, Fin.coe_modNat]; omega),
        ZMod.natCast_zmod_val, modq]
      congr 3
      simp only [Fin.coe_divNat, Fin.coe_modNat]; omega
    have e := congrFun (congrArg Fips204.flat hv) ⟨n, hn⟩
    rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, hvq] at e
    rw [← hA]
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [Common.Mat.app]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  step as ⟨k, hk⟩
  step as ⟨k', hk'⟩
  refine spec_bind (Pₘ := fun o : zeroize.Zeroizing (alloc.vec.Vec I64) => o.val.val.length = 1536 ∧ ∀ i (hi : i < o.val.val.length),
    o.val.val[i].val = ξ (At.s + 1280 + i) + (s5.val[i / 256]!).val[i % 256]!.val) ?_ fun o ⟨lo, go⟩ => ?_
  · unfold upload.t_part_loop1
    refine index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec I64)) => o.val.val.length = k ∧ ∀ i (hi : i < o.val.val.length),
      o.val.val[i].val = ξ (At.s + 1280 + i) + (s5.val[i / 256]!).val[i % 256]!.val) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro i it it' o hi e ⟨lo, go⟩
      have hi : i.val < 1536 := by omega
      simp only [upload.t_part_loop1.body, e, bind_tc_ok, Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨x, hx⟩
      step as ⟨r, hr'⟩
      step as ⟨j, hj⟩
      step as ⟨row, hrow⟩
      step as ⟨y, hy⟩
      step as ⟨y', hy'⟩
      step as ⟨w, hw⟩
      step as ⟨o', ho'⟩
      have ey : y = (s5.val[i.val / 256]!).val[i.val % 256]! := by
        rw [hy, hrow, getElem!_pos s5.val _ (by omega), getElem!_pos _ _ (by scalar_tac)]
        simp only [hback1, Array.from_slice_val _ _ (show s5.val.length = (6#usize : Usize).val by simpa using l5), hr', hj]
      have sx := abs_lt.1 (small (At.s + 1280 + i.val))
      have ew : w.val = ξ (At.s + 1280 + i.val) + y.val := by
        have : y.val < 2 ^ 32 := by scalar_tac
        rw [hw, core.num.I64.wrapping_add_val_eq, hx, gs _ (by omega), hy', UScalar.hcast_val_eq, hb, ha, ← add_assoc,
          Int.bmod_eq_of_le (n := (y.val : ℤ)) (by simp) (by simp; omega)]
        exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
      refine ⟨_, rfl, by simp [ho', lo], fun n hn => ?_⟩
      simp only [ho', List.getElem_append]
      split
      · exact go _ _
      · have : n = i.val := by simp [ho'] at hn; omega
        subst this
        simp [ew, ey]
    · rintro it it' o e g
      simp only [upload.t_part_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hk' ▸ g⟩
  step with qv as ⟨p', hp'⟩
  step with residues_spec o.val.deref p' (by rw [hp']; decide) (fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show a ∈ o.val.val by simpa using ha)
    have := abs_lt.1 (small (At.s + 1280 + i))
    have : ((s5.val[i / 256]!).val[i % 256]!).val < 2 ^ 32 := by scalar_tac
    rw [go, abs_lt]; omega) as ⟨out, hout⟩
  step as ⟨v, hv'⟩
  rw [Below, show v.val = out.val.val from (congrArg (·.val) hv').symm.trans (by simp)]
  rw [show o.val.deref.val = o.val.val by simp] at hout
  refine hout.trans (List.ext_getElem (by rw [List.length_map, ints_length, lo, List.length_ofFn]) fun i h1 h2 => ?_)
  have hi : i < 1536 := by have := h2; rw [List.length_ofFn] at this; omega
  simp only [List.getElem_map, ints, List.getElem_ofFn, go, tPart, image, Pi.add_apply, e2 i hi, modq, hp']
  rw [hp']
  push_cast
  rw [add_comm]
end Refine.GraupelKeygen
