import FaestRefine.Proof.Challenge
import Faest.Proof.Wire
import Faest.Proof.BitsLin
/-! signature.rs -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem bitsL_drop {n : Nat} (l : List (BitVec n)) (k : Nat) : bitsL (l.drop k) = (bitsL l).drop (k * n) := by
  by_cases h : k ≤ l.length
  · conv_rhs => rw [← List.take_append_drop k l, bitsL, List.flatMap_append]
    exact (List.drop_left' ((bitsL_length _).trans (by simp [h]))).symm
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by simpa using Nat.mul_le_mul_right _ (by omega)), bitsL_nil]

theorem bitsL_zero {n : Nat} (l : List (BitVec n)) : (∀ b ∈ bitsL l, b = false) ↔ ∀ x ∈ l, x = 0 := by
  simp only [bitsL, toBits, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h x hx => bv_ext fun i hi => by simpa using h _ ⟨x, hx, i, hi, rfl⟩, by rintro h _ ⟨x, hx, i, _, rfl⟩; simp [h x hx]⟩

theorem bitsL_chunks {n m : Nat} {l : Bits} (h : m * n ≤ l.length) : bitsL (chunks n m l).toList = l.take (m * n) := by
  induction m with
  | zero => simp [bitsL, List.eq_nil_of_length_eq_zero Vector.length_toList]
  | succ m ih =>
    rw [Nat.succ_mul] at h ⊢
    rw [List.take_add, ← ih (by omega), ← toBits_ofBits_take (by simp; omega)]
    simp [chunks, bitsL, Vector.toList_ofFn, List.ofFn_succ_last, -List.ofFn_succ]

theorem split_spec (s : Slice U8) (n : Usize) {k r : Nat} (h : 8 * s.length = k + r) (hk : 8 * n.val = k) :
    core.slice.Slice.split_at s n ⦃ (a : Slice U8) (b : Slice U8) =>
      8 * a.length = k ∧ bits a.val = (bits s.val).take k ∧ bits b.val = (bits s.val).drop k ∧ 8 * b.length = r ⦄ := by
  subst hk
  step as ⟨a, b, h1, _, h2, h3⟩
  exact ⟨by rw [h1], by rw [h2, bits_take], by rw [h3, bits_drop], by omega⟩

theorem rows_spec (rows lanes : Usize) (s : Slice U8) {l : Bits} {m n : Nat} (hm : rows.val = m) (hn : lanes.val = n) (h8 : n % 8 = 0)
    (hs : 8 * s.length = m * n) (h : bits s.val = l.take (m * n)) :
    BitMatrix.from_bytes rows lanes s ⦃ M => Rows M (chunks n m l) ⦄ := by
  subst hm hn
  have e : 8 * ((lanes.val + 7) / 8) = lanes.val := by omega
  refine spec_mono (matrix_from_bytes_spec rows lanes s (by rw [← e, Nat.mul_left_comm] at hs; omega)) fun M hM => hM.congr fun r hr j hj => ?_
  have : lanes.val * r + j < rows.val * lanes.val := by
    have := Nat.mul_le_mul_right lanes.val (Nat.succ_le_of_lt hr); rw [Nat.succ_mul, Nat.mul_comm r] at this; omega
  rw [e, h, chunks, getD_ofFn _ _ hr, getLsbD_ofBits]
  simp [hj, this, Nat.mul_comm r]

theorem elements_spec (N : Usize) (s : Slice U8) {l : Bits} {m : Nat} (hm : N.val = m) (hs : s.length = 16 * m)
    (h : bits s.val = l.take (m * 128)) : hash.decode N s ⦃ a => a.val = ((chunks 128 m l).map GF.mk).toList ⦄ := by
  subst hm
  step as ⟨a, ha⟩
  refine ha.trans (List.ext_getElem (by simp [tab]) fun i hi _ => ?_)
  have : i < N.val := by simpa [tab] using hi
  simp [tab, chunks, h, List.drop_take, Nat.mul_comm i, Faest.ofBits_take _ _ (show 128 ≤ N.val * 128 - 128 * i by omega)]

theorem field_spec (N : Usize) (s : Slice U8) (start : Usize) (n k : Nat) (hn : 8 * N.val = n) (hk : 8 * start.val = k)
    (hl : start.val + N.val ≤ s.length) : hash.array N s start ⦃ a => Enc a.val (ofBits n ((bits s.val).drop k)) ⦄ := by
  subst hn hk
  step as ⟨a, ha⟩
  rw [Enc, ha, bits_take, bits_drop, toBits_ofBits_take (by simp; scalar_tac)]

theorem unpad_spec (s : Slice U8) (count : Usize) (ns : List K) (h : bits s.val = bitsL (ns.map (·.val))) :
    signature.unpad s count ⦃ r => (r.isSome ↔ count.val ≤ ns.length ∧ ∀ x ∈ (ns.map (·.val)).drop count.val, x = 0) ∧
      ∀ v ∈ r, v.val = ns.take count.val ⦄ := by
  have hl : s.val.length = 16 * ns.length := by have := congrArg List.length h; simp at this; omega
  simp only [signature.unpad]
  step as ⟨n, hn⟩
  split
  · simp; scalar_tac
  have hc : count.val ≤ ns.length := by scalar_tac
  step as ⟨k, hk⟩
  have h0 : signature.unpad_loop0 ⟨k, s.len⟩ s 0#u8 ⦃ r => r = 0#u8 ↔ ∀ x ∈ (s.val.drop k.val).map (·.bv), x = 0 ⦄ := by
    refine index_loop _ (fun j (r : U8) => k.val ≤ j ∧ (r = 0#u8 ↔ ∀ x ∈ ((s.val.take j).drop k.val).map (·.bv), x = 0)) _ _ _ _
      (by scalar_tac) (by simp) ?_ ?_
    · intro i it it' r hi e ⟨h1, h2⟩
      simp only [signature.unpad_loop0.body, e, Std.lift, bind_tc_ok]
      step as ⟨x, hx⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [List.take_succ_eq_append_getElem (by scalar_tac), ← hx, List.drop_append_of_le_length (by simp; scalar_tac),
        List.map_append, List.forall_mem_append, ← h2]
      simp [UScalar.eq_equiv_bv_eq]
    · intro it it' r e h
      simpa [signature.unpad_loop0.body, e] using h.2
  step with h0 as ⟨x, hx⟩
  rw [← bitsL_zero, show bitsL _ = bits (s.val.drop k.val) from List.flatMap_map .., bits_drop, h, hk,
    show 8 * (16 * count.val) = count.val * 128 by omega, ← bitsL_drop, bitsL_zero] at hx
  rw [← hx]
  split
  · simp_all
  have h1 : signature.unpad_loop1 ⟨0#usize, count⟩ s (.with_capacity _ count) ⦃ v => v.val = ns.take count.val ⦄ := by
    refine index_loop _ (fun j (v : alloc.vec.Vec K) => v.val = ns.take j) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' v hi e hv
      simp only [signature.unpad_loop1.body, e, bind_tc_ok]
      step as ⟨j, hj⟩; step as ⟨a, ha⟩; step as ⟨g, hg⟩; step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      have := ofBits_drop_bitsL (ns.map (·.val)) [] i.val (by simp; omega)
      rw [hw, hv, List.take_succ_eq_append_getElem (by omega), hg, ha, bits_take, bits_drop, h, hj, Faest.ofBits_take _ _ (by simp),
        show 8 * (16 * i.val) = i.val * 128 by omega, ← List.append_nil (bitsL _), this, List.getElem_map]
    · intro it it' v e h
      simpa [signature.unpad_loop1.body, e] using h
  step with h1
  simp_all; assumption

theorem toggle_mask_spec (v : params.Variant) (a : Std.Array K 6#usize) (m : Bytes 32#usize) (x : Vector K 6) (mu : E.C.Mu)
    (ha : a.val = x.toList) (hm : Enc m.val mu) : signature.toggle_mask v a m ⦃ r => r.val = (unmask E v mu x).toList ⦄ := by
  cases v <;> simp only [signature.toggle_mask, params.Variant.Insts.CoreCmpPartialEqVariant.eq, Std.lift, bind_tc_ok]
  · rw [if_neg (by simp [params.Variant.read_discriminant])]; exact (spec_ok _).2 ha
  rw [if_pos (by decide)]
  step*
  have h0 : mask.val[0] = E.C.mu0 mu ∧ mask.val[1] = E.C.mu1 mu := by
    simp only [mask_post, Array.val_to_slice, show bits m.val = _ from hm, tab, List.getElem_map, List.getElem_range]
    rw [← extract_ofBits (n := 2 * 128) _ (by omega), ← extract_ofBits (n := 2 * 128) _ (by omega), Faest.ofBits_toBits]
    exact ⟨rfl, rfl⟩
  obtain ⟨⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩, hx⟩ := x <;> cases hx
  clear mask_post
  simp [*, unmask, addMu]

theorem parse_spec {k : keys.PublicKey} {pk : PK E.P} (h : KeyOf E k pk) (m : Bytes 32#usize) (mu : E.C.Mu) (hm : Enc m.val mu)
    (b : Slice U8) : signature.Signature.parse k m b ⦃ r => match r, Signature.parse E.P (bits b.val) with
      | none, none => True
      | some _, none => False
      | none, some σ => E.C.grindOk σ.ch3 = false ∨ E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = false
      | some s, some σ => E.C.grindOk σ.ch3 = true ∧ E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true ∧
          SignatureOf E s k.scheme.variant mu σ ⦄ := by
  have hs := E.sizes
  have ho := E.open_le
  have ht : 0 < E.tau := Params.tau_pos E.ok
  have e1 := E.p_ell; have e2 := E.p_tau; have e3 := E.p_open
  have hd : params.DEGREE.val = 7 ∧ params.N_MULT.val = 312 := by simp [params.DEGREE, params.N_MULT]
  have b1 : (E.tau - 1) * E.ell ≤ 17 * 960 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : (E.tau - 1) * E.ell % 8 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (by omega) _)
  simp only [signature.Signature.parse, h.params, Std.lift, bind_tc_ok]
  step with signature_bytes_spec as ⟨n, hn⟩
  unfold Signature.parse
  split
  · rw [if_neg (by simp; scalar_tac)]; simp
  have hl : (bits b.val).length = E.P.sigLen := by simp; scalar_tac
  rw [if_pos hl]
  simp only [Params.sigLen, Nat.add_assoc, length_bits] at hl
  step as ⟨t, ht⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  step with split_spec (h := hl) as ⟨c, r1, c1, c2, h1, hl⟩
  step as ⟨nm, hnm⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  step with split_spec (h := hl) as ⟨cm, r2, m1, m2, h2, hl⟩
  step as ⟨_, _⟩
  step with split_spec (h := hl) as ⟨u, r3, u1, u2, h3, hl⟩
  step as ⟨_, _⟩
  step with split_spec (h := hl) as ⟨d, r4, d1, d2, h4, hl⟩
  step as ⟨_, _⟩; step as ⟨_, _⟩
  step with split_spec (h := hl) as ⟨a, r5, a1, a2, h5, hl5⟩
  step with leaf_commitment_bytes_spec as ⟨w, hw⟩
  step as ⟨_, _⟩
  · exact (Nat.mul_le_mul (show _ ≤ 17 by omega) (show _ ≤ 48 by omega)).trans (by scalar_tac)
  step with split_spec (h := hl5) as ⟨cs, r6, s1, s2, h6, hl6⟩
  step as ⟨_, _⟩
  step with split_spec (h := hl6) as ⟨p, r7, p1, p2, h7, hl⟩
  simp only [Signature.read, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, List.drop_drop]
  step with field_spec (n := 128) (k := 0) as ⟨ch, hch⟩
  rw [List.drop_zero] at hch
  step with chall3_from_bytes_spec E (h := hch) as ⟨o, ho⟩
  obtain _ | c3 := o
  · exact (spec_ok _).2 (.inl ho)
  step with revealed_nodes_spec E ho.2 as ⟨v, hv⟩
  have hv : v.len.val = (E.C.revealed ((ofBits 128 (bits r7.val)).setWidth _)).length := by simpa using congrArg List.length hv
  have hm : ((chunks 128 E.Topen (bits r6.val)).toList.map GF.mk).map (·.val) = _ := List.map_map.trans (List.map_id _)
  step with unpad_spec (ns := (chunks 128 E.Topen (bits r6.val)).toList.map GF.mk) as ⟨o, o1, o2⟩
  · rw [hm, bitsL_chunks (by simp; scalar_tac), p2]
  rw [hm, hv] at o1
  have hok : o.isSome = E.C.openingOk ((ofBits 128 (bits r7.val)).setWidth _) (chunks 128 E.Topen (bits r6.val)).toList :=
    Bool.eq_iff_iff.2 (by simpa [openingOk] using o1)
  obtain _ | ns := o
  · exact (spec_ok _).2 (.inr hok.symm)
  step with rows_spec (m := E.tau - 1) (n := E.ell) (h := c2) as ⟨M1, g1⟩
  step with rows_spec (m := 10) (n := 312) (h := m2) as ⟨M2, g2⟩
  step with elements_spec (m := 4) (h := u2) as ⟨ut, g3⟩
  step with rows_spec (m := 1) (n := E.ell) (l := bits r3.val) as ⟨M3, g4⟩
  step with elements_spec (m := 6) (h := a2) as ⟨av, g5⟩
  step with toggle_mask_spec E (ha := g5) (mu := mu) as ⟨aw, g6⟩
  step as ⟨cv, g7⟩
  step with field_spec (n := 128) (k := 128) as ⟨iv, g8⟩
  step with field_spec (n := 32) (k := 128 + 128) as ⟨ctr, g9⟩
  refine ⟨ho.1, hok.symm, g1, g2, g3, ?_, g6, ⟨?_, by simpa using (o1.1 rfl).1, ?_⟩, ho.2, g8, ?_⟩
  · exact g4.congr fun r hr _ _ => by obtain rfl : r = 0 := by omega
                                      simp [chunks, Vector.getD]
  · rw [bitsL_chunks (by simp; scalar_tac), ← s2, g7]; rfl
  · rw [o2 ns rfl, List.map_take, hm, hv]
  · rw [u32_from_le, g9, Faest.ofBits_toBits]

end FaestRefine
