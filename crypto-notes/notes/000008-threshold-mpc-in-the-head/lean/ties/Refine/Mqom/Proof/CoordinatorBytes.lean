import Refine.Mqom.Proof.Coordinator
import Refine.Mqom.Proof.Reads
/-! The encoding of a presignature -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold Faest.Thr.Shamir Rounds
open mqom_threshold.sharing mqom_threshold.coordinator
variable {P : Params}

theorem public_size {p} (h : Set P p) : mqom.presignature.Public.bytes p ⦃ n => n.val = 16 * (4 * P.tau - 1) + 400 ⦄ := by
  have := h.sizes
  have := h.tau
  have := usize_big
  unfold mqom.presignature.Public.bytes
  simp only [hidden_eq, mqom.hash.Prefix.BYTES]
  step*

theorem pads_spec (s : Sharing) : record.ticket_pads s ⦃ r => r.start.val = 7 ∧ r.end.val = 11 + 3 * (ones s.holders).length ⦄ := by
  have := usize_big
  unfold record.ticket_pads record.MAC_KEY
  step with a_spec as ⟨a, ha⟩
  subst ha
  step
  step with a_spec as ⟨a, ha⟩
  subst ha
  step*

theorem blocks_injective {a b : List K} (h : a.flatMap (toBits ·.val) = b.flatMap (toBits ·.val)) : a = b := by
  have l (m : List K) : (m.flatMap (toBits ·.val)).length = 128 * m.length := length_flatMap' _ _ fun _ _ => by simp [toBits]
  have : a.length = b.length := by have := l a; have := l b; simp only [h] at *; omega
  rw [← tab_blockAt a [], h, this, tab_blockAt]

theorem set_injective {x y : U32} (e : toBits x.bv = toBits y.bv) : x = y := by
  have := congrArg (ofBits 32 <| · ++ []) e
  simp only [TfCore.ofBits_toBits] at this
  exact UScalar.eq_equiv_bv_eq .. |>.2 this

/-- What `from_bytes` reads, and when it accepts. -/
theorem from_bytes_spec {k : mqom.keys.PublicKey} (h : Set P k.params) (b : Slice U8) :
    presign.Presignature.from_bytes k b ⦃ o =>
      let head := 37 + (16 * (4 * P.tau - 1) + 400)
      let Sizes (x : U32) (t : Nat) := 2 ≤ t ∧ t ≤ (ones x).length ∧ b.val.length =
        head + (16 * ((ones x).length + 1 - t) * (4 + 3 * (ones x).length) + 16 * ((ones x).length + 1 - t) * P.entries)
      (∀ x : U32, toBits x.bv = bits ((b.val.drop 32).take 4) → Sizes x b.val[36]!.val → ∃ s, o = .Ok s) ∧
      ∀ s, o = .Ok s → let ticket := 16 * ((ones s.sharing.holders).length + 1 - s.sharing.threshold.val) *
          (4 + 3 * (ones s.sharing.holders).length)
        s.sid.val = b.val.take 32 ∧ toBits s.sharing.holders.bv = bits ((b.val.drop 32).take 4) ∧
        s.sharing.threshold.val = b.val[36]!.val ∧ Sizes s.sharing.holders s.sharing.threshold.val ∧
        (∃ u : Slice U8, u.val = (b.val.drop 37).take (head - 37) ∧ mqom.presignature.Public.from_bytes k.params u = ok (some s.public)) ∧
        bits ((b.val.drop head).take ticket) = s.shared_ticket.val.flatMap (toBits ·.val) ∧
        bits (b.val.drop (head + ticket)) = s.shared_table.val.flatMap (toBits ·.val) ⦄ := by
  have := h.sizes
  have := usize_big
  have : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  simp only [presign.Presignature.from_bytes, mqom.keys.PublicKey.set, bind_tc_ok]
  step with public_size h as ⟨i, hi⟩
  step as ⟨head, hh⟩
  split
  · exact (spec_ok _).2 ⟨fun _ _ _ _ _ => by scalar_tac, fun _ h => nomatch h⟩
  step with take_array_spec as ⟨id, hid⟩
  step with take_array_spec as ⟨a, ha⟩
  step as ⟨x, hx⟩
  rw [ha] at hx
  step as ⟨i2, h2⟩
  have h2 : i2 = b.val[36]! := by rw [h2, getElem!_pos]
  simp only [Std.lift, bind_tc_ok]
  obtain ⟨t, e, ht⟩ : ∃ t, core.convert.num.FromUsizeU8.from i2 = t ∧ t.val = b.val[36]!.val := ⟨_, rfl, by simp [h2]⟩
  simp only [e]
  split
  · exact (spec_ok _).2 ⟨fun _ _ _ => by scalar_tac, fun _ h => nomatch h⟩
  step as ⟨m, hm, hm'⟩
  split
  · exact (spec_ok _).2 ⟨fun y hy _ _ => by obtain rfl := set_injective (hy.trans hx.symm); scalar_tac, fun _ h => nomatch h⟩
  step with pads_spec as ⟨r, hr, hr'⟩
  step as ⟨c, hc, hc'⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have h7 : i7.val = 4 + 3 * (ones x).length := by omega
  have : i6.val * i7.val ≤ 16 * 33 * 100 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨tk, htk⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step with table_rows_spec h as ⟨i11, h11⟩
  have h11 : i11.val = P.entries := by rw [h11, Params.entries, Nat.add_comm]
  have : i10.val * i11.val ≤ 16 * 33 * 188 := Nat.mul_le_mul (by omega) (by simp only [h11, Params.entries]; omega)
  step as ⟨i12, h12⟩
  step as ⟨i13, h13⟩
  simp only [h6, h7, h10, h11, hc] at htk h12
  split
  · refine (spec_ok _).2 ⟨fun y hy _ _ this => ?_, fun _ h => nomatch h⟩
    obtain rfl := set_injective (hy.trans hx.symm)
    rw [← ht, ← htk, ← h12] at this
    scalar_tac
  have lb : b.val.length = head.val + (tk.val + i12.val) := by scalar_tac
  have : tk.val % 16 = 0 := by rw [htk, Nat.mul_assoc, Nat.mul_mod_right]
  have : i12.val % 16 = 0 := by rw [h12, Nat.mul_assoc, Nat.mul_mod_right]
  step as ⟨i14, h14⟩
  step as ⟨s0, hs0, ls0⟩
  obtain ⟨_, e0, v0, rfl, hv0⟩ := spec_imp_exists (decode_blocks_spec s0 (by scalar_tac))
  simp only [e0, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨s1, hs1, ls1⟩
  obtain ⟨_, e1, v1, rfl, hv1⟩ := spec_imp_exists (decode_blocks_spec s1 (by scalar_tac))
  simp only [e1, bind_tc_ok]
  step as ⟨s2, hs2, ls2⟩
  obtain ⟨o, e, ho, -⟩ := readsPublic' P k.params s2 h
  obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 fun e => ho.1 e (by scalar_tac)
  simp only [e, core.option.Option.ok_or, bind_tc_ok, spec_ok]
  refine ⟨fun _ _ _ _ _ => ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨⟩
  simp only [← htk, ← h12, ← hi, ← hh, ← hv0, ← hv1]
  refine ⟨by simpa using hid, hx, ht, by scalar_tac, by scalar_tac, by omega, ⟨s2, ?_, e⟩, ?_⟩
  · simp [hs2, List.slice, hh]
  · simp [hs0, hs1, List.slice, hh, h14]

theorem encodesPresignature' : EncodesPresignature := by
  intro P seeded _ n t corrupt k s sid pub hs ht hu hk corrected l1 l2
  obtain ⟨h1, -, h3, h4, -, -⟩ := hs.facts
  have h := hk ▸ hu.params
  have := h.sizes
  have := usize_big
  have := ones_le s.sharing.holders
  have lo : (ones s.sharing.holders).length = sid.signers.length := by simp [h1]
  have : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  have b1 : s.shared_ticket.val.length ≤ 33 * 100 := l1.le.trans (Nat.mul_le_mul (by omega) (by omega))
  have b2 : s.shared_table.val.length ≤ 33 * 188 := l2.le.trans (Nat.mul_le_mul (by omega) (by simp only [Params.entries]; omega))
  have lb {v : List U8} {m : List K} (e : bits v = m.flatMap (toBits ·.val)) : v.length = 16 * m.length := by
    have := congrArg List.length e
    rw [length_bits, length_flatMap' (k := 128) _ _ fun _ _ => by simp [toBits]] at this
    omega
  obtain ⟨v, e0, hv⟩ := spec_imp_exists (public_bytes_spec hu)
  obtain ⟨_, e, lv, -⟩ := readsPublic' P _ v.deref hu.params
  obtain rfl : some s.public = _ := by simpa using hv.symm.trans e
  replace lv : v.val.length = 16 * (4 * P.tau - 1) + 400 := by
    by_contra hn
    simpa using lv.2 (by simpa using hn)
  refine spec_imp_exists ?_
  simp only [presign.Presignature.to_bytes, e0, Std.lift, bind_tc_ok]
  step as ⟨x0, g0⟩
  replace g0 : x0.val = s.sid.val := (congrArg Slice.val g0.symm).trans (by simp)
  have l0 : x0.val.length = 32 := by simp [g0]
  step as ⟨a, ga⟩
  have la : a.val.length = 4 := a.property
  step with extend_spec as ⟨x1, g1⟩
  have : x1.val.length = 36 := by simp [g1, l0]
  step as ⟨x2, g2⟩
  have : x2.val.length = 37 := by simp [g2, this]
  step with extend_spec as ⟨x3, g3⟩
  · rw [deref_val]; omega
  have : x3.val.length = 37 + v.val.length := by simp [g3, this]
  step with encode_blocks_spec as ⟨y1, f1⟩
  · rw [deref_val]; omega
  rw [deref_val] at f1
  have := lb f1
  step with extend_spec as ⟨x4, g4⟩
  · rw [deref_val]; omega
  have : x4.val.length = x3.val.length + y1.val.length := by simp [g4]
  step with encode_blocks_spec as ⟨y2, f2⟩
  · rw [deref_val]; omega
  rw [deref_val] at f2
  have := lb f2
  refine spec_mono (extend_spec _ _ _ (fun _ _ => rfl) (by rw [deref_val]; omega)) fun b hb => ?_
  simp only [g4, g3, g2, g1, deref_val, Array.val_to_slice, List.append_assoc] at hb
  have c0 : b.val.take 32 = s.sid.val := by rw [hb, List.take_left' l0, g0]
  have c1 : (b.val.drop 32).take 4 = a.val := by rw [hb, List.drop_left' l0, List.take_left' la]
  have c2 : b.val[36]!.val = t := by
    simp [hb, List.getElem?_append_right, l0, la]
    scalar_tac
  have d : b.val.drop 37 = v.val ++ (y1.val ++ y2.val) := by
    rw [hb, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [l0])]
  obtain ⟨o, eo, q1, q2⟩ := spec_imp_exists (from_bytes_spec h b.deref)
  simp only [deref_val, c0, c1, c2, ga] at q1 q2
  have ly1 : y1.val.length = 16 * corrected * (4 + 3 * sid.signers.length) := by rw [lb f1, Nat.mul_assoc, ← l1]
  have ly2 : y2.val.length = 16 * corrected * P.entries := by rw [lb f2, Nat.mul_assoc, ← l2]
  obtain ⟨s', rfl⟩ := q1 _ rfl ⟨ht, lo ▸ h3, by rw [lo, ← ly1, ← ly2]; simp [hb, l0, lv]; omega⟩
  obtain ⟨r1, r2, r3, -, ⟨u, r4, r5⟩, r6, r7⟩ := q2 s' rfl
  obtain r2 := set_injective r2
  rw [r2, r3, lo, ← ly1, ← lv, ← List.drop_drop] at r6 r7
  rw [Nat.add_sub_cancel_left, ← lv, d, List.take_left] at r4
  rw [d, List.drop_left, List.take_left, f1] at r6
  rw [← List.drop_drop, d, List.drop_left, List.drop_left, f2] at r7
  obtain rfl : u = v.deref := Slice.ext _ _ (by simpa using r4)
  rw [← hk, hv] at r5
  obtain ⟨id, ⟨x, t'⟩, p, c, c'⟩ := s
  obtain ⟨id', ⟨x', t''⟩, p', d, d'⟩ := s'
  obtain rfl : d = c := alloc.vec.Vec.ext _ _ (blocks_injective r6).symm
  obtain rfl : d' = c' := alloc.vec.Vec.ext _ _ (blocks_injective r7).symm
  obtain rfl : id' = id := Std.Array.ext _ _ r1
  obtain rfl : t'' = t' := UScalar.eq_of_val_eq (r3.trans h4.symm)
  obtain rfl : p = p' := by simpa using r5
  obtain rfl : x' = x := r2
  exact eo

theorem readsPresignature' : ReadsPresignature := by
  intro P k b h
  classical
  obtain ⟨o, e, -, ho⟩ := spec_imp_exists (from_bytes_spec h b)
  refine ⟨o, e, fun s hs msg ticket shares => ?_⟩
  obtain ⟨-, -, -, ⟨t1, t2, lb⟩, ⟨u, -, hu⟩, l1, l2⟩ := ho s hs
  have := h.sizes
  have := usize_big
  have := ones_le s.sharing.holders
  have len (m : List K) : (m.flatMap (toBits ·.val)).length = 128 * m.length := length_flatMap' _ _ fun _ _ => by simp [toBits]
  replace l1 := congrArg List.length l1
  replace l2 := congrArg List.length l2
  simp only [len, length_bits, List.length_take, List.length_drop, lb, Nat.mul_assoc 16] at l1 l2
  obtain ⟨d, e1, Y, hY⟩ := spec_imp_exists (digests_spec h msg)
  obtain ⟨_, e0, -, hp⟩ := readsPublic' P _ u h
  obtain rfl : some s.public = _ := by simpa using hu.symm.trans e0
  obtain ⟨hp, hp'⟩ := hp _ rfl
  have err {T} (x : tf_net.error.Error) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame tf_net.error.Error) (.Err x) = ok (.Err x) := by
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  constructor
  · obtain ⟨r, e2, -, hr, hq⟩ := spec_imp_exists (recover_spec (evaluate_computes hY (ones s.sharing.holders).length) s.sharing s.shared_ticket.deref shares true
      (by omega) t2 (by rw [deref_val]; omega))
    refine spec_imp_exists ?_
    simp only [Presignature.tickets, e1, e2, bind_tc_ok]
    cases r with
    | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch, err]
    | Ok v =>
      have := (hr v rfl).1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with a_spec as ⟨a, ha⟩
      subst ha
      step
      step with split_spec
      · simp [alloc.vec.Vec.with_capacity]
      exact fun _ _ => hq v rfl
  · obtain ⟨id, e2⟩ := hp ticket.a d.mu
    obtain ⟨c, e3, hc⟩ := spec_imp_exists (find_spec (D := fun _ c => c) h id)
    generalize Eval.ev _ _ = ch at hc
    refine spec_imp_exists ?_
    simp only [Presignature.combine, sign.Digests.challenge, mqom.presignature.Public.states, mqom.keys.PublicKey.set, e1, e2, e3,
      bind_tc_ok]
    obtain _ | ch := ch <;> obtain _ | c := c <;> try exact hc.elim
    · simp [core.result.Result.Insts.CoreOpsTry.branch, err]
    obtain ⟨L, hL, -⟩ := select_computes h hc
    obtain ⟨r, e4, -, hr, hq⟩ := spec_imp_exists (recover_spec hL s.sharing s.shared_table.deref shares false
      (by omega) t2 (by rw [deref_val]; omega))
    have : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Presignature.assemble,
      mqom.keys.PublicKey.set, e4]
    step as ⟨i1, g1, g2⟩
    step with table_rows_spec h as ⟨i2, g3⟩
    have : i1.val * i2.val ≤ 33 * 188 := Nat.mul_le_mul g2 (by omega)
    step as ⟨i3, g4⟩
    split
    · simp
    cases r with
    | Err x => simp [err]
    | Ok v =>
      obtain ⟨σ, e5⟩ := hp' ticket.a id c ch v.deref hc (by simpa using (hr v rfl).1)
      obtain ⟨z, e6, -⟩ := spec_imp_exists (verify_spec (D := fun _ c => c) h msg σ.deref)
      cases z <;> simp [e5, e6, coordinator.ensure_valid, ensure, err, hq v rfl]

end Refine.Mqom
