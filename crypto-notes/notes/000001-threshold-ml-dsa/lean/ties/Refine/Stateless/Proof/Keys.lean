import Refine.Stateless.Proof.KeysImport
/-! # The import gives the dealt keys, and key generation returns -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless _root_.Stateless
open _root_.Stateless.Sessions Stored
open Refine.Nunatak (IsKey vec_zeroize_spec array_zeroize_spec)

theorem four_each (l : List Fq) : (l.flatMap (le 4 ·.val)).length = 4 * l.length := by
  simp [List.length_flatMap, Nat.mul_comm]
theorem imports [nunatak_stateless.Ext] {O : Oracles} {T : Streams} (hO : Runs O) (hT : Draws T) : Imports T O := by
  intro sk seed x a s
  have hc := commit_len; have big := usize_big; have hp := pk_len
  have stop (h : ¬ (sk.val.length = 4032 ∧ (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used x.rho).isSome ∧
      size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ modq (low (image a.2 s)) = modq (Fips204.toVec x.t0) ∧
      Fips204.real.h (PK.of a (image a.2 s)).encode 64 = x.tr ∧ bytes seed.val ≠ List.replicate 32 0)) {P : Prop} : if sk.val.length = 4032 ∧
      (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used x.rho).isSome ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
      modq (low (image a.2 s)) = modq (Fips204.toVec x.t0) ∧ Fips204.real.h (PK.of a (image a.2 s)).encode 64 = x.tr ∧
      bytes seed.val ≠ List.replicate 32 0 then P
      else (core.result.Result.Err Abort.Key : core.result.Result (Std.Array (zeroize.Zeroizing (alloc.vec.Vec U8)) 4#usize) Abort) =
        .Err .Key := by
    rw [if_neg h]
  unfold keys.import
  step as ⟨n, en⟩
  have en' : n.val = 4032 := en.trans (by decide +kernel)
  refine spec_ite (fun c => (spec_ok _).2 (stop fun h => by have := h.1; scalar_tac)) fun c => ?_
  have ls : sk.val.length = 4032 := by scalar_tac
  refine spec_bind (Pₘ := fun r => r = seed.to_slice) (by simp [Std.lift]) ?_
  rintro _ rfl
  refine spec_bind (blank_spec seed) fun bl hbl => spec_ite (fun u => (spec_ok _).2 (stop fun h => h.2.2.2.2.2.2 (hbl.1 u))) fun u => ?_
  have fresh : bytes seed.val ≠ List.replicate 32 0 := fun c => u (hbl.2 c)
  step with Mldsa.sk_decode_spec .MlDsa65 sk (by rw [← en]; omega) as ⟨p, hp'⟩
  obtain ⟨e1, -, e3, r1, v1, r2, v2, r0, v0⟩ := hp'
  have e1 : bytes p.rho.val = x.rho := e1
  have e3 : bytes p.tr.val = x.tr := e3
  have f1 : Fips204.flat (Mldsa.vq p.s1.val 5) = modq s.1 := by
    rw [modq_centred]; exact (congrArg _ v1).trans (Fips204.flat_modq _)
  have f2 : Fips204.flat (Mldsa.vq p.s2.val 6) = modq s.2 := by
    rw [modq_centred]; exact (congrArg _ v2).trans (Fips204.flat_modq _)
  have f0 : Fips204.flat (Mldsa.vq p.t0.val 6) = modq (Fips204.toVec x.t0) := (congrArg _ v0).trans (Fips204.flat_modq _)
  step with whole_spec p (s := (modq s.1, modq s.2)) (by have := rows_of (n := 5) r1; rwa [f1] at this)
    (by have := rows_of (n := 6) r2; rwa [f2] at this) as ⟨w, hw⟩
  have hw' : IsPiece w.deref.val (modq s.1, modq s.2) := by rwa [deref_val]
  step with public_vector_spec p.rho w.deref hw' as ⟨t, ex, ht, hex⟩
  rw [e1] at ht hex
  have ht : Rows t.val (image a.2 s) := ht
  have ea : a = (fix 32 x.rho, a.2) := rfl
  have ea2 : a.2 = Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used x.rho) := rfl
  have sh := short_piece hw'
  rw [show centred (modq s.1) = s.1 by rw [modq_centred], show centred (modq s.2) = s.2 by rw [modq_centred]] at sh
  clear_value s a x
  step as ⟨z, ez⟩
  step as ⟨s2, b2, es2, eb2⟩
  step with deref_mut_spec z as ⟨s3, b3, es3, eb3⟩
  step with split_spec p.rho s2 s3 a.2 (t := image a.2 s) (by rwa [es2]) (by simp [es2])
    (by rw [es3, ez, List.length_replicate, hp]) as ⟨lo, pk, l8, lr, epk, dec⟩
  rw [e1, ← ea] at epk
  rw [e1, epk] at dec
  rw [← eb3, ← deref_val] at epk
  step
  step as ⟨s7, es7⟩
  step
  step with long_spec w.deref (fun i hi => piece_small hw' i ((isPiece_iff.1 hw').1 ▸ hi)) as ⟨i2, h2⟩
  have short := h2.trans sh
  have el : (b2 lo).val = lo.val := by rw [eb2, Std.Array.from_slice_val _ _ l8]
  obtain ⟨lr', lf⟩ := lr.red (by omega)
  step as ⟨s9, es9⟩
  step as ⟨s10, es10⟩
  have v9 : s9.val = lo.val := by rw [es9, Std.Array.val_to_slice, el]
  have v10 : s10.val = p.t0.val := by rw [es10, Std.Array.val_to_slice]
  step with differ_spec s9 s10 (by rwa [v9]) (by rwa [v10]) as ⟨i3, h3⟩
  have same0 : i3.val = 0 ↔ modq (low (image a.2 s)) = modq (Fips204.toVec x.t0) := by
    rw [h3, v9, v10, ← lf, ← f0]; exact ⟨congrArg _, Fips204.flat_ext⟩
  step as ⟨bad, eb⟩
  have eb' : bad.val = 0 ↔ (size s.1 ≤ 4 ∧ size s.2 ≤ 4) ∧ modq (low (image a.2 s)) = modq (Fips204.toVec x.t0) := by
    rw [eb, UScalar.val_or, Nat.or_eq_zero_iff, short, same0]
  refine spec_bind (array_zeroize_spec _ p.s1) fun _ _ => spec_bind (array_zeroize_spec _ p.s2) fun _ _ =>
    spec_bind (array_zeroize_spec _ p.key) fun _ _ => ?_
  obtain ⟨o, eo, some_iff, ho⟩ := spec_imp_exists (Mldsa.expands .MlDsa65 (b3 pk).deref).1
  have lpk : (b3 pk).deref.val.length = 1952 := by rw [← bytes_length, epk, PK.length_encode]
  rw [epk] at some_iff ho
  have ρ (p : Fips204.Params) (b : Bytes) : (Fips204.pkDecode p b).1 = Fips204.part b 0 32 := by rw [Fips204.pkDecode_form]
  rw [← ρ Fips204.ml65] at some_iff
  have opens : o.isSome ↔ (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used x.rho).isSome :=
    some_iff.trans ⟨fun h => by rw [← dec]; exact h.2, fun h => ⟨lpk.trans (by decide +kernel), by rw [← dec] at h; exact h⟩⟩
  simp only [eo, bind_tc_ok]
  step as ⟨i4, e4⟩
  refine spec_ite (fun u => spec_bind (vec_zeroize_spec _ w) fun _ _ => (spec_ok _).2 (stop fun h =>
    not_zero (e4 ▸ u) (eb'.2 ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩))) fun u => ?_
  obtain ⟨⟨sz1, sz2⟩, lowq⟩ := eb'.1 (zero_of (e4 ▸ u))
  refine spec_ite (fun u' => ?_) fun u' => spec_bind (vec_zeroize_spec _ w) fun _ _ => (spec_ok _).2 (stop fun h =>
    u' (hex.trans h.2.1))
  have expands := hex.symm.trans u'
  step as ⟨h64, eh⟩
  rw [epk] at eh
  rw [array_ne, bind_tc_ok]
  refine spec_ite (fun y => spec_bind (vec_zeroize_spec _ w) fun _ _ => (spec_ok _).2 (stop fun h => ?_)) fun y => ?_
  · exact absurd (bytes_inj.1 (eh.trans (h.2.2.2.2.2.1.trans e3.symm))) (by simpa [Std.Array.eq_iff] using y)
  have trs : Fips204.real.h (PK.of a (image a.2 s)).encode 64 = x.tr := by
    rw [← eh, ← e3, bytes_inj]; simpa [Std.Array.eq_iff] using y
  obtain ⟨pub, rfl⟩ := Option.isSome_iff_exists.1 (opens.2 expands)
  refine spec_ite (fun c => absurd c (by simp)) fun _ => ?_
  obtain ⟨set, isp⟩ := ho pub rfl
  have key : IsKey pub a (image a.2 s) := by
    refine ⟨set, isp, ?_⟩
    obtain ⟨-, ⟨A, eA, m⟩, -⟩ := isp
    revert A; rw [set]; intro A eA m
    exact ⟨A, m, by rw [ea2, ← dec]; exact congrArg _ (Mldsa.expandA_total eA)⟩
  step as ⟨z0, ez0⟩
  step with centred_low (b2 lo) z0 (by rw [ez0, List.length_replicate, hc]) (t := image a.2 s)
    (by rwa [el]) as ⟨t0, ht0⟩
  step with draw_spec hT seed p.tr w.deref hw' as ⟨d, hd⟩
  rw [e3] at hd
  refine spec_bind (vec_zeroize_spec _ w) fun _ _ => ?_
  step with code_fixed_spec (.new U8) (b3 pk).deref (by rw [lpk]; simp; omega) as ⟨in0, g0⟩
  step as ⟨s15, es15⟩
  step with t_bytes_spec s15 (x := image a.2 s) (by rw [es15, Std.Array.val_to_slice]; exact ht) (by simp [es15]) as ⟨tb, etb⟩
  have ltb : tb.val.length = 6144 := by
    rw [← bytes_length, etb, four_each, List.length_ofFn]
  have li0 : in0.val.length = 1952 := by rw [← bytes_length, g0, List.length_append, bytes_length, bytes_length, lpk]; rfl
  step with code_fixed_spec in0 tb.deref (by rw [deref_val]; omega) as ⟨in1, g1⟩
  have li1 : in1.val.length = 8096 := by
    rw [← bytes_length, g1, List.length_append, bytes_length, bytes_length, deref_val, li0, ltb]
  step with digest_spec hT d hd (fun _ => by simp [Mldsa.read]) as ⟨dd, edd⟩
  step as ⟨s17, es17⟩
  step with code_fixed_spec in1 s17 (by rw [es17]; simp; omega) as ⟨in2, g2⟩
  have li2 : in2.val.length = 8160 := by rw [← bytes_length, g2, List.length_append, bytes_length, bytes_length, li1, es17]; simp
  step as ⟨s18, es18⟩
  step with hT.view s18 in2.deref (by simp [Brief, es18]) (by simp only [Brief, deref_val]; omega) as ⟨kd, ekd⟩
  rw [deref_val, g2, g1, g0, epk, deref_val, etb, es17, Std.Array.val_to_slice, edd,
    show bytes s18.val = ascii "key-digest" by rw [es18]; rfl, show bytes (alloc.vec.Vec.new U8).val = [] from rfl] at ekd
  obtain ⟨v, ev, -⟩ := spec_imp_exists hT.others.2.2
  have kd' : (dealt T O v.val a s (bytes seed.val) x.tr).Z.kd = bytes kd.val := by
    rw [ekd, List.nil_append]
    rfl
  refine spec_mono (deal_out_spec hO hT d kd (b3 pk).deref pub t0.deref (K := dealt T O v.val a s (bytes seed.val) x.tr) hd ev eo
    key epk (by rwa [deref_val]) ⟨rfl, rfl, kd', rfl, rfl, by rw [← kd']; rfl, rfl⟩) ?_
  rintro _ ⟨out, rfl, h⟩
  rw [if_pos ⟨ls, expands, sz1, sz2, lowq, trs, fresh⟩]
  exact ⟨out, v, rfl, ev, h⟩

/-- Keys come back from their encoding. -/
theorem encodes [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) : Encodes := by
  rintro k (⟨b, e⟩ | ⟨K, e, H, early, pk, x, seed, own, lack, all⟩)
  · obtain ⟨r, er, h⟩ := spec_imp_exists (decode_spec hT.others.1 hT.others.2.2 b)
    obtain rfl : r = .Ok k := by simpa [e] using er.symm
    obtain ⟨G, me, R, F, x, dg⟩ := h
    exact spec_mono (encode_decode hT.others.1 hT.others.2.2 k (dg _ R.fixed.2.2.2).1 (R.shaped me F x) (R.tidy me G F x))
      fun _ h => h.2.1 (R.zeroed F)
  have me := H.me.1
  obtain ⟨l0, t0⟩ := Nunatak.ints_iff.1 H.key.2
  have other {j : ℕ} (hj : j < 4) (ne : j ≠ k.me.val) := H.others ⟨j, hj⟩ fun c => ne (by rw [me, ← c])
  have S : Shaped k := ⟨me ▸ e.isLt, pk ▸ ⟨H.key.1.1, H.key.1.2.1⟩, ⟨l0, fun i hi => by
      rw [t0 ⟨i, hi⟩]; simp only [low_form, modpm]; split <;> omega⟩,
    fun j hj ne => let y := (other hj ne).2.2.1; ⟨(isPiece_iff.1 y).1, piece_small y⟩, fun j hj g hg => by
      by_cases c : j = e.val ∨ g = e.val ∨ g = j
      · exact .inl ((all j hj).1 g hg c)
      obtain ⟨n1, n2, n3⟩ : j ≠ e.val ∧ g ≠ e.val ∧ g ≠ j := by simpa only [not_or] using c
      have y := (other hj (me ▸ n1)).2.2.2 ⟨g, hg⟩ (fun c => n2 (congrArg Fin.val c)) fun c => n3 (congrArg Fin.val c)
      dsimp only at y
      split at y
      exacts [.inr ⟨y.1, tags_small y⟩, .inl y]⟩
  have C : Consistent k := fun i hi => by
    have := t1_bits (PK.of K.a K.t) ⟨i, hi⟩
    have b := ZMod.val_lt (K.t ⟨i, hi⟩)
    rw [pk, t0 ⟨i, hi⟩, show Nunatak.bitsAt 10 _ 32 i = _ from this]
    simp only [PK.of, high_form, low_form, modpm, Fin.val_ofNat, q] at b ⊢
    split <;> omega
  rw [← me] at seed own lack all
  exact spec_mono (encode_decode hT.others.1 hT.others.2.2 k early S ⟨(zero_iff _).1 seed, ⟨own, lack⟩, fun j hj => (all j hj).1,
    .inr fun j hj => (all j hj).2.2, x, C⟩) fun _ h => h.2.1 fun j hj => (zero_iff _).symm.trans (all j hj).2.1

/-- Key generation returns. -/
theorem generate_returns [nunatak_stateless.Ext] {O : Oracles} {T : Streams} (hO : Runs O) (hT : Draws T)
    (seed : Std.Array U8 32#usize) : keys.generate seed ⦃ _ => True ⦄ := by
  unfold keys.generate
  refine spec_bind (Pₘ := fun r => r = seed.to_slice) (by simp [Std.lift]) ?_
  rintro _ rfl
  refine spec_bind (blank_spec seed) fun _ _ => spec_ite (fun _ => (spec_ok _).2 trivial) fun _ => ?_
  step as ⟨pk, _⟩
  step as ⟨n, _⟩
  step as ⟨sk, _⟩
  step as ⟨p, ep⟩
  step as ⟨x, ex⟩
  step with hO.derive seed p x (by simp [Brief, ep]) (by simp [Brief, ex]) as ⟨stock⟩
  step with deref_mut_spec pk as ⟨s2, b2, _, _⟩
  step with deref_mut_spec sk as ⟨s3, b3, _, _⟩
  step as ⟨made, s4, s5, _⟩
  refine spec_bind (array_zeroize_spec _ stock) fun _ _ => spec_ite (fun _ => ?_) fun _ =>
    spec_bind (vec_zeroize_spec _ _) fun _ _ => (spec_ok _).2 trivial
  step as ⟨p', ep'⟩
  step as ⟨x', ex'⟩
  step with hO.derive seed p' x' (by simp [Brief, ep']) (by simp [Brief, ex']) as ⟨dealer⟩
  refine spec_bind (imports hO hT _ dealer) fun r _ => spec_bind (vec_zeroize_spec _ _) fun _ _ =>
    spec_bind (array_zeroize_spec _ dealer) fun _ _ => ?_
  cases r <;> exact (spec_ok _).2 trivial

end Refine.Stateless
