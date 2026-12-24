import FaestRefine.Proof.SignDefs
import FaestRefine.Proof.Signature
import FaestRefine.Proof.Verify
/-! signature.rs: the encoding; scheme.rs: the coins and the release -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
attribute [local step] Basic.new_spec Basic.absorb_spec variant_eq_spec

theorem unmask_twice (v mu a) : unmask E v mu (unmask E v mu a) = a := by
  cases v
  · rfl
  · exact Vector.ext fun | 0, _ | 1, _ => by simp [unmask, addMu, GF.add_assoc, GF.add_self, GF.add_zero]
                         | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- Appending, on bits. -/
theorem append_spec (v : alloc.vec.Vec U8) (s : Slice U8) {x y : Bits} (hv : bits v.val = x) (hs : bits s.val = y)
    (h : x.length + y.length < 2 ^ 32) : v.extend_from_slice core.clone.CloneU8 s ⦃ r => bits r.val = x ++ y ⦄ := by
  subst hv hs
  exact spec_mono (Basic.extend_spec v s (by simp at h; scalar_tac)) fun r hr => by rw [hr, bits_append]

theorem signature_to_bytes_spec {k : keys.PublicKey} {pk : PK E.P} (h : KeyOf E k pk) (m : Bytes 32#usize) (mu : E.C.Mu)
    (hm : Enc m.val mu) {s : signature.Signature} {σ : Signature E.P} (hs : SignatureOf E s k.scheme.variant mu σ)
    (hg : E.C.grindOk σ.ch3 = true) (ho : E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true) :
    s.to_bytes k m ⦃ r => bits r.val = σ.toBits ⦄ := by
  have := E.sizes
  have := E.open_le
  have e3 := E.p_open
  have b1 : (E.tau - 1) * E.ell ≤ 17 * 960 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : E.tau * E.P.ncom ≤ 17 * 384 := Nat.mul_le_mul (by omega) (by omega)
  have le : (E.C.revealed (σ.ch3.setWidth _)).length ≤ E.Topen := by simpa using hs.opening.enough
  have ln : s.opening.nodes.val.length = (E.C.revealed (σ.ch3.setWidth _)).length := by
    simpa [Nat.min_eq_left le] using congrArg List.length hs.opening.nodes
  simp only [signature.Signature.to_bytes, h.params, Std.lift, bind_tc_ok]
  step with toggle_mask_spec E (ha := hs.a) (hm := hm) as ⟨a, ha⟩
  rw [unmask_twice] at ha
  step as ⟨n, hn⟩; step as ⟨z, hz, _⟩; step as ⟨l, hl⟩; step as ⟨u, back, _, lu, hback⟩
  step as ⟨e, he⟩
  · simp [Lift.deref_val]; omega
  have le' := congrArg List.length he
  rw [length_bits, bitsK_length, Lift.deref_val] at le'
  step as ⟨w, hw⟩
  · simp [Lift.deref_val]; scalar_tac
  have padded : bits (back w).deref.val = bitsL σ.nodes.toList := by
    have zero : ∀ x ∈ σ.nodes.toList.drop (E.C.revealed (σ.ch3.setWidth _)).length, x = 0 := by
      simp only [openingOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ho; exact ho.2
    have e1 : bits e.val = bitsL (σ.nodes.toList.take (E.C.revealed (σ.ch3.setWidth _)).length) := by
      rw [he, Lift.deref_val, ← hs.opening.nodes, bitsK, bitsL, List.flatMap_map]
    rw [← List.take_append_drop (E.C.revealed (σ.ch3.setWidth _)).length σ.nodes.toList, bitsL, List.flatMap_append,
      ← bitsL, ← bitsL, ← e1, Lift.deref_val, hback, hz, hw, Lift.deref_val]
    have : (List.replicate n.val 0#u8).setSlice! 0 e.val = e.val ++ .replicate (n.val - e.val.length) 0#u8 := by
      simp [List.setSlice!, show e.val.length ≤ n.val by omega]
    have zeros {x : Bits} (h : ∀ b ∈ x, b = false) : x = .replicate x.length false := List.eq_replicate_iff.2 ⟨rfl, h⟩
    rw [this, bits_append, zeros ((bitsL_zero _).2 zero), zeros (x := bits (.replicate _ _)) (by simp [bits, toBits])]
    simp only [length_bits, List.length_replicate, bitsL_length, List.length_drop, Vector.length_toList]
    congr 2
    show _ = (E.Topen - (E.C.revealed (BitVec.setWidth E.C.P.nD σ.ch3)).length) * 128
    omega
  have top : σ.ch3 = (σ.ch3.setWidth E.P.nD).setWidth 128 := eq_setWidth_of_grindOk E.ok hg
  have add (v : alloc.vec.Vec U8) (t : Slice U8) {x y z : Bits} (hv : bits v.val = x) (ht : bits t.val = y)
      (hz : σ.toBits = x ++ y ++ z) := append_spec v t hv ht (by
    have := congrArg List.length hz
    rw [Signature.toBits_length] at this
    simp only [List.length_append] at this
    omega)
  step with signature_bytes_spec as ⟨n⟩
  step with matrix_to_bytes_spec hs.c (by dsimp only; omega) (by dsimp only; omega) as ⟨v, hv⟩
  step with add (.with_capacity U8 n) v.deref (x := []) (by simp [alloc.vec.Vec.with_capacity]) (Lift.deref_val v ▸ hv)
    (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step with matrix_to_bytes_spec hs.c_mult (by simp) (by simp) as ⟨v, hv⟩
  step with add r v.deref hr (Lift.deref_val v ▸ hv) (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step as ⟨v, hv⟩
  rw [Array.val_to_slice, hs.u_tilde] at hv
  step with add r v.deref hr (Lift.deref_val v ▸ hv) (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step with matrix_to_bytes_spec hs.d (by dsimp only; omega) (by dsimp only; omega) as ⟨v, hv⟩
  replace hv : bits v.val = toBits σ.d := by simpa [bitsL] using hv
  step with add r v.deref hr (Lift.deref_val v ▸ hv) (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step as ⟨v, hv⟩
  rw [Array.val_to_slice, ha] at hv
  step with add r v.deref hr (Lift.deref_val v ▸ hv) (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step with add r _ hr (Lift.deref_val _ ▸ hs.opening.coms) (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step with add r _ hr padded (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step with chall3_to_bytes_spec E hs.chall3 as ⟨c, hc⟩
  rw [← top] at hc
  step with add r c.to_slice hr (Array.val_to_slice c ▸ hc) (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  step with add r s.iv_pre.to_slice hr (Array.val_to_slice s.iv_pre ▸ hs.iv_pre) (by simp only [Signature.toBits, List.append_assoc]; rfl) as ⟨r, hr⟩
  exact spec_mono (add r _ (y := toBits σ.ctr) (z := []) hr (by rw [Array.val_to_slice, u32_to_le, hs.ctr]) (by simp [Signature.toBits])) fun r hr => by
    simpa [Signature.toBits] using hr

/-- The output of `H₃` leads to the coins `x`. -/
def RandomnessOf (ρ : scheme.Randomness) (m : Bytes 32#usize) (x : E.C.Key × BitVec 128) : Prop :=
  ρ.coins m ⦃ c => c.root.val = x.1 ∧ Enc c.iv_pre.val x.2 ⦄ ∧ ρ.iv_pre m ⦃ r => Enc r.val x.2 ⦄

theorem derive_spec {sk : keys.SecretKey} {pk : PK E.P} (h : KeyOf E sk.public pk) {k rho : E.C.Key} (hk : Enc sk.k.val k)
    (m : Bytes 32#usize) (mu : E.C.Mu) (hm : Enc m.val mu) (b : Bytes 16#usize) (hb : Enc b.val rho) :
    scheme.Randomness.derive sk m b ⦃ ρ => RandomnessOf E ρ m (coins E k mu rho sk.public.scheme.variant) ⦄ := by
  have cut {n} (a : Bytes 48#usize) (t : BitVec (8 * 48)) (ha : Enc a.val t) (i k : Nat) (h : i + k ≤ 48) (hn : n = 8 * k) :
      Enc ((a.val.drop i).take k) (t.extractLsb' (8 * i) n) := by
    subst hn
    rw [Enc, bits_take, bits_drop, ← Faest.ofBits_toBits t, extract_ofBits _ (by omega), ha, TfCore.toBits_ofBits (by simp; omega)]
  have root {v a} {t : BitVec (8 * 48)} (ha : Enc a.val t) {x} (hx : scheme.Randomness.iv_pre ⟨v, a⟩ m ⦃ r => Enc r.val x ⦄) :
      RandomnessOf E ⟨v, a⟩ m (t.extractLsb' 0 128, x) := by
    refine ⟨?_, hx⟩
    unfold scheme.Randomness.coins
    step as ⟨s, hs⟩; step as ⟨u, hu⟩; step as ⟨g, hg⟩; step with hx as ⟨r, hr⟩
    have := cut (n := 128) a t ha 0 16 (by omega) rfl
    refine ⟨?_, hr⟩
    rw [hg, hu, hs, Array.val_to_slice, show bits _ = _ from this, Faest.ofBits_toBits]
  simp only [scheme.Randomness.derive, keys.SecretKey.public_key, keys.SecretKey.secret, bind_tc_ok, Std.lift]
  cases hv : sk.public.scheme.variant
  · step; step as ⟨c, hc⟩
    rw [if_neg (by simp_all), bind_tc_ok]
    step*
    have ha := (a1_post .H3 (by simp [hash.RANDOMNESS, domain])).of_input (y := toBits k ++ toBits mu ++ toBits rho) (by simp [*])
    have cuts (i n) (h : i + n ≤ 256) : (xof .H3 (toBits k ++ toBits mu ++ toBits rho) (8 * 48)).extractLsb' i n =
        (xof .H3 (toBits k ++ toBits mu ++ toBits rho) (128 + 128)).extractLsb' i n := by
      rw [← setWidth_xof _ _ (show 128 + 128 ≤ 8 * 48 by omega)]
      exact bv_ext fun j hj => by simp [-BitVec.getLsbD_eq_getElem, hj, show i + j < 256 by omega]
    simp only [coins, ← cuts 0 128 (by omega), ← cuts 128 128 (by omega)]
    refine root ha ?_
    unfold scheme.Randomness.iv_pre
    step*
    rw [r_post, s_post, Array.val_to_slice]
    exact cut (n := 128) a1 _ ha 16 16 (by omega) rfl
  · have := id_spec E h hv
    step; step as ⟨c, hc⟩
    rw [if_pos (by simp_all)]
    simp only [bind_assoc]
    step as ⟨i, hi⟩; step as ⟨s, hs, hb⟩
    obtain ⟨s, back⟩ := s
    obtain rfl : back = id := hb
    simp only [bind_tc_ok, id] at hs ⊢
    step*
    have ha := (a1_post .H3 (by simp [hash.RANDOMNESS, domain])).of_input
      (y := toBits E.C.vid ++ (toBits k ++ toBits mu ++ toBits rho)) (by simp [*])
    refine root ha ?_
    unfold scheme.Randomness.iv_pre
    step*
    refine (a_post .H7 (by simp [hash.IV_PRE, domain])).of_input ?_
    have := cut (n := 2 * 128) a1 _ ha 16 32 (by omega) rfl
    rw [List.take_of_length_le (by simp)] at this
    simp [*]
    rfl

theorem release_spec {sk : keys.SecretKey} {pk : PK E.P} (h : KeyOf E sk.public pk) (m : Bytes 32#usize) (mu : E.C.Mu)
    (hm : Enc m.val mu) {ρ x} (hρ : RandomnessOf E ρ m x) (v : alloc.vec.Vec U8) {σ : Signature E.P} (hv : bits v.val = σ.toBits)
    (hg : E.C.grindOk σ.ch3 = true) (ho : E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true) (hi : σ.ivpre = x.2) :
    scheme.SecretKey.release sk v ρ m ⦃ o => o = some v ⦄ := by
  simp only [scheme.SecretKey.release, keys.SecretKey.public_key, core.hint.black_box, bind_tc_ok]
  step
  split
  · simp
  step with hρ.2 as ⟨e, he⟩
  step with parse_spec E h m mu hm as ⟨o, ho'⟩
  rw [Lift.deref_val, hv, Signature.parse_toBits] at ho'
  obtain _ | s := o
  · simp_all
  step with bytes_eq_spec as ⟨b, hb⟩
  rw [if_pos (by simp [hb, bits_injective (ho'.2.2.iv_pre.trans (hi ▸ he).symm)])]
  simp

end FaestRefine
