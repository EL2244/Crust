import FaestRefine.Proof.SignDefs
import FaestRefine.Proof.WiresSpec
import FaestRefine.Proof.Signature
import Faest.Proof.AESForm
import Faest.Proof.CSEnc
/-! owf.rs and keys.rs -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

/-- The bytes as elements of the field of AES. -/
def els (l : List U8) : List B8 := l.map fun x => ⟨x.bv⟩

theorem ofBytes_els (n : Nat) (l : List U8) : ofBytes n (els l) = ofBits n (bits l) := bv_ext fun i hi => by
  rw [getLsbD_ofBytes, getLsbD_ofBits, getD_bits]
  by_cases h : i / 8 < l.length <;> simp [els, h, hi, Byte.testBit]
  rfl

theorem Enc.els {n : Nat} {a : List U8} {x : BitVec n} (h : Enc a x) : els a = bytesOf x := by
  have l : n = 8 * (FaestRefine.els a).length := by simpa [FaestRefine.els] using (congrArg List.length h).symm
  rw [← bytesOf_ofBytes l, ofBytes_els, h, Faest.ofBits_toBits]

theorem ofBytes_addBytes {a b : List B8} (ha : a.length = 16) (hb : b.length = 16) :
    ofBytes 128 (addBytes a b) = ofBytes 128 a ^^^ ofBytes 128 b := bv_ext fun i hi => by
  have : i / 8 < 16 := by omega
  simp [getLsbD_ofBytes, addBytes, hi, ha, hb, this, -BitVec.getLsbD_eq_getElem]

theorem evaluate_spec (a b : Bytes 16#usize) (k x : BitVec 128) (ha : Enc a.val k) (hb : Enc b.val x) :
    owf.evaluate E.p a b ⦃ r => Enc r.val (E.C.owf x k) ⦄ := by
  have c (em) (k x : BitVec 128) : OWF.cipher ⟨128, em⟩ (bytesOf k) (bytesOf x) = bytesOf (Faest.aes 128 k x) := by
    cases em <;> simp [OWF.cipher, OWF.Nst, ofBytes_bytesOf]
  simp only [owf.evaluate, E.p_em, aes.encrypt_once, aes.Aes128.encrypt, gf128.Gf128.from_bytes, ha, hb, Faest.ofBits_toBits,
    bind_tc_ok, Env.C, OWF.eval, c]
  split
  · step*
    rw [Enc, r_post, ofBytes_addBytes (by simp) (by simp), ofBytes_bytesOf rfl, ofBytes_bytesOf rfl]
    simp [*, Array.make]
  · step*
    have : E.em = false := by simp_all
    simp [this, OWF.beta, OWF.nx, OWF.Nst, tab, OWF.block, c, ofBytes_bytesOf]
    simp [Enc, r_post, g1_post, Array.make]

/-- The round keys in the expanded key `kbar`, as the crate holds them. -/
def RoundKeys (r : Std.Array K 11#usize) (kbar : List B8) : Prop := r.val = tab 11 fun j => ⟨ofBytes 128 (roundKey 4 kbar j)⟩

theorem length_roundState {k inp : List B8} (hk : k.length = 176) (hi : inp.length = 16) {r : Nat} (hr : r < 11) :
    (roundState 4 k inp r).length = 16 := by
  cases r <;> simp [roundState, addBytes_length, mixColumns_length, roundKey_length (N := 4) (m := 11) hk hr, hi]

theorem trace_spec {r kbar} (hr : RoundKeys r kbar) (hx : kbar.length = 176) {inp : List B8} (hi : inp.length = 16)
    (v : alloc.vec.Vec U8) (hv : v.val.length ≤ 56) : owf.extend_witness_loop0 ⟨1#usize, 9#usize⟩ r v
      ⟨ofBytes 128 (roundState 4 kbar inp 0)⟩ ⦃ w => els w.val = els v.val ++
        (tab 4 fun j => subShift 4 (roundState 4 kbar inp (2 * j + 1))).flatten ⦄ := by
  refine index_loop _ (fun j (s : alloc.vec.Vec U8 × K) => 1 ≤ j ∧ s.1.val.length ≤ 56 + 16 * j ∧
    s.2 = ⟨ofBytes 128 (roundState 4 kbar inp (j - 1))⟩ ∧
    els s.1.val = els v.val ++ (tab ((j - 1) / 2) fun j => subShift 4 (roundState 4 kbar inp (2 * j + 1))).flatten)
    _ _ _ _ (by simp) (by simp [tab]; omega) ?_ ?_
  · rintro i it it' ⟨u, _⟩ hi' e ⟨h1, h2, rfl, h4⟩
    have hi' : i.val < 9 := hi'
    have hs := bytesOf_ofBytes (n := 128) (congrArg (8 * ·) (length_roundState hx hi (r := i.val - 1) (by omega))).symm
    simp only [owf.extend_witness_loop0.body, e, bind_tc_ok, aes.round, aes.last_round, hs, Std.lift]
    step as ⟨m, hm⟩
    refine spec_bind (Pₘ := fun w : alloc.vec.Vec U8 => w.val.length ≤ 56 + 16 * (i.val + 1) ∧ els w.val = els v.val ++
      (tab (i.val / 2) fun j => subShift 4 (roundState 4 kbar inp (2 * j + 1))).flatten) ?_ fun w hw => ?_
    · split
      · step; step as ⟨a, ha⟩
        refine spec_mono (Basic.extend_spec _ _ (by scalar_tac)) fun w hw => ⟨by simp [hw]; scalar_tac, ?_⟩
        obtain ⟨j, hj⟩ : ∃ j, i.val = 2 * j + 2 := ⟨i.val / 2 - 1, by scalar_tac⟩
        have := Enc.els ha
        simp only [hj, show (2 * j + 1) / 2 = j by omega, show (2 * j + 2) / 2 = j + 1 by omega,
          show 2 * j + 2 - 1 = 2 * j + 1 by omega] at h4 this ⊢
        rw [hw, els, List.map_append, ← els, ← els, h4, Array.val_to_slice, this]
        simp [*, tab, List.range_succ, bytesOf_ofBytes, subShift_length]
      · exact (spec_ok _).2 ⟨by scalar_tac, by rw [show i.val / 2 = (i.val - 1) / 2 by scalar_tac]; exact h4⟩
    step as ⟨g, hg⟩
    refine ⟨_, rfl, by omega, hw.1, ?_, hw.2⟩
    obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
    simp only [hg, show r.val = _ from hr, getElem_tab, hj, Nat.add_sub_cancel, roundState]
    rw [ofBytes_addBytes (mixColumns_length ..) (roundKey_length (N := 4) (m := 11) hx (by omega))]
  · rintro it it' ⟨u, _⟩ e ⟨-, -, -, h⟩
    simpa [owf.extend_witness_loop0.body, e] using h

theorem words_spec {r kbar} (hr : RoundKeys r kbar) (hx : kbar.length = 176) (v : alloc.vec.Vec U8) (hv : v.val.length = 16) :
    owf.extend_witness_loop1 ⟨1#usize, 11#usize⟩ r v ⦃ w =>
      els w.val = els v.val ++ (tab 10 fun j => word kbar (4 + 4 * j)).flatten ∧ w.val.length = 56 ⦄ := by
  refine index_loop _ (fun j (u : alloc.vec.Vec U8) => 1 ≤ j ∧ u.val.length = 12 + 4 * j ∧
    els u.val = els v.val ++ (tab (j - 1) fun j => word kbar (4 + 4 * j)).flatten) _ _ _ _ (by simp) (by simp [tab, hv]) ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2, h3⟩
    have hi : i.val < 11 := hi
    simp only [owf.extend_witness_loop1.body, e, bind_tc_ok]
    step as ⟨g, hg⟩; step as ⟨a, ha⟩; step as ⟨s, hs, ls⟩
    step with Basic.extend_spec as ⟨w, hw⟩
    obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
    refine ⟨_, rfl, by omega, by simp [hw]; scalar_tac, ?_⟩
    have := Enc.els ha
    simp only [hg, show r.val = _ from hr, getElem_tab] at this
    rw [bytesOf_ofBytes (n := 128) (congrArg (8 * ·) (roundKey_length (N := 4) (m := 11) hx hi)).symm] at this
    rw [hw, els, List.map_append, ← els, h3, hs, List.slice_zero_j, List.map_take, ← els, Array.val_to_slice, this, hj]
    simp [tab, List.range_succ, roundKey, word, List.take_take, show 4 * (4 + 4 * j) = 16 * (j + 1) by omega]
  · rintro it it' u e ⟨-, h, h'⟩
    simpa [owf.extend_witness_loop1.body, e] using ⟨h', h⟩

theorem take_expansion {key : List B8} (h : key.length = 16) : (keyExpansion 4 4 10 key).take 16 = key := by
  unfold keyExpansion
  refine List.foldlRecOn (motive := fun l => ∃ t, l = key ++ t) _ _ ⟨[], by simp⟩ (fun _ ⟨t, e⟩ _ _ => ⟨_, e ▸ List.append_assoc ..⟩)
    |>.elim fun t e => e ▸ List.take_left' h

theorem row_spec (v : alloc.vec.Vec U8) (h : 8 * v.val.length = E.ell) :
    (do
      let M ← BitMatrix.from_bytes 1#usize E.p.ell v.deref
      let (s, _) ← lift v.deref_mut
      let _ ← ct.wipe core.marker.CopyU8 core.default.DefaultU8 s
      ok M) ⦃ M => Rows M #v[ofBytes E.ell (els v.val)] ⦄ := by
  have := E.p_ell
  step with rows_spec (m := 1) (n := E.ell) (l := bits v.val) as ⟨M, hM⟩
  · simp [alloc.vec.Vec.deref, h]
  · simp [alloc.vec.Vec.deref, ← h]
  suffices Rows M #v[ofBytes E.ell (els v.val)] by simpa [Std.lift, ct.wipe, alloc.vec.Vec.deref_mut]
  refine hM.congr fun r hr _ _ => ?_
  obtain rfl : r = 0 := by omega
  simp [chunks, Vector.getD, ofBytes_els]

attribute [local irreducible] keyExpansion

theorem extend_eq (em : Bool) {x k : List B8} (h : k.length = 16) : OWF.extend ⟨128, em⟩ x k =
    if em then k ++ (tab 4 fun j => subShift 4 (roundState 4 (keyExpansion 4 4 10 x) k (2 * j + 1))).flatten
    else k ++ (tab 10 fun j => word (keyExpansion 4 4 10 k) (4 + 4 * j)).flatten ++
      (tab 4 fun j => subShift 4 (roundState 4 (keyExpansion 4 4 10 k) x (2 * j + 1))).flatten := by
  cases em
  · simp [OWF.extend, OWF.trace, OWF.expand, OWF.beta, OWF.nx, OWF.Nst, OWF.Nk, OWF.R, OWF.Ske, OWF.step, OWF.block,
      take_expansion h, show ∀ f : Nat → List B8, (tab 1 f).flatten = f 0 by simp [tab]]
  · rfl

theorem extend_witness_spec (a b : Bytes 16#usize) (k x : BitVec 128) (ha : Enc a.val k) (hb : Enc b.val x) :
    owf.extend_witness E.p a b ⦃ M => Rows M #v[E.C.ext x k] ⦄ := by
  have keys (key : K) : aes.Aes128.round_keys ⟨key⟩ ⦃ r => RoundKeys r (keyExpansion 4 4 10 (bytesOf key.val)) ⦄ :=
    (spec_ok _).2 (Array.from_val ..)
  have size (key : BitVec 128) := Wires.length_expansion _ (length_bytesOf key)
  have start {r kbar} (inp : BitVec 128) (hr : RoundKeys r kbar) (hx : kbar.length = 176) :
      (⟨inp⟩ : K) + r.val[0]! = ⟨ofBytes 128 (roundState 4 kbar (bytesOf inp) 0)⟩ := by
    rw [roundState, ofBytes_addBytes (by simp) (roundKey_length (N := 4) (m := 11) hx (by omega)), ofBytes_bytesOf rfl, hr,
      getElem!_pos _ _ (by simp [tab]), getElem_tab]
    rfl
  have len {u v : List U8} {t : List B8} (h : els u = els v ++ t) : u.length = v.length + t.length := by
    simpa [els] using congrArg List.length h
  show _ ⦃ M => Rows M #v[ofBytes E.ell (OWF.extend ⟨128, E.em⟩ (bytesOf x) (bytesOf k))] ⦄
  simp only [owf.extend_witness, owf.key_and_input, E.p_em, gf128.Gf128.from_bytes, ha, hb, Faest.ofBits_toBits,
    aes.Aes128.new, bind_tc_ok, extend_eq _ (length_bytesOf k)]
  rcases E.ell_cases with ⟨em, ell, -⟩ | ⟨em, ell, -⟩ <;> simp only [em, if_true, Bool.false_eq_true, if_false, bind_tc_ok]
  all_goals
    step with keys as ⟨r, hr⟩
    step as ⟨i⟩; step
    step with Basic.extend_spec as ⟨v, hv⟩
    · simp [*, alloc.vec.Vec.with_capacity]; scalar_tac
    have hv : v.val = a.val := by simpa [*, alloc.vec.Vec.with_capacity] using hv
  · step as ⟨g, hg⟩; step as ⟨s, hs⟩
    rw [hs, hg, ← getElem!_pos, start _ hr (size _)]
    step with trace_spec hr (size _) (length_bytesOf k) as ⟨w, hw⟩
    have := row_spec E w (by rw [len hw, hv, ell]; simp [tab, List.range_succ, subShift_length])
    rwa [hw, hv, ha.els] at this
  · step with words_spec hr (size _) as ⟨u, hu, lu⟩
    step as ⟨g, hg⟩; step as ⟨s, hs⟩
    rw [hs, hg, ← getElem!_pos, start _ hr (size _)]
    step with (show owf.extend_witness_loop2 _ r u _ ⦃ _ ⦄ from trace_spec hr (size _) (length_bytesOf x) u lu.le) as ⟨w, hw⟩
    have := row_spec E w (by rw [len hw, lu, ell]; simp [tab, List.range_succ, subShift_length])
    rwa [hw, hu, hv, ha.els] at this

theorem key_new_spec (s : params.Scheme) (hs : s.params = E.p) (a b : Bytes 16#usize) (k x : BitVec 128)
    (ha : Enc a.val k) (hb : Enc b.val x) : keys.SecretKey.new s a b ⦃ o => match o with
      | none => (k.getLsbD 0 && k.getLsbD 1) = true
      | some sk => (k.getLsbD 0 && k.getLsbD 1) = false ∧ sk.k = a ∧ sk.public.scheme = s ∧ KeyOf E sk.public ⟨x, E.C.owf x k⟩ ⦄ := by
  simp only [keys.SecretKey.new, guard.guarded, keys.SecretKey.new_inner, hs,
    keys.SecretKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleOptionSecretKey.call_once]
  step as ⟨u, hu⟩; step as ⟨m, hm⟩
  have low : (k.getLsbD 0 && k.getLsbD 1) = decide (m = 3#u8) := by
    have e (i) (hi : i < 8) : k.getLsbD i = u.bv.getLsbD i := by
      rw [← toBits_getD, ← ha, getD_bits]
      simp [hu, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Byte.testBit]
      rfl
    have (y : BitVec 8) : (y.getLsbD 0 && y.getLsbD 1) = decide (y &&& 3#8 = 3#8) := by revert y; decide +kernel
    rw [e 0 (by decide), e 1 (by decide), this, decide_eq_decide, UScalar.eq_equiv_bv_eq]
    simp [*]
  split
  · simp_all
  · rw [hs]
    step with evaluate_spec E (ha := ha) (hb := hb) as ⟨y, hy⟩
    exact ⟨by simp_all, hs, hb, hy⟩

end FaestRefine
