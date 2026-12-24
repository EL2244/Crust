import Refine.Seed.Statement.Lock
import Refine.Seed.Proof.Keys
import Refine.Seed.Proof.Conv
import Refine.Seed.Proof.Tree
import Refine.Seed.Proof.TableCode

/-! # The keys of keyed views, sealing and opening -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve_keys Refine.Seed Rust

namespace Locks

/-! ## Bytes, keys and digests -/

theorem nats_key (a : Std.Array U8 32#usize) : nats a.val = List.ofFn fun i => (key a i).val := by
  apply List.ext_getElem (by simp [nats])
  intro i h1 h2
  have hi : i < a.val.length := by simpa [nats] using h1
  simp only [nats, List.getElem_map, List.getElem_ofFn, key, getElem!_pos a.val i hi]
  rfl

theorem nats_dig (a : Std.Array U8 48#usize) : nats a.val = List.ofFn fun i => (dig a i).val := by
  apply List.ext_getElem (by simp [nats])
  intro i h1 h2
  have hi : i < a.val.length := by simpa [nats] using h1
  simp only [nats, List.getElem_map, List.getElem_ofFn, dig, getElem!_pos a.val i hi]
  rfl

theorem dig_inj {a b : Std.Array U8 48#usize} (h : dig a = dig b) : a = b := by
  refine Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun x y e => UScalar.eq_of_val_eq e) ?_)
  show nats a.val = nats b.val
  rw [nats_dig, nats_dig, h]

theorem clone16 (v : alloc.vec.Vec U16) : alloc.vec.CloneVec.clone core.clone.CloneU16 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU16.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem same_spec (a b : Slice U8) : varve.wire.same a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold varve.wire.same
  rw [slice_eq]
  simp

/-! ## Sealing and unsealing -/

theorem width_val : varve.setup.WIDTH.val = 21 := by simp [varve.setup.WIDTH]

theorem released_spec : Releases := by
  intro k value hk hv
  have hT := VarveKeys.tail_val
  have hW := width_val
  have hbig := usize_big
  unfold key.Key.released
  step*
  · simp only [Option.map_none, Option.mem_def, reduceCtorEq, false_implies, implies_true, true_and]
    rw [if_neg]; simp [Slice.len] at *; scalar_tac
  · have hlen : value.length = 226 := by simp [Slice.len] at *; scalar_tac
    rw [clone16]
    simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step*
    · show k.offset.length ≤ s1.length
      rw [s1_post1, hlen, hk, hW]
    · refine ⟨fun y hy => by cases hy; exact s2_post, ?_⟩
      rw [if_pos hlen, Option.map_some]
      show some (fvs s2.val) = _
      rw [s2_post1, s1_post, hW]
      rfl

theorem masked_spec [varve_keys.Ext] (L : Locks) (hL : LocksAre L) (shared : Std.Array U8 32#usize) (tag msg : Slice U8)
    (hm : 32 ≤ msg.length) :
    key.masked shared tag msg ⦃ r => key r = xorKey (L.mask (key shared) (nats tag.val)) (fun i => byte msg.val[i.val]!) ⦄ := by
  unfold key.masked key.masked_loop
  apply spec_bind (hL.2.1 shared tag)
  intro o ho
  refine spec_mono (fill_loop _ (fun j v => v = o.val[j]! ^^^ msg.val[j]!) 0#usize 32#usize o (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x h0 hi e hP hS
    unfold key.masked_loop.body
    simp only [e, bind_tc_ok]
    step*
    have hx := hS i.val (Or.inr le_rfl)
    have hxl : i.val < x.val.length := by simp; scalar_tac
    have hml : i.val < msg.val.length := by simp [Slice.length] at hm; scalar_tac
    rw [a_post]
    congr 3
    apply UScalar.eq_of_val_eq
    rw [i3_post, UScalar.val_xor, UScalar.val_xor, i2_post, i1_post, ← hx]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hxl, List.getElem?_eq_getElem hml]
  · intro it it' x e
    unfold key.masked_loop.body
    simp [e]
  · rintro r ⟨hr, -⟩
    rw [← ho]
    funext i
    apply Fin.ext
    simp only [key, xorKey]
    rw [hr i.val (by simp) (by simp)]
    simp [byte, UScalar.val_xor]

theorem wrap_spec [varve_keys.Ext] (L : Locks) (hL : LocksAre L) (k : key.Key) (l : Slice U8) (m : Std.Array U8 32#usize)
    (c : Slice U8) (κ : Std.Array U8 32#usize) (hl : l.length ≤ 2 ^ 20) (hc : c.length ≤ 2 ^ 20) :
    key.Key.wrap k l m c κ ⦃ out => nats out.val =
      let t := L.tag (keyRun k) k.view.val (key κ) (nats l.val) (nats c.val) (key m)
      sealedBytes (nats c.val) t (xorKey (L.mask (key κ) (List.ofFn fun i => (t i).val)) (key m)) ⦄ := by
  have hbig := usize_big
  unfold key.Key.wrap
  apply spec_bind (hL.1 k.run k.view κ l c m hl)
  intro tag htag
  step*
  apply spec_bind (masked_spec L hL κ s1 s2 (by rw [s2_post]; simp))
  intro a ha
  simp only [lift, bind_tc_ok]
  apply spec_mono (extend_spec out1 _ (by rw [out1_post, out_post, s_post]; simp [Slice.length] at hc ⊢; scalar_tac))
  intro r hr
  have ht : (fun i => byte m.val[i.val]!) = key m := rfl
  rw [hr, out1_post, out_post, s_post, nats_append, nats_append, to_slice_val, to_slice_val, nats_key tag, nats_key a,
    ha, htag, s1_post, to_slice_val, nats_key tag, htag, s2_post, to_slice_val, ht]
  rfl

theorem bitsOf_inj {a b : Key} (h : bitsOf a = bitsOf b) : a = b := by
  funext i
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · have := congrFun h ⟨8 * i.val + j, by omega⟩
    have e1 : (8 * i.val + j) / 8 = i.val := by omega
    have e2 : (8 * i.val + j) % 8 = j := by omega
    simp only [bitsOf, e1, e2] at this
    by_cases ha : (a i).val.testBit j <;> by_cases hb : (b i).val.testBit j <;> simp_all
  · have ha : (a i).val < 2 ^ j := lt_of_lt_of_le (a i).isLt (by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega))
    have hb : (b i).val < 2 ^ j := lt_of_lt_of_le (b i).isLt (by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb]

theorem bitsOf_xor (a b : Key) : bitsOf (xorKey a b) = bitsOf a + bitsOf b := by
  funext i
  simp only [bitsOf, xorKey, Pi.add_apply, Nat.testBit_xor]
  by_cases ha : (a ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8) <;>
    by_cases hb : (b ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8) <;> simp [ha, hb, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem eps_bits (k : Key) : Classical.epsilon (fun k' => bitsOf k' = bitsOf k) = k :=
  bitsOf_inj (Classical.epsilon_spec (p := fun k' => bitsOf k' = bitsOf k) ⟨k, rfl⟩)

theorem seal_msg (L : Locks) (k : key.Key) (l : Label) (m κ : Key) (c : Capsule) :
    let s := _root_.Seed.Timelock.sealMsg (tablesOf L (keyRun k) k.view.val) (bitsOf κ, c) l (bitsOf m)
    let t := L.tag (keyRun k) k.view.val κ (labelBytes l) (capsuleBytes c) m
    s = (c, bitsOf t, bitsOf (xorKey (L.mask κ (List.ofFn fun i => (t i).val)) m)) := by
  simp only [_root_.Seed.Timelock.sealMsg, tablesOf, eps_bits]
  rw [bitsOf_xor, add_comm]

theorem capsule_val : varve.wire.CAPSULE.val = 1568 := by simp [varve.wire.CAPSULE]
@[step] theorem sealed_spec : key.SEALED ⦃ r => r.val = 1632 ⦄ := by
  unfold key.SEALED; have := capsule_val; have := usize_big; step*
@[step] theorem vector_bytes_spec : key.VECTOR_BYTES ⦃ r => r.val = 1536 ⦄ := by
  unfold key.VECTOR_BYTES; have := capsule_val; have := usize_big; step*

theorem byte_inj {x y : U8} (h : byte x = byte y) : x = y := by
  apply UScalar.eq_of_val_eq; simpa [byte] using congrArg Fin.val h

theorem key_eq_iff (e : Std.Array U8 32#usize) (l : List U8) (hl : l.length = 32) :
    e.val = l ↔ key e = fun i => byte (l.getD i.val 0#u8) := by
  have he : e.val.length = 32 := by simp
  constructor
  · rintro h; funext i
    simp [key, h, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, show (default : U8) = 0#u8 from rfl]
  · intro h
    apply List.ext_getElem (by rw [he, hl])
    intro i h1 h2
    have := congrFun h ⟨i, by omega⟩
    simp only [key, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] at this
    exact byte_inj this

theorem nats_ofFn (l : List U8) (hl : l.length = 32) : nats l = List.ofFn fun i : Fin 32 => (byte (l.getD i.val 0#u8)).val := by
  apply List.ext_getElem (by simp [nats, hl])
  intro i h1 h2
  have hi : i < l.length := by simpa [nats] using h1
  rw [List.getElem_ofFn]
  simp only [nats, List.getElem_map, byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem cast64 (v : Usize) : (UScalar.cast UScalarTy.U64 v).val = v.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h1 : v.val ≤ Usize.max := by scalar_tac
  have h2 : Usize.max < 2 ^ 64 := by have := Usize.bounds_eq; scalar_tac
  simp [UScalarTy.numBits]; omega

theorem zderef (x : zeroize.Zeroizing (Std.Array U8 32#usize)) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x = ok x.val := by
  simp [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]

open Classical in
theorem serves_eq (k : key.Key) (st : varve.setup.Setup) (up : U64) :
    key.Key.serves k st up = ok (decide (¬ (k.sid ≠ st.sid ∨ k.view.val ≤ up.val))) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (same_spec (Array.to_slice k.sid) (Array.to_slice st.sid))
  have hb : b = true ↔ k.sid = st.sid := hb.trans ⟨fun e => Std.Array.ext _ _ (by simpa using e), fun e => by rw [e]⟩
  have c : UScalar.cast UScalarTy.U64 k.view > up ↔ ¬ k.view.val ≤ up.val := by
    show up.val < (UScalar.cast UScalarTy.U64 k.view).val ↔ _; rw [cast64]; omega
  simp only [key.Key.serves, lift, bind_tc_ok, e, c, ← hb]
  cases b <;> simp_all

theorem seal_spec [varve_keys.Ext] (L : Locks) (hL : LocksAre L) (k : key.Key) (st : varve.setup.Setup) (l : Slice U8)
    (m : Std.Array U8 32#usize) (up : U64) (coins : Std.Array U8 32#usize) (hl : l.length ≤ 2 ^ 20) :
    key.Key.seal k st l m up coins ⦃ r => r.map (fun y => nats y.val) =
      if k.sid ≠ st.sid ∨ k.view.val ≤ up.val then none else
        (L.encaps (nats k.ek.val) (key coins)).map fun x =>
          let t := L.tag (keyRun k) k.view.val x.2 (nats l.val) x.1 (key m)
          sealedBytes x.1 t (xorKey (L.mask x.2 (List.ofFn fun i => (t i).val)) (key m)) ⦄ := by
  unfold key.Key.seal
  rw [serves_eq, bind_tc_ok]
  by_cases hv : k.sid ≠ st.sid ∨ k.view.val ≤ up.val
  · rw [if_neg (fun a => absurd hv (of_decide_eq_true a)), if_pos hv, spec_ok]; rfl
  · rw [if_pos (decide_eq_true hv), if_neg hv]
    apply spec_bind (hL.2.2.2.2.2.2.1 k.ek.deref coins)
    intro o ho
    rw [deref_val] at ho
    rcases o with _ | ⟨cap, sh⟩
    · simp only [Option.map_none] at ho
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, ← ho]
    · simp only [Option.map_some] at ho
      have hcap : cap.val.length = 1568 := by
        have := hL.2.2.2.2.2.2.2.2.2 _ _ _ ho.symm
        simpa [nats] using this
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, zderef]
      apply spec_bind (wrap_spec L hL k l m cap.deref sh.val hl (by simp [Slice.length, hcap]))
      intro v hv'
      simp only [spec_ok, Option.map_some, ← ho, deref_val] at hv' ⊢
      rw [hv']

theorem sub_bits (a b : Key) : bitsOf a - bitsOf b = bitsOf (xorKey b a) := by
  funext i
  simp only [bitsOf, xorKey, Pi.sub_apply, Nat.testBit_xor]
  by_cases ha : (a ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8) <;>
    by_cases hb : (b ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8) <;> simp [ha, hb]

theorem bits_eq_iff (a b : Key) : bitsOf a = bitsOf b ↔ a = b := ⟨bitsOf_inj, fun h => h ▸ rfl⟩

theorem eps_self (k : Key) : Classical.epsilon (fun k' => k' = k) = k :=
  Classical.epsilon_spec (p := fun k' => k' = k) ⟨k, rfl⟩

theorem open_msg (L : Locks) (k : key.Key) (l : Label) (κ t y : Key) (c : Capsule) :
    _root_.Seed.Timelock.openMsg (tablesOf L (keyRun k) k.view.val) (bitsOf κ) l (c, bitsOf t, bitsOf y) =
      let m := xorKey (L.mask κ (List.ofFn fun i => (t i).val)) y
      if L.tag (keyRun k) k.view.val κ (labelBytes l) (capsuleBytes c) m = t then some (bitsOf m) else none := by
  simp only [_root_.Seed.Timelock.openMsg, tablesOf, sub_bits, bits_eq_iff, eps_self]

theorem unseal_spec [varve_keys.Ext] (L : Locks) (hL : LocksAre L) (o : key.Opened) (l : Slice U8) (b : Slice U8)
    (hl : l.length ≤ 2 ^ 20) : key.Opened.unseal o l b ⦃ r => r.map key =
      if b.length = 1632 then (L.decaps (nats o.dk.val) (nats (b.val.take 1568))).bind fun κ =>
        let t : Key := fun i => byte (b.val.getD (1568 + i.val) 0#u8)
        let m := xorKey (L.mask κ (List.ofFn fun i => (t i).val)) (fun i => byte (b.val.getD (1600 + i.val) 0#u8))
        if L.tag (keyRun o.key) o.key.view.val κ (nats l.val) (nats (b.val.take 1568)) m = t then some m else none
      else none ⦄ := by
  have hC := capsule_val
  have hbig := usize_big
  unfold key.Opened.unseal
  step*
  · rw [if_neg]; simp [Slice.len] at *; scalar_tac
  · have hb : b.length = 1632 := by simp [Slice.len] at *; scalar_tac
    have hbl : b.val.length = 1632 := hb
    rw [if_pos hb]
    have hcap : capsule.val = b.val.take 1568 := by rw [capsule_post, hC]; simp [List.slice]
    have htag : tag.val = (b.val.drop 1568).take 32 := by rw [tag_post, i2_post, hC]; simp [List.slice]
    have htl : tag.val.length = 32 := by rw [htag]; simp; omega
    apply spec_bind (hL.2.2.2.2.2.2.2.1 o.dk.deref capsule)
    intro o1 ho1
    rw [deref_val, hcap] at ho1
    rcases o1 with _ | val
    · simp only [Option.map_none] at ho1
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, ← ho1]
    · simp only [Option.map_some] at ho1
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      step*
      have hs1 : s1.val = b.val.drop 1600 := by rw [s1_post, i3_post, hC]
      apply spec_bind (masked_spec L hL a tag s1 (by rw [s1_post1, i3_post, hC, hb]))
      intro msg hmsg
      simp only [zderef, bind_tc_ok, lift]
      apply spec_bind (hL.1 o.key.run o.key.view val.val l capsule msg hl)
      intro ex hex
      apply spec_bind (same_spec _ tag)
      intro bb hbb
      have htk : (fun i : Fin 32 => byte (tag.val.getD i.val 0#u8)) = fun i => byte (b.val.getD (1568 + i.val) 0#u8) := by
        funext i; rw [htag]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop, i.isLt]
      have hsk : (fun i : Fin 32 => byte s1.val[i.val]!) = fun i => byte (b.val.getD (1600 + i.val) 0#u8) := by
        funext i; rw [hs1]; simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          show (default : U8) = 0#u8 from rfl]
      have hnt : nats tag.val = List.ofFn fun i : Fin 32 => (byte (b.val.getD (1568 + i.val) 0#u8)).val := by
        rw [nats_ofFn tag.val htl]; exact congrArg (fun f => List.ofFn fun i => (f i).val) htk
      rw [a_post, hnt, hsk] at hmsg
      rw [to_slice_val, key_eq_iff ex tag.val htl, htk, hex, hmsg, hcap] at hbb
      rw [← ho1, Option.bind_some]
      simp only [keyRun]
      by_cases hc : bb = true
      · have := hbb.1 hc
        rw [if_pos hc, spec_ok, Option.map_some, hmsg]
        exact (if_pos this).symm
      · have : ¬ _ := fun h => hc (hbb.2 h)
        rw [if_neg hc, spec_ok, Option.map_none]
        exact (if_neg this).symm

/-! ## The reader's test -/

/-- nttOne as a linear map. -/
def nttL : (Fin 256 → F) →ₗ[F] (Fin 256 → F) where
  toFun := nttOne
  map_add' f g := by funext m; simp [nttOne, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by funext m; simp [nttOne, mul_assoc, Finset.mul_sum]

def w16 (x : F) : U16 := ⟨BitVec.ofNat 16 x.val⟩
theorem w16_val (x : F) : (w16 x).val = x.val := by
  show (BitVec.ofNat 16 x.val).toNat = x.val
  rw [BitVec.toNat_ofNat]; have := ZMod.val_lt x; omega
theorem fv_w16 (x : F) : fv (w16 x) = x := by
  simp only [fv, w16_val, ZMod.natCast_val, ZMod.cast_id', id]

theorem nttOne_surj (g : Fin 256 → F) : ∃ f, nttOne f = g := by
  let l : List U16 := List.ofFn fun m : Fin 256 => w16 (g m)
  have hl : l.length = 256 := List.length_ofFn
  let v : Slice U16 := Slice.from l (by rw [hl]; have := usize_big; omega)
  have hv : v.val = l := Slice.from_val _ _
  have hred : Reduced v.val := by
    intro x hx
    rw [hv] at hx
    obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
    rw [w16_val]; exact ZMod.val_lt _
  have hlen : v.length % 256 = 0 := by show v.val.length % 256 = 0; rw [hv, hl]
  obtain ⟨r, -, -, -, hr⟩ := spec_imp_exists (inverse_ntt_spec v hlen hred)
  refine ⟨block (fvs r.val) 0, ?_⟩
  rw [hr 0 (by show 0 < v.val.length / 256; rw [hv, hl]; norm_num)]
  funext m
  simp only [block, Nat.mul_zero, Nat.zero_add, hv, l, fvs, List.map_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [fv_w16]

theorem nttOne_inj {f g : Fin 256 → F} (h : nttOne f = nttOne g) : f = g := by
  have hs : Function.Surjective nttL := fun g => nttOne_surj g
  have hi : Function.Injective nttL := (LinearMap.injective_iff_surjective).2 hs
  exact hi h

theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    ∃ x, m = ok x ∧ P x ∧ Q x := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists h1
  rw [e] at h2
  exact ⟨x, e, hx, by simpa using h2⟩

theorem vector_val : ring.VECTOR.val = 1024 := by simp [ring.VECTOR]

/-- A list of 1024 values meets p everywhere exactly when every block does. -/
theorem forall_blocks (l : List F) (hl : l.length = 1024) (p : F → Prop) :
    (∀ x ∈ l, p x) ↔ ∀ (i : Fin 4) (k : Fin 256), p (block l i k) := by
  constructor
  · intro h i k
    apply h
    simp only [block, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
    have := h ⟨c / 256, by omega⟩ ⟨c % 256, Nat.mod_lt _ (by norm_num)⟩
    simp only [block, List.getD_eq_getElem?_getD] at this
    rwa [show 256 * (c / 256) + c % 256 = c by omega, List.getElem?_eq_getElem hc, Option.getD_some] at this

theorem block_zipWith_sub (a b : List F) (ha : 1024 ≤ a.length) (hb : 1024 ≤ b.length) (i : Fin 4) :
    block (List.zipWith (· - ·) a b) i = block a i - block b i := by
  funext k
  simp only [block, Pi.sub_apply, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

theorem nats_fvs_val (l : List U16) (h : Reduced l) : l.map (·.val) = (fvs l).map ZMod.val := by
  simp only [fvs, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp, fv, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt (h x hx)).symm

theorem slice_of_nats {a b : Slice U8} (h : nats a.val = nats b.val) : a = b := by
  have : a.val = b.val := by
    apply List.ext_getElem (by simpa [nats] using congrArg List.length h)
    intro i h1 h2
    have := congrArg (·[i]?) h
    simp [nats, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    exact UScalar.eq_of_val_eq this
  exact Slice.ext a b this

theorem vec_deref_mk {α : Type} (s : Slice α) : alloc.vec.Vec.deref ({ slice := s } : alloc.vec.Vec α) = s :=
  Slice.ext _ _ (by rw [deref_val]; rfl)

theorem ofFn_blocks (l : List F) (hl : l.length = 1024) :
    l = List.ofFn fun c : Fin 1024 => block l (c.val / 256) ⟨c.val % 256, Nat.mod_lt _ (by norm_num)⟩ := by
  apply List.ext_getElem (by rw [List.length_ofFn, hl])
  intro c h1 h2
  rw [List.getElem_ofFn]
  simp only [block, List.getD_eq_getElem?_getD]
  rw [show 256 * (c / 256) + c % 256 = c by omega, List.getElem?_eq_getElem h1, Option.getD_some]

theorem block_ofFn (f : Fin 1024 → F) (j : Fin 4) :
    block (List.ofFn f) j = fun k => f ⟨256 * j.val + k.val, by omega⟩ := by
  funext k
  simp only [block, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn, Option.getD_some]

theorem map_fv_bind (l : List U16) : l.map fv = List.flatMap (fun a : ℕ => [(a : F)]) (l.map fun x => x.val) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl

theorem key_clone (k : key.Key) : key.Key.Insts.CoreCloneClone.clone k = ok k := by
  unfold key.Key.Insts.CoreCloneClone.clone
  simp [lift, array_clone, vec_clone, clone16, core.clone.impls.CloneUsize.clone]

theorem key_open_spec [varve_keys.Ext] (L : Locks) (hL : LocksAre L) (k : key.Key) (cand : Slice U16)
    (t : _root_.Seed.Keys.Vec) (A : _root_.Seed.Keys.Mat) (rho : Slice U8)
    (hek : k.ek.length = 1568) (hrho : nats rho.val = nats (k.ek.val.drop 1536))
    (ht : ∀ v, unpack12 (nats (k.ek.val.take 1536)) 1024 = some v → ∀ i : Fin 4,
      block (v.map fun x => (x : F)) i = nttOne (t i))
    (hA : ∀ i j : Usize, i.val < 4 → j.val < 4 → hash.matrix_entry rho i j ⦃ e =>
      e.length = 256 ∧ Reduced e.val ∧ ∀ i' j' : Fin 4, i'.val = i.val → j'.val = j.val →
        block (fvs e.val) 0 = nttOne (A i' j') ⦄) :
    key.Key.open k cand ⦃ r => (r.isSome ↔
      cand.length = 205 ∧ (∀ g < 204, cand.val[g]!.val < 3125) ∧ cand.val[204]!.val < 625 ∧
      (unpack12 (nats (k.ek.val.take 1536)) 1024).isSome ∧
      _root_.Seed.Keys.InRange 2 (t - _root_.Seed.Keys.app A (_root_.Seed.Keys.unpack fun g => fv cand.val[g.val]!))) ∧
      ∀ o ∈ r, o.key = k ∧ nats o.dk.val =
        pack12 (List.ofFn fun c : Fin 1024 => (nttOne ((_root_.Seed.Keys.unpack fun g => fv cand.val[g.val]!)
          ⟨c.val / 256, by omega⟩) ⟨c.val % 256, Nat.mod_lt _ (by norm_num)⟩).val) ++ nats k.ek.val ++
        List.ofFn (fun i => (L.keyHash (nats k.ek.val) i).val) ++
        List.ofFn (fun i => (L.reject (keyRun k) k.view.val (pack12 (nats cand.val)) i).val) ⦄ := by
  have hbig := usize_big
  have hV := vector_val
  unfold key.Key.open
  apply spec_bind (VarveKeys.unpack5_spec cand)
  rintro o ⟨hor, ho⟩
  by_cases hcan : cand.length = 205 ∧ (∀ g < 204, cand.val[g]!.val < 3125) ∧ cand.val[204]!.val < 625
  swap
  · rw [if_neg hcan] at ho
    rcases o with _ | sv
    swap
    · cases ho
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    rw [spec_ok]
    refine ⟨⟨(fun h => by cases h), (fun h => absurd ⟨h.1, h.2.1, h.2.2.1⟩ hcan)⟩, (fun o ho => by cases ho)⟩
  rw [if_pos hcan] at ho
  rcases o with _ | sv
  · cases ho
  replace ho : fvs sv.val = _ := Option.some.inj ho
  have hsr : Reduced sv.val := hor sv rfl
  have hsl : sv.val.length = 1024 := by
    have := congrArg List.length ho
    rwa [fvs, List.length_map, List.length_ofFn] at this
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  have hsvlen : sv.slice.length % 256 = 0 := by show sv.val.length % 256 = 0; rw [hsl]
  apply spec_bind (ntt_spec sv.slice hsvlen)
  rintro s1 ⟨hs1l, hs1r, hs1b⟩
  apply spec_bind vector_bytes_spec
  intro i hi'
  step
  apply spec_bind (unpack_spec s2 ring.VECTOR (by rw [hV]; simp [packedLen]; scalar_tac))
  intro o1 ho1
  have hs2 : s2.val = k.ek.val.take 1536 := by rw [s2_post, hi']; simp [List.slice]
  rw [hs2, hV] at ho1
  rcases o1 with _ | that
  · simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    rw [spec_ok]
    have hn : unpack12 (nats (k.ek.val.take 1536)) 1024 = none := ho1.symm
    refine ⟨⟨(fun h => by cases h), (fun h => by rw [hn] at h; cases h.2.2.2.1)⟩, (fun o ho => by cases ho)⟩
  replace ho1 : unpack12 (nats (k.ek.val.take 1536)) 1024 = some (nats that.val) := ho1.symm
  have hekb : ∀ x ∈ nats (k.ek.val.take 1536), x < 256 := by
    intro x hx; simp only [nats, List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact y.hBounds
  obtain ⟨-, hthl, hthr⟩ := unpack12_some hekb ho1
  have hthl' : that.val.length = 1024 := by simpa [nats] using hthl
  have hthR : Reduced that.val := fun x hx => hthr x.val (by simp only [nats]; exact List.mem_map_of_mem hx)
  have hT := ht _ ho1
  simp only [bind_tc_ok]
  apply spec_bind vector_bytes_spec
  intro i1 hi1
  step
  have hs4 : s4.val = k.ek.val.drop 1536 := by rw [s4_post, hi1]
  have hr4 : rho = s4 := slice_of_nats (by rw [hrho, hs4])
  subst hr4
  have hm : ∀ i j : Usize, i.val < 4 → j.val < 4 → hash.matrix_entry rho i j ⦃ e => e.length = 256 ∧ Reduced e.val ⦄ :=
    fun i j hi hj => spec_mono (hA i j hi hj) fun e he => ⟨he.1, he.2.1⟩
  have hs1len : 1024 ≤ s1.length := by rw [hs1l]; show 1024 ≤ sv.val.length; rw [hsl]
  simp only [vec_deref_mk]
  apply spec_bind (matrix_times_spec rho s1 hs1len hm)
  rintro v ⟨hvl, hvr, A', hA'e, hA'b⟩
  have hAA : ∀ i j : Fin 4, A' i j = nttOne (A i j) := by
    intro i j
    obtain ⟨e, -, h1, hel, -, h2⟩ := spec_both (hA'e i j (sz i) (sz j) (sz_val i) (sz_val j))
      (hA (sz i) (sz j) (by rw [sz_val]; exact i.isLt) (by rw [sz_val]; exact j.isLt))
    have h3 := h2 i j (sz_val i).symm (sz_val j).symm
    have hel' : e.val.length = 256 := hel
    funext m
    rw [← h1 m, ← h3]
    have hm : m.val < e.val.length := by rw [hel']; exact m.isLt
    simp only [block, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, fvs, List.getElem?_map,
      List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
    congr 1
    exact getElem!_pos e.val m.val hm
  have hvl' : v.val.length = 1024 := hvl
  apply spec_bind (sub_assign_spec that.slice v.deref (by show that.val.length ≤ (v.deref).val.length; rw [deref_val, hthl', hvl'])
    (by rw [deref_val]; exact hvr))
  rintro s7 ⟨hs7r, hs7⟩
  rw [deref_val] at hs7
  have hs7l : s7.val.length = 1024 := by
    have := congrArg List.length hs7
    simp only [fvs, List.length_map, List.length_zipWith] at this
    rw [this]; show min that.val.length v.val.length = 1024; rw [hthl', hvl']; rfl
  apply spec_bind (inverse_ntt_spec s7 (by show s7.val.length % 256 = 0; rw [hs7l]) hs7r)
  rintro s9 ⟨hs9l, hs9r, hs9b⟩
  have hs9l' : s9.val.length = 1024 := by rw [← hs7l]; exact hs9l
  set U := _root_.Seed.Keys.unpack fun g => fv cand.val[g.val]! with hU
  have hsvU : ∀ j : Fin 4, block (fvs sv.slice.val) j = U j := by
    intro j
    show block (fvs sv.val) j = U j
    rw [ho, block_ofFn]
    funext k
    have e1 : (256 * j.val + k.val) / 256 = j.val := by omega
    have e2 : (256 * j.val + k.val) % 256 = k.val := by omega
    simp only [e1, e2]
  have hs1j : ∀ j : Fin 4, block (fvs s1.val) j = nttOne (U j) := by
    intro j
    rw [hs1b j (by show j.val < sv.val.length / 256; rw [hsl]; omega), hsvU j]
  have hfv : fvs that.val = List.map (fun x => x) (do let a ← nats that.val; pure (a : F)) := by
    simp [fvs, nats]
    exact map_fv_bind _
  have E : ∀ i : Fin 4, block (fvs s9.val) i = (t - _root_.Seed.Keys.app A U) i := by
    intro i
    apply nttOne_inj
    rw [hs9b i (by show i.val < s7.val.length / 256; rw [hs7l]; omega), hs7]
    change block (List.zipWith (fun x1 x2 => x1 - x2) (fvs that.val) (fvs v.val)) i = _
    rw [block_zipWith_sub _ _ (by simp [fvs, hthl']) (by simp [fvs, hvl']), hA'b i, hfv, hT i]
    simp only [hAA, hs1j]
    rw [convolution A U i]
    exact (nttL.map_sub (t i) (_root_.Seed.Keys.app A U i)).symm
  apply spec_bind (VarveKeys.short_spec s9)
  intro b hb
  have hshort : b = true ↔ _root_.Seed.Keys.InRange 2 (t - _root_.Seed.Keys.app A U) := by
    rw [hb]
    have hf : (fvs s9.val).length = 1024 := by simp [fvs, hs9l']
    constructor
    · intro h i k
      have := (forall_blocks (fvs s9.val) hf (fun x => (x + 2).val ≤ 4)).1
        (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h y hy) i k
      rw [E i] at this
      simpa using this
    · intro h x hx
      have := (forall_blocks (fvs s9.val) hf (fun x => (x + 2).val ≤ 4)).2 (fun i k => by
        rw [E i]; simpa using h i k) (fv x) (List.mem_map_of_mem hx)
      exact this
  have hs1R : Reduced s1.val := hs1r hsr
  have hs1l' : s1.val.length = 1024 := by show s1.length = 1024; rw [hs1l]; exact hsl
  have hekl : k.ek.val.length = 1568 := hek
  have hcand : ∀ x ∈ cand.val, x.val < 4096 := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
    have hcl : cand.val.length = 205 := hcan.1
    by_cases h204 : g < 204
    · have := hcan.2.1 g h204
      rw [getElem!_pos cand.val g hg] at this; omega
    · have : g = 204 := by omega
      subst this
      have := hcan.2.2
      rw [getElem!_pos cand.val 204 hg] at this; omega
  have hnats1 : nats s1.val = List.ofFn fun c : Fin 1024 =>
      (nttOne (U ⟨c.val / 256, by omega⟩) ⟨c.val % 256, Nat.mod_lt _ (by norm_num)⟩).val := by
    have h1 : nats s1.val = (fvs s1.val).map ZMod.val := nats_fvs_val _ hs1R
    have h2 := ofFn_blocks (fvs s1.val) (by simp [fvs, hs1l'])
    rw [h1, h2, List.map_ofFn]
    apply congrArg List.ofFn
    funext c
    simp only [Function.comp]
    have := hs1j ⟨c.val / 256, by omega⟩
    simp only at this
    rw [this]
  by_cases hbt : b = true
  · rw [if_pos hbt]
    apply spec_bind (packed_spec s1 (fun x hx => lt_trans (hs1R x hx) (by norm_num))
      (by show packedLen s1.val.length ≤ _; rw [hs1l']; simp [packedLen]; scalar_tac))
    intro dk hdk
    have hdkl : dk.val.length = 1536 := by
      have := congrArg List.length hdk; simpa [nats, pack12_length, hs1l', packedLen] using this
    apply spec_bind (extend_spec dk k.ek.deref (by rw [deref_val, hdkl, hekl]; scalar_tac))
    intro dk1 hdk1
    apply spec_bind (hL.2.2.2.1 k.ek.deref)
    intro a ha
    apply spec_bind (extend_spec dk1 a.to_slice (by rw [hdk1, deref_val, to_slice_val]; simp [hdkl, hekl]; scalar_tac))
    intro dk2 hdk2
    apply spec_bind (packed_spec cand hcand (by rw [hcan.1]; simp [packedLen]; scalar_tac))
    intro v1 hv1
    apply spec_bind (hL.2.2.1 k.run k.view v1.deref)
    intro a1 ha1
    apply spec_bind (extend_spec dk2 a1.to_slice (by rw [hdk2, hdk1, deref_val, to_slice_val]; simp [hdkl, hekl]; scalar_tac))
    intro dk3 hdk3
    rw [key_clone, bind_tc_ok, spec_ok]
    refine ⟨⟨fun _ => ⟨hcan.1, hcan.2.1, hcan.2.2, by rw [ho1]; rfl, hshort.1 hbt⟩, fun _ => rfl⟩, ?_⟩
    rintro o ho'
    cases ho'
    refine ⟨rfl, ?_⟩
    show nats dk3.val = _
    rw [hdk3, hdk2, hdk1, nats_append, nats_append, nats_append, hdk, deref_val, to_slice_val, to_slice_val,
      nats_key a, nats_key a1, ha, ha1, deref_val, deref_val, hv1, hnats1]
    rfl
  · rw [if_neg hbt, spec_ok]
    exact ⟨⟨(fun h => by cases h), (fun h => absurd (hshort.2 h.2.2.2.2) hbt)⟩, (fun o ho => by cases ho)⟩

/-! ## Leaves, the root and paths -/

theorem leaf_spec (k : Option key.Key) : (∀ x ∈ k, x.ek.length = 1568 ∧ x.offset.length = 205 ∧ ∀ y ∈ x.offset.val, y.val < 4096) →
    key.leaf k ⦃ b => nats b.val = match k with
      | none => []
      | some x => nats x.ek.val ++ pack12 (nats x.offset.val) ⦄ := by
  intro hk
  have hbig := usize_big
  unfold key.leaf
  rcases k with _ | x
  · simp [nats]
  · obtain ⟨he, ho, hv⟩ := hk x rfl
    have hel : x.ek.val.length = 1568 := he
    have hol : x.offset.val.length = 205 := ho
    simp only
    apply spec_bind (extend_spec _ _ (by simp [hel]; scalar_tac))
    intro o1 h1
    apply spec_mono (pack_spec _ o1 (by simpa using hv) (by
      have : o1.length = 1568 := by show o1.val.length = _; rw [h1]; simp [hel]
      rw [this]; simp [Slice.length, hol, packedLen]; scalar_tac))
    intro r hr
    rw [hr, h1, deref_val]
    simp [nats]

theorem dig_getD (t : alloc.vec.Vec (Std.Array U8 48#usize)) (h : 1 < t.length) :
    (t.val.map dig).getD 1 0 = dig t.val[1] := by
  have : 1 < t.val.length := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this]

theorem keys_root_spec [varve_keys.Ext] (L : Locks) (hL : LocksAre L) (ks : key.Keys) (h : 2 ≤ ks.tree.length) :
    key.Keys.root ks ⦃ d => dig d = L.keysRoot (dig ks.sid) (dig ks.run) ((ks.tree.val.map dig).getD 1 0) ⦄ := by
  unfold key.Keys.root
  step*
  rw [dig_getD _ (by omega), ← a_post]
  exact hL.2.2.2.2.2.1 ks.sid ks.run a

theorem keys_path_spec (ks : key.Keys) (rank : Usize) (h : ks.tree.length % 2 = 0)
    (hk : ks.keys.length ≤ ks.tree.length / 2) :
    key.Keys.path ks rank ⦃ r => r.val.map dig = if rank.val < ks.keys.length then
      siblings (ks.tree.val.map dig) (ks.tree.length / 2 + rank.val) else [] ⦄ := by
  unfold key.Keys.path
  step*
  · rw [if_neg (by scalar_tac)]; simp
  · simpa using h
  · simp; scalar_tac
  · rw [if_pos (by scalar_tac)]; simpa using r_post

theorem keys_top_spec (ks : key.Keys) (h : 2 ≤ ks.tree.length) : key.Keys.top ks ⦃ d => dig d = (ks.tree.val.map dig).getD 1 0 ⦄ := by
  unfold key.Keys.top
  step as ⟨a, e⟩
  rw [dig_getD _ (by omega), e]

open Classical in
theorem unkeyed_spec [varve_keys.Ext] (L : Locks) (hL : LocksAre L) (st : varve.setup.Setup) (root run : Std.Array U8 48#usize)
    (leaf : Slice U8) (path : Slice (Std.Array U8 48#usize)) : key.unkeyed st root run leaf path ⦃ r => r.map (·.map keyView) =
      if leaf.val = [] ∧ ∃ top, path.val.map dig = [top] ∧ L.keysRoot (dig st.sid) (dig run) top = dig root then some none else none ⦄ := by
  unfold key.unkeyed
  rw [show core.slice.Slice.is_empty leaf = ok (decide (leaf.val = [])) by simp [core.slice.Slice.is_empty, Slice.length], bind_tc_ok]
  split
  swap
  · rw [if_neg fun h => ‹¬ _› (decide_eq_true h.1), spec_ok]; rfl
  have he : leaf.val = [] := of_decide_eq_true ‹_›
  dsimp only
  split
  swap
  · rw [if_neg fun ⟨_, _, h, _⟩ => by have := congrArg List.length h; simp at this; scalar_tac, spec_ok]; rfl
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (show path.val.length = 1 by scalar_tac)
  step as ⟨a, ea⟩
  obtain rfl : a = x := by simpa [hx] using ea
  refine spec_bind (hL.2.2.2.2.2.1 st.sid run a) fun a1 ha => ?_
  rw [array_eq, bind_tc_ok, hx]
  by_cases hr : a1 = root
  · rw [if_pos (decide_eq_true hr), if_pos ⟨he, _, rfl, by rw [← ha, hr]⟩, spec_ok]; rfl
  · rw [if_neg (by simpa using hr), if_neg, spec_ok]; · rfl
    rintro ⟨-, t, e, h⟩
    obtain rfl : dig a = t := by simpa using e
    exact hr (dig_inj (ha.trans h))

theorem from_path_spec [varve_keys.Ext] (L : Locks) (H : Digests) (hL : LocksAre L) (hH : DigestsAre H)
    (st : varve.setup.Setup) (root run : Std.Array U8 48#usize) (view : U64) (leaf : Slice U8)
    (path : Slice (Std.Array U8 48#usize)) (hst : SetupOk st) :
    key.from_path st root run view leaf path ⦃ r => r.map (·.map keyView) =
      keyOf L H st (dig root) (dig run) view.val leaf.val (path.val.map dig) ⦄ := by
  have hbig := usize_big
  have hC := capsule_val
  have hT := VarveKeys.tail_val
  have hP : PlanOk st.plan := hst.2.2.2.2
  unfold key.from_path keyOf
  simp only [lift, bind_tc_ok]
  by_cases hv : view.val ≤ st.plan.views.val
  swap
  · have : view > UScalar.cast UScalarTy.U64 st.plan.views := by
      show (UScalar.cast UScalarTy.U64 st.plan.views).val < view.val; rw [cast64]; omega
    rw [if_pos this, if_neg hv]; exact unkeyed_spec L hL st root run leaf path
  have hnv : ¬ view > UScalar.cast UScalarTy.U64 st.plan.views := by
    show ¬ (UScalar.cast UScalarTy.U64 st.plan.views).val < view.val; rw [cast64]; omega
  rw [if_neg hnv, if_pos hv]
  have hv1 : (UScalar.cast UScalarTy.Usize view).val = view.val := by
    have h2 := hP.2.1
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      have := Usize.bounds_eq; simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at *; scalar_tac
    omega
  apply spec_bind (Trees.rank_spec st.plan _ hP)
  intro o ho
  rw [hv1] at ho
  rcases o with _ | rank
  · rw [← ho]; exact unkeyed_spec L hL st root run leaf path
  rw [← ho]
  simp only [Option.map_some]
  have hrank : rank.val < st.plan.count.val := by
    have h := ho.symm
    simp only [Option.map_some, rankOf] at h
    split_ifs at h with c
    rw [← Option.some.inj h]; exact c.1
  have hcnt := hP.2.2.2.1
  apply spec_bind (hL.2.2.2.2.1 run _ leaf)
  intro a ha
  rw [hv1] at ha
  apply spec_bind (Trees.climb_spec hH st.plan.count rank a path (by omega) (by omega))
  intro o1 ho1
  rw [ha] at ho1
  rw [← ho1]
  rcases o1 with _ | top
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, Option.map_some, Option.bind_some]
  apply spec_bind (hL.2.2.2.2.2.1 st.sid run top)
  intro a1 ha1
  rw [array_ne, bind_tc_ok, ← ha1]
  by_cases hr : a1 = root
  swap
  · rw [if_pos (by simpa using hr), if_neg (fun h => hr (dig_inj h)), spec_ok]; rfl
  rw [if_neg (by simpa using hr), if_pos (congrArg dig hr)]
  have hemp : core.slice.Slice.is_empty leaf = ok (decide (leaf.val = [])) := by
    simp [core.slice.Slice.is_empty, Slice.length]
  rw [hemp, bind_tc_ok]
  by_cases he : leaf.val = []
  · rw [if_pos (by simpa using he), if_pos he, spec_ok]; rfl
  rw [if_neg (by simpa using he), if_neg he]
  by_cases hl : 1568 ≤ leaf.val.length
  swap
  · rw [if_pos (by scalar_tac), if_neg (fun h => hl h.1), spec_ok]; rfl
  rw [if_neg (by scalar_tac)]
  step as ⟨s, hs, _⟩
  have hs' : s.val = leaf.val.take 1568 := by rw [hs, hC]; simp [List.slice]
  apply spec_bind (hL.2.2.2.2.2.2.2.2.1 s)
  intro b2 hb2
  rw [hs'] at hb2
  by_cases hk : b2 = true
  swap
  · rw [if_neg hk, if_neg (fun h => hk (hb2.trans h.2)), spec_ok]; rfl
  rw [if_pos hk, if_pos ⟨hl, hb2 ▸ hk⟩]
  step as ⟨s1, hs1, _⟩
  rw [hC] at hs1
  apply spec_bind (unpack_spec s1 varve.setup.TAIL (by rw [hT]; simp [packedLen]; omega))
  intro o2 ho2
  rw [hs1, hT] at ho2
  rw [← ho2]
  rcases o2 with _ | off
  · simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  simp only [bind_tc_ok, Option.map_some]
  step as ⟨s2, hs2, _⟩
  step as ⟨v, hv'⟩
  have e : v.val = leaf.val.take 1568 := by rw [hv', hs2, hC]; simp [List.slice]
  simp only [Option.map_some, keyView, e, hv1, nats_dig run]

/-! ## A key from its parts, and the keys of a batch -/

theorem key_new_spec [varve_keys.Ext] (sid run : Std.Array U8 48#usize) (view : Usize) (vector : Slice U16)
    (rho : Std.Array U8 32#usize) (offset : Slice U16) (hv : ∀ y ∈ vector.val, y.val < 4096)
    (hl : vector.length ≤ 2 ^ 20) :
    key.Key.new sid run view vector rho offset ⦃ k => (k.sid = sid ∧ k.run = run) ∧ k.view = view ∧
      nats k.ek.val = pack12 (nats vector.val) ++ nats rho.val ∧ k.offset.val = offset.val ⦄ := by
  have hbig := usize_big
  unfold key.Key.new
  apply spec_bind (packed_spec vector hv (by unfold packedLen; omega))
  intro ek hek
  have le : ek.val.length = packedLen vector.val.length := by
    have := congrArg List.length hek
    rwa [nats_length, pack12_length, nats_length] at this
  have lv : vector.val.length ≤ 2 ^ 20 := hl
  simp only [lift, bind_tc_ok]
  apply spec_bind (extend_spec ek rho.to_slice (by
    rw [to_slice_val]; simp [le, packedLen]; omega))
  intro ek1 hek1
  step as ⟨v, hv'⟩
  exact ⟨by rw [hek1, nats_append, hek, to_slice_val], by rw [hv']; rfl⟩

theorem keys_new_spec [varve_keys.Ext] (L : Locks) (H : Digests) (hL : LocksAre L) (hH : DigestsAre H)
    (st : varve.setup.Setup) (run : Std.Array U8 48#usize) (keys : alloc.vec.Vec (Option key.Key))
    (hst : SetupOk st) (hc : keys.length ≤ st.plan.count.val)
    (hk : ∀ x ∈ keys.val, ∀ k ∈ x, k.ek.length = 1568 ∧ k.offset.length = 205 ∧ ∀ y ∈ k.offset.val, y.val < 4096) :
    key.Keys.new st run keys ⦃ ks => ks.sid = st.sid ∧ ks.run = run ∧ ks.keys = keys ∧
      ks.tree.val.map dig = nodesOf H.node ((List.range keys.length).map fun rank =>
        L.keyLeaf (dig run) (st.plan.first.val + rank * st.plan.every.val) (leafBytes (keys.val.getD rank none))) ⦄ := by
  have := usize_big
  have hp : PlanOk st.plan := hst.2.2.2.2
  have h14 : st.plan.count.val ≤ 2 ^ 14 := hp.2.2.2.1
  have hc' : keys.val.length ≤ st.plan.count.val := hc
  generalize hg : (fun rank =>
    L.keyLeaf (dig run) (st.plan.first.val + rank * st.plan.every.val) (leafBytes (keys.val.getD rank none))) = g
  unfold key.Keys.new key.Keys.new_loop
  apply spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (Std.Array U8 48#usize)) =>
      x.val.map dig = (List.range k).map g)
    (fun x : varve.setup.Setup × alloc.vec.Vec (Std.Array U8 48#usize) =>
      x.1 = st ∧ x.2.val.map dig = (List.range keys.length).map g) _ _ _ (by simp) (by simp) ?_ ?_)
  · rintro ⟨st', leaves⟩ ⟨rfl, e⟩
    dsimp only at e
    have ll : leaves.val.length = keys.val.length := by simpa using congrArg List.length e
    change spec (Bind.bind (varve.tree.build (alloc.vec.Vec.deref leaves)) _) _
    apply spec_bind (Trees.build_spec hH _ (by simp only [Slice.length, deref_val]; omega))
    intro v hv
    rw [deref_val, e] at hv
    simp only [spec_ok]
    exact ⟨trivial, trivial, trivial, hv⟩
  · rintro k it it' x hk1 e hx
    unfold key.Keys.new_loop.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < keys.val.length := by scalar_tac
    have lx : x.val.length = k.val := by simpa using congrArg List.length hx
    apply spec_bind (Trees.keyed_spec st.plan k hp (by omega))
    intro i hi
    step as ⟨o, ho⟩
    apply spec_bind (leaf_spec o (hk o (ho ▸ List.getElem_mem hk')))
    intro v hv
    have ev : nats v.val = leafBytes (keys.val.getD k.val none) := by
      rw [List.getD_eq_getElem _ _ hk', ← ho, hv]
      cases o <;> rfl
    apply spec_bind (hL.2.2.2.2.1 run i v.deref)
    intro a ha
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx1, List.map_append, hx, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, ha,
      deref_val, ev, hi, ← hg]
  · rintro it it' x e hx
    unfold key.Keys.new_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, by rw [hx]; rfl⟩

end Locks

open Locks

theorem seals [varve_keys.Ext] : Seals := fun L hL =>
  ⟨fun k l m c κ hl hc => ⟨wrap_spec L hL k l m c κ hl hc, fun st up => by
      rw [key.Key.seal_with, serves_eq, bind_tc_ok, map_eq_pure_bind]
      by_cases h : k.sid ≠ st.sid ∨ k.view.val ≤ up.val
      · rw [if_neg (fun a => absurd h (of_decide_eq_true a)), if_pos h]
      · rw [if_pos (decide_eq_true h), if_neg h]; rfl⟩, fun k l m κ c => seal_msg L k l m κ c,
    fun k st l m up coins hl => seal_spec L hL k st l m up coins hl⟩

theorem unseals [varve_keys.Ext] : Unseals := fun L hL =>
  ⟨fun k l κ t y c => open_msg L k l κ t y c, fun o l b hl => unseal_spec L hL o l b hl⟩

theorem key_opens [varve_keys.Ext] : KeyOpens := fun L hL k cand t A rho hek hrho ht hA =>
  key_open_spec L hL k cand t A rho hek hrho ht hA

theorem releases : Releases := released_spec

theorem key_tree [varve_keys.Ext] : KeyTree := fun L H hL hH =>
  ⟨leaf_spec, fun ks h => ⟨keys_root_spec L hL ks h, keys_top_spec ks h⟩, keys_path_spec,
    fun st root run view leaf path hst => from_path_spec L H hL hH st root run view leaf path hst⟩

theorem key_new [varve_keys.Ext] : KeyNew := fun L H hL hH =>
  ⟨fun sid run view vector rho offset hv hl _ => key_new_spec sid run view vector rho offset hv hl,
    fun st run keys hst hc hk => keys_new_spec L H hL hH st run keys hst hc hk⟩

end Refine.Seed.Proof
