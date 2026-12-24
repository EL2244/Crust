import Refine.GlazeLasting.Proof.Ring.Consts
import Refine.GlazeLasting.Proof.Ring.Base
import Refine.MoulinCore.Proof.Ntt.All
import Refine.MoulinCore.Proof.Field.Fp
/-! # The calls of ring.rs modulo P -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin
open _root_.Moulin (Fp P)
open MoulinUnaided.Wire (Holding)
open MoulinUnaided.Ring (big wrap wrap_eq big_word big_add big_sub shl_spec shr_spec mul_u64_spec sign_spec)
variable {l : List U64} {n : ℕ} {f : ℕ → Fp} {v : List Fp}

theorem holding_of (h : Fps l n f) : Holding l ((List.range n).map f) := by
  refine List.ext_getElem (by simp [nats, h.1]) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa [nats] using h1
  simpa [nats] using (h.get hi).val
theorem fps_of (h : Holding l v) : Fps l v.length (v[·]!) := by
  have len : l.length = v.length := by simpa [nats] using congrArg List.length h
  refine ⟨len, fun i hi => ?_⟩
  have : (nats l)[i]'(by simpa [nats] using len ▸ hi) = (v.map ZMod.val)[i]'(by simpa using hi) := by simp only [show nats l = _ from h]
  simp only [nats, List.getElem_map] at this
  show Fp1 l[i]! v[i]!
  rw [getElem!_pos l i (len ▸ hi), getElem!_pos v i hi]
  exact ⟨this ▸ ZMod.val_lt _, by rw [this, ZMod.natCast_zmod_val]⟩
theorem slots_each {s : Slice U64} (h : Holding s.val v) (hn : 256 ∣ v.length) : moulin_core.ntt.forward_each s ⦃ r => Holding r.val (slotsOf v) ⦄ := by
  refine spec_mono (Circ.forward_each_spec s _ _ (fps_of h)) fun r hr => holding_of (hr.congr fun c hc => ?_)
  rw [Mapping.apply, if_pos (by simp only [Mapping.size]; omega)]
  show _root_.Moulin.Proof.ntt (fun i : Fin 256 => v[256 * (c / 256) + (256 * 0 + i.val)]!) (.ofNat 256 (c % 256)) = _
  simp only [Nat.mul_zero, Nat.zero_add]
theorem unslot_each {s : Slice U64} (h : Holding s.val v) (hn : 256 ∣ v.length) : moulin_core.ntt.inverse_each s ⦃ r => Holding r.val (unslot v) ⦄ := by
  refine spec_mono (Circ.inverse_each_spec s _ _ (fps_of h)) fun r hr => holding_of (hr.congr fun c hc => ?_)
  rw [Mapping.apply, if_pos (by simp only [Mapping.size]; omega)]; rfl
theorem list_eq {α : Type} [Inhabited α] (v : List α) : (List.range v.length).map (v[·]!) = v :=
  List.ext_getElem (by simp) fun i h1 h2 => by rw [List.getElem_map, List.getElem_range, getElem!_pos v i h2]

theorem slots_holds (x : Slice I64) (hn : 256 ∣ x.length) : ring.slots x ⦃ r => Holding r.val (slotsOf (x.val.map fun a => (a.val : Fp))) ⦄ := by
  unfold ring.slots ring.slots_loop
  have : alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone moulin_core.field.Fp.ZERO x.len ⦃ r => r.val = List.replicate x.len.val moulin_core.field.Fp.ZERO ⦄ := by
    step as ⟨r, hr⟩ <;> first | exact hr | rfl
  step with this as ⟨o, ho⟩
  simp only [secret_new, secret_deref_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (range_loop _ x.val.length (fun j (s : alloc.vec.Vec U64) => Fps s.val x.val.length fun m => if m < j then ((x.val[m]!).val : Fp) else 0)
    (fun s => Fps s.val x.val.length fun m => ((x.val[m]!).val : Fp)) _ _ (by simp) (by simp) ?_ ?_ ?_) fun s hs => ?_
  · refine ⟨by simp [ho], fun i hi => ?_⟩
    rw [ho, getElem!_pos _ i (by simpa using hi)]; simpa using Circ.zero_fp
  · rintro i it it' s hi e hs
    have := hs.1
    unfold ring.slots_loop.body
    simp only [e, bind_tc_ok, secret_deref_mut, lift, P_eq]
    step as ⟨a, ha⟩
    step as ⟨p, hp⟩
    have pv : p.val = 16476570255361 * 2 ^ 20 := by
      rw [hp, show (UScalar.hcast .I128 16476570255361#u64).val = 16476570255361 by rw [UScalar.hcast_val_eq]; decide +kernel]
      simp only [I128.size, I128.numBits, IScalarTy.numBits]; decide +kernel
    have av : (IScalar.cast .I128 a).val = a.val := by simp
    have lo : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63 := by scalar_tac
    have sv : (core.num.I128.wrapping_add (IScalar.cast .I128 a) p).val = a.val + 16476570255361 * 2 ^ 20 := by
      rw [core.num.I128.wrapping_add_val_eq, av, pv]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    have uv : ((IScalar.hcast .U128 (core.num.I128.wrapping_add (IScalar.cast .I128 a) p)).val : ℤ) = a.val + 16476570255361 * 2 ^ 20 := by
      rw [IScalar.hcast_val_eq, sv]; simp; omega
    have small : (IScalar.hcast .U128 (core.num.I128.wrapping_add (IScalar.cast .I128 a) p)).val < 2 ^ 100 := by omega
    step with fp_reduce_wide_spec _ small as ⟨z, hz1, hz2⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    refine (hs.set i.val ⟨hz1, hz2⟩).congr fun m _ => ?_
    by_cases c : m = i.val
    · rw [if_pos c, if_pos (by omega), c, getElem!_pos x.val i.val hi, ← ha, ← Int.cast_natCast, uv]
      have : ((16476570255361 : ℕ) : Fp) = 0 := ZMod.natCast_self P
      push_cast at this ⊢; rw [this]; ring
    · rw [if_neg c]; congr 1; apply propext; omega
  · rintro it s e hs
    unfold ring.slots_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => if_pos hm⟩
  · have : Holding s.slice.val (x.val.map fun a => (a.val : Fp)) := by
      have := holding_of hs
      rwa [show (fun m : ℕ => ((x.val[m]!).val : Fp)) = (fun a : I64 => (a.val : Fp)) ∘ (x.val[·]!) from rfl, ← List.map_map, list_eq] at this
    step with slots_each this (by simpa using hn) as ⟨r, hr⟩
    exact hr

theorem from_slots_holds (w : Slice U64) (h : Holding w.val v) (hn : 256 ∣ v.length) : ring.from_slots w ⦃ r => Holding r.val (unslot v) ⦄ := by
  unfold ring.from_slots
  obtain ⟨⟨s⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec moulin_core.field.Fp.Insts.CoreCloneClone w fun _ _ => rfl)
  simp only [e, secret_new, secret_deref_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step with unslot_each h hn as ⟨r, hr⟩
  exact hr

theorem turned (x : ℕ → Fp) {u : ℕ} (hu : u < 256) : (if u = 0 then _root_.Moulin.Proof.intt (fun k : Fin 256 => x k) (.ofNat 256 0)
    else -_root_.Moulin.Proof.intt (fun k : Fin 256 => x k) (.ofNat 256 (256 - u))) * ((256 : ℕ) : Fp) = ∑ k ∈ range 256, x k * _root_.Moulin.Proof.psi ^ ((2 * k + 1) * u) := by
  have half := _root_.Moulin.Proof.Up.Alg.psi_half
  have ne : _root_.Moulin.Proof.psi ≠ 0 := fun h => by rw [h] at half; simp at half
  have n0 : (256 : Fp) ≠ 0 := by decide +kernel
  rw [← Fin.sum_univ_eq_sum_range (fun k => x k * _root_.Moulin.Proof.psi ^ ((2 * k + 1) * u))]
  simp only [_root_.Moulin.Proof.intt, smul_eq_mul, Nat.cast_ofNat]
  split_ifs with c
  · subst c; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ n0, one_mul]; simp
  · rw [neg_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ n0, one_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have e : _root_.Moulin.Proof.psi ^ ((2 * k.val + 1) * u) * _root_.Moulin.Proof.psi ^ ((2 * k.val + 1) * (256 - u)) = -1 := by
      rw [← pow_add, ← mul_add, show u + (256 - u) = 256 by omega, mul_comm, pow_mul, half, pow_succ, pow_mul]; simp
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), inv_pow, eq_div_of_mul_eq (pow_ne_zero _ ne) e]; ring

theorem functional_holds (w : Slice U64) (h : Holding w.val v) (hn : 256 ∣ v.length) (hs : v.length ≤ 2 ^ 24) :
    ring.functional w ⦃ r => r.val.map (·.val) = functional v ⦄ := by
  have dv := degree_val; have := usize_big; have len := (fps_of h).1
  unfold ring.functional ring.functional_loop
  step with from_slots_holds w h hn as ⟨u, hu⟩
  have hu := fps_of hu
  rw [show (unslot v).length = v.length by simp [unslot, each]] at hu
  have get {m : ℕ} (hm : m < v.length) : (unslot v)[m]! = _root_.Moulin.Proof.intt (fun k : Fin 256 => v[256 * (m / 256) + k]!) (.ofNat 256 (m % 256)) :=
    map_range_get _ hm
  simp only [lift, bind_tc_ok, moulin_core.field.Fp.residue]
  have nv : Fp1 (UScalar.cast .U64 params.DEGREE) ((256 : ℕ) : Fp) := by
    have : (UScalar.cast .U64 params.DEGREE).val = 256 := by rw [usize_cast_u64, dv]
    exact ⟨by rw [this]; decide, by rw [this]⟩
  step as ⟨o, ho⟩
  generalize hF : (fun m => (∑ k ∈ range 256, v[256 * (m / 256) + k]! * _root_.Moulin.Proof.psi ^ ((2 * k + 1) * (m % 256))).valMinAbs) = F
  refine range_loop _ v.length (fun j (s : alloc.vec.Vec I64) => s.val.length = v.length ∧ ∀ m < j, (s.val[m]!).val = F m) _ _ _ (by simpa using len) (by simp)
    ⟨by simp [ho, len], fun m hm => by simp at hm⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have := hu.1
    unfold ring.functional_loop.body
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨i1, h3⟩
    rw [dv] at h3
    have : (if i1 = 0#usize then alloc.vec.Vec.index_usize u i else do
        let i2 ← i + params.DEGREE
        let i3 ← i % params.DEGREE
        let i4 ← 2#usize * i3
        let i5 ← i2 - i4
        let f ← alloc.vec.Vec.index_usize u i5
        moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f) ⦃ z => Fp1 z (if i.val % 256 = 0 then
          _root_.Moulin.Proof.intt (fun k : Fin 256 => v[256 * (i.val / 256) + k]!) (.ofNat 256 0)
          else -_root_.Moulin.Proof.intt (fun k : Fin 256 => v[256 * (i.val / 256) + k]!) (.ofNat 256 (256 - i.val % 256))) ⦄ := by
      split
      · next c =>
        have c : i1.val = 0 := by rw [c]; rfl
        step as ⟨z, hz⟩
        have := hu.get (i := i.val) (by omega)
        rw [get hi, show i.val % 256 = 0 by omega] at this
        rw [if_pos (by omega), hz]; exact this
      · next c =>
        have c : i1.val ≠ 0 := fun d => c (UScalar.eq_of_val_eq d)
        step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        rw [dv] at h2 h3
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨z, hz⟩
        have := hu.get (i := i5.val) (by omega)
        rw [← hz, get (by omega), show i5.val / 256 = i.val / 256 by omega, show i5.val % 256 = 256 - i.val % 256 by omega] at this
        refine spec_mono (fp_neg_spec z this.1) fun r hr => ?_
        rw [if_neg (by omega)]; exact ⟨hr.1, hr.2.trans (congrArg Neg.neg this.2)⟩
    step with this as ⟨z, hz⟩
    step with Circ.mul_spec _ _ _ _ hz nv as ⟨p, hp⟩
    rw [turned (fun k => v[256 * (i.val / 256) + k]!) (by omega)] at hp
    step with fp_centred_spec p hp.1 as ⟨c, hc⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun m hm => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    rw [get_set]; split_ifs with d
    · rw [hc, d.1, ← hF, show fpOf p = _ from hp.2]
    · exact h2 m (by omega)
  · rintro it s e ⟨h1, h2⟩
    unfold ring.functional_loop.body
    simp only [e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, List.ext_getElem (by simp [functional, each, h1]) fun m a b => ?_⟩
    have hm : m < s.val.length := by simpa using a
    rw [List.getElem_map, ← getElem!_pos _ m hm, h2 m (by omega), ← hF]; simp [functional, each]

theorem decode_holds (s : Slice U64) (bits : U32) (hn : 256 ∣ s.length) (h1 : 9 ≤ bits.val) (h2 : bits.val ≤ 64) :
    ring.decode s bits ⦃ r => Holding r.val (decode (nats s.val) bits.val) ⦄ := by
  unfold ring.decode ring.decode_loop
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  generalize hF : (fun a : ℕ => -(Q : Fp) * ((P * a + 2 ^ (bits.val - 1)) / 2 ^ bits.val : ℕ)) = F
  refine spec_bind (range_loop _ s.val.length (fun j (o : alloc.vec.Vec U64) => Fps o.val j fun m => F (s.val[m]!).val)
    (fun o => Fps o.val s.val.length fun m => F (s.val[m]!).val) _ _ (by simp) (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp at hi⟩ ?_ ?_) fun o ho => ?_
  · rintro i it it' o hi e ho
    have := ho.1; have := s.property
    unfold ring.decode_loop.body ring.MINUS_Q
    simp only [e, bind_tc_ok, lift, P_eq, moulin_core.field.Fp.residue]
    step as ⟨a, ha⟩
    have av : (UScalar.cast .U128 a).val = a.val := by simp
    have pv : (UScalar.cast .U128 16476570255361#u64).val = 16476570255361 := by simp
    have lt : a.val < 2 ^ 64 := by scalar_tac
    have mx : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
    have m : (UScalar.cast .U128 16476570255361#u64).val * (UScalar.cast .U128 a).val = 16476570255361 * a.val := by rw [av, pv]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have p1 : 2 ^ c.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    replace hd : d.val = 2 ^ c.val := by rw [hd, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
    step as ⟨g, hg⟩
    step as ⟨r, hr⟩
    rw [Nat.shiftRight_eq_div_pow] at hr
    have p2 : 2 ^ 9 ≤ 2 ^ bits.val := Nat.pow_le_pow_right (by omega) h1
    have small : r.val < 2 ^ 100 := by rw [hr]; exact (Nat.div_le_div_left p2 (by omega)).trans_lt (by omega)
    step with fp_reduce_wide_spec _ small as ⟨z, hz1, hz2⟩
    step with Circ.mul_spec z 7137273400308#u64 _ (-(Q : Fp)) ⟨hz1, hz2⟩ ⟨by decide, by decide +kernel⟩ as ⟨y, hy⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', ho.1], fun m hm => ?_⟩
    rw [ho']
    by_cases c : m < i.val
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact ho.2 m c
    · obtain rfl : m = i.val := by omega
      dsimp only
      rw [List.getElem!_append_right _ _ _ (by omega), ho.1, Nat.sub_self, getElem!_pos s.val i.val hi, ← ha, ← hF]
      rw [mul_comm, hr, hg, hb, m, hd, hc] at hy; exact hy
  · rintro it o e ho
    unfold ring.decode_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, ho⟩
  · have : Holding o.slice.val ((nats s.val).map F) := by
      have := holding_of ho
      rwa [show (fun m : ℕ => F (s.val[m]!).val) = (fun a : U64 => F a.val) ∘ (s.val[·]!) from rfl, ← List.map_map, list_eq,
        show (fun a : U64 => F a.val) = F ∘ (·.val) from rfl, ← List.map_map] at this
    step with slots_each this (by simpa [nats] using hn) as ⟨r, hr⟩
    rw [decode, hF]; exact hr

theorem quotient {w e : ℕ} (hw : w < 2 ^ 186) (he : e = w / 2 ^ 133) : w / (2 * 5444517870735015415413993718908291373057) = if w < 5444517870735015415413993718908291373057 * ((e + 1) * 2) then e else e + 1 := by
  split_ifs <;> omega
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem top_rest (s : moulin_mpc.ring.int192.I192) (bits : U32) {S : ℕ} (hb : bits.val ≤ 52) (hs : big s = S) (p2 : S ≤ 2 ^ 185)
    (modulus : zq.Q ⦃ r => big r = 5444517870735015415413993718908291373057 ⦄) : (do
      let i3 ← zq.Q
      let whole ← moulin_mpc.ring.int192.I192.add s i3
      let i4 ← moulin_mpc.ring.int192.I192.shr whole 133#u32
      let estimate ← Array.index_usize i4 0#usize
      let i5 ← lift (core.num.U64.wrapping_add estimate 1#u64)
      let i6 ← i5 <<< 1#i32
      let i7 ← zq.Q
      let i8 ← moulin_mpc.ring.int192.I192.mul_u64 i7 i6
      let rest ← moulin_mpc.ring.int192.I192.sub whole i8
      let i9 ← lift (core.num.U64.wrapping_add estimate 1#u64)
      let i10 ← moulin_mpc.ring.int192.I192.sign rest
      let i11 ← core.hint.black_box i10
      let i12 ← lift (core.num.U64.wrapping_add i9 i11)
      let i13 ← 1#u64 <<< bits
      let i14 ← i13 - 1#u64
      ok (i12 &&& i14)) ⦃ r => r.val = (S + 5444517870735015415413993718908291373057) / (2 * 5444517870735015415413993718908291373057) % 2 ^ bits.val ⦄ := by
  step with modulus as ⟨m, hm⟩
  step with big_add (a := s) (b := m) as ⟨w, hw⟩
  rw [hs, hm, wrap_eq (by rw [abs_lt]; omega)] at hw
  step with shr_spec (a := w) 133#u32 (by decide) as ⟨t, ht⟩
  step as ⟨e, he⟩
  have ev : e.val = (S + 5444517870735015415413993718908291373057) / 2 ^ 133 := by
    have := big_word t
    rw [getElem!_pos _ 0 (by simp), ← he, ht, hw] at this
    omega
  have qv := quotient (by omega) ev
  have el : e.val < 2 ^ 54 := by omega
  simp only [lift, bind_tc_ok]
  have av : (core.num.U64.wrapping_add e 1#u64).val = e.val + 1 := by
    rw [core.num.U64.wrapping_add_val_eq, size64]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨d, hd⟩
  replace hd : d.val = (e.val + 1) * 2 := by rw [hd, av, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  step with modulus as ⟨m', hm'⟩
  step with mul_u64_spec (a := m') d as ⟨u, hu⟩
  rw [hm', hd, wrap_eq (by rw [abs_lt]; omega)] at hu
  step with big_sub (a := w) (b := u) as ⟨r, hr⟩
  rw [hw, hu, wrap_eq (by rw [abs_lt]; omega)] at hr
  have neg : big r < 0 ↔ S + 5444517870735015415413993718908291373057 < 5444517870735015415413993718908291373057 * ((e.val + 1) * 2) := by rw [hr, sub_neg]; exact_mod_cast Iff.rfl
  clear hr hu hw ht ev hm hm' hs p2
  step with sign_spec (a := r) as ⟨g, hg⟩
  simp only [core.hint.black_box, bind_tc_ok]
  step as ⟨o, ho⟩
  have p3 : 2 ^ bits.val ≤ 2 ^ 52 := Nat.pow_le_pow_right (by omega) hb
  have p4 : 0 < 2 ^ bits.val := by positivity
  replace ho : o.val = 2 ^ bits.val := by rw [ho, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  step as ⟨k, hk⟩
  rw [UScalar.val_and, hk, ho, Nat.and_two_pow_sub_one_eq_mod, qv, core.num.U64.wrapping_add_val_eq, av, size64]
  refine congrArg (· % 2 ^ bits.val) ?_
  split_ifs with c
  · rw [hg.1 (neg.2 c)]; clear neg c qv; omega
  · rw [hg.2 (mt neg.1 c)]; clear neg c qv; omega
theorem top_bits_holds [A : Arith.Laws] (x : zq.Zq) (v : ZQ) (bits : U32) (h : IsZ x v) (hb : bits.val ≤ 52) :
    ring.top_bits x bits ⦃ r => r.val = topBits v bits.val ⦄ := by
  have q : Q = 5444517870735015415413993718908291373057 := by decide +kernel
  unfold ring.top_bits topBits
  step with (A.from_big ring.OVER_P) as ⟨z, hz⟩
  rw [over_p_val] at hz
  step with A.mul h hz as ⟨z1, h1⟩
  rw [← div_eq_mul_inv] at h1
  step with A.value h1 as ⟨y, hy⟩
  have lt : (v / P).val < 5444517870735015415413993718908291373057 := (ZMod.val_lt _).trans_eq q
  generalize (v / P).val = Y at *
  step as ⟨b1, hb1⟩
  have p1 : 2 ^ b1.val ≤ 2 ^ 53 := Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : 2 ^ b1.val * Y ≤ 2 ^ 53 * 2 ^ 132 := Nat.mul_le_mul p1 (by omega)
  rw [← hb1, q]
  generalize hS : 2 ^ b1.val * Y = S at *
  step with shl_spec (a := y) b1 (by omega) as ⟨s, hs⟩
  rw [hy, show (Y : ℤ) * 2 ^ b1.val = S by rw [← hS]; push_cast; ring, wrap_eq (by rw [abs_lt]; omega)] at hs
  exact top_rest s bits hb hs p2 (spec_mono A.modulus fun r hr => hr.trans (congrArg Nat.cast q))

theorem slotsClaim : SlotsClaim := ⟨slots_holds, fun w _ => from_slots_holds w, fun w _ => functional_holds w, top_bits_holds, decode_holds⟩
end Refine.GlazeLasting.Ring
