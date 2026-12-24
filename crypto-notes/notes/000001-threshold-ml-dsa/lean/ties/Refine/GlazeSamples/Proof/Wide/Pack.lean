import Refine.GlazeSamples.Statement.Wide
import Refine.GlazeLasting.Proof.Arith.Pack
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # Packed residues modulo Q2 and modulo P -/
noncomputable section
namespace Refine.GlazeSamples.Wide.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open MoulinUnaided.Ring (big three lt64 big_three less_spec Mask)
open GlazeLasting.Arith.Own (number_append number_drop number_take le_add le_congr u128_to_le idx0 idx1 idx2 to128 size128 mod128 or_up)
open moulin_mpc.ring.int192 (I192)

theorem reserve_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize) (h : v.val.length + n.val ≤ Usize.max) :
    glaze_lasting_samples.alloc.vec.Vec.reserve_exact A v n ⦃ r => r = v ⦄ := _root_.alloc.vec.Vec.reserve_spec A v n h
theorem put (w : alloc.vec.Vec U8) (s : Slice U8) (h : w.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w s ⦃ r => bytes r.val = bytes w.val ++ bytes s.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, bytes_append]
theorem le_take {n m : ℕ} (k : ℕ) (h : m ≤ n) : (le n k).take m = le m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [le_add, List.take_left' (le_length ..)]
theorem three_le (a b c : U64) (h0 : 0 ≤ big (Array.make 3#usize [a, b, c])) (h : big (Array.make 3#usize [a, b, c]) < 2 ^ 176) :
    le 8 a.val ++ le 8 b.val ++ le 6 c.val = le 22 (big (Array.make 3#usize [a, b, c])).toNat := by
  have ha := lt64 a; have hb := lt64 b; have hc := lt64 c
  have e : (big (Array.make 3#usize [a, b, c])).toNat = a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val := by
    rw [big_three] at h0 h ⊢; split at h0 <;> simp only [*, if_true, if_false] at h ⊢ <;> omega
  rw [e]
  generalize hn : a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val = n
  rw [show 22 = 8 + (8 + 6) from rfl, le_add, le_add, List.append_assoc, le_congr 8 (x := a.val) (y := n) (by omega),
    le_congr 8 (x := b.val) (y := n / 256 ^ 8) (by omega), le_congr 6 (x := c.val) (y := n / 256 ^ 8 / 256 ^ 8) (by omega)]
theorem packWide_succ (v : List ℤ) (m : ℕ) (h : m < v.length) : packWide (v.take (m + 1)) = packWide (v.take m) ++ le 22 v[m].toNat := by
  rw [List.take_succ_eq_append_getElem h, packWide, List.flatMap_append]; simp [packWide]
theorem packWide_length (v : List ℤ) : (packWide v).length = 22 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [packWide, List.flatMap_cons, List.length_append, le_length, ← packWide, ih, List.length_cons]; omega
theorem pack_spec {v} (x : Slice I192) (out : alloc.vec.Vec U8) (hx : Bigs x.val v) (hv : ∀ y ∈ v, 0 ≤ y ∧ y < 2 ^ 176) (h : out.length + 22 * x.length ≤ Usize.max) :
    wide.pack x out ⦃ r => bytes r.val = bytes out.val ++ packWide v ⦄ := by
  have hB : wide.BYTES.val = 22 := by simp [wide.BYTES]
  have hl : v.length = x.val.length := by rw [← hx, List.length_map]
  unfold wide.pack
  step as ⟨n, hn⟩
  refine spec_bind (reserve_spec _ _ _ (by scalar_tac)) fun o ho => ?_
  subst ho
  unfold wide.pack_loop
  refine index_loop _ (fun m (w : alloc.vec.Vec U8) => bytes w.val = bytes o.val ++ packWide (v.take m)) _ _ _ _ (by simp) (by simp [packWide]) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < x.val.length := by scalar_tac
    have lw : w.val.length = o.val.length + 22 * i.val := by
      have := congrArg List.length hw
      simp only [bytes_length, List.length_append, packWide_length, List.length_take] at this; omega
    have room : w.val.length + 22 ≤ Usize.max := by scalar_tac
    obtain ⟨a, b, c, ex⟩ := three x.val[i.val]
    have ev : v[i.val] = big (Array.make 3#usize [a, b, c]) := by subst hx; rw [List.getElem_map, ex]
    have at' : Slice.index_usize x i = ok (Array.make 3#usize [a, b, c]) := by
      obtain ⟨z, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec x i hi); rw [e1, e2, ex]
    simp only [wide.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair, at', idx0, idx1, idx2, lift]
    refine spec_bind (put _ _ (by simp; omega)) fun w1 h1 => ?_
    have l1 : w1.val.length = w.val.length + 8 := by simpa using congrArg List.length h1
    refine spec_bind (put _ _ (by simp; omega)) fun w2 h2 => ?_
    have l2 : w2.val.length = w1.val.length + 8 := by simpa using congrArg List.length h2
    step as ⟨s, s1, s2⟩
    refine spec_bind (put _ _ (by scalar_tac)) fun w3 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have hs : bytes s.val = le 6 c.val := by
      rw [s1, ← le_take c.val (show 6 ≤ 8 by omega), ← u64_to_le, ← bytes_take]; simp [List.slice]
    have := hv _ (List.getElem_mem (by omega : i.val < v.length))
    rw [h3, h2, h1, hw, packWide_succ v _ (by omega), ev, ← three_le a b c (ev ▸ this.1) (ev ▸ this.2), hs, Array.val_to_slice, Array.val_to_slice, u64_to_le, u64_to_le]
    simp only [List.append_assoc]
  · intro it it' w e hw
    simp only [wide.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hw, List.take_of_length_le (by scalar_tac)]⟩

theorem packed_pair (v w : List (ZMod onP.p)) (m : ℕ) (h : v.length = 2 * m) :
    onP.packed (v ++ w) = onP.packed v ++ le ((44 * w.length + 7) / 8) (Nat.ofDigits (2 ^ 44) (w.map ZMod.val)) := by
  have lt : Nat.ofDigits (2 ^ 44) (v.map ZMod.val) < 256 ^ (11 * m) := by
    have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 44) (l := v.map ZMod.val) (by norm_num) fun d hd => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hd
      exact (ZMod.val_lt (n := Moulin.P) u).trans (by norm_num [Moulin.P])
    rwa [List.length_map, h, ← pow_mul, show 44 * (2 * m) = 8 * (11 * m) by omega, pow_mul] at this
  have p : (2 ^ 44) ^ (2 * m) = 256 ^ (11 * m) := by rw [← pow_mul, show 44 * (2 * m) = 8 * (11 * m) by omega, pow_mul]; rfl
  simp only [Kind.packed, List.length_append, h, List.map_append, Nat.ofDigits_append, List.length_map, p]
  rw [show (44 * (2 * m + w.length) + 7) / 8 = 11 * m + (44 * w.length + 7) / 8 by omega, show (44 * (2 * m) + 7) / 8 = 11 * m by omega, le_add]
  congr 1
  · exact le_congr _ (by rw [Nat.add_mul_mod_self_left])
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]
theorem fp_pack_spec {v} (x : Slice moulin_core.field.Fp) (out : alloc.vec.Vec U8) (hx : List.Forall₂ IsP x.val v) (h : out.length + 132 * x.length ≤ Usize.max) :
    modP.pack x out ⦃ r => bytes r.val = bytes out.val ++ onP.packed v ⦄ := by
  have hl := hx.length_eq
  have get (i) (hi : i < x.val.length) : x.val[i].val = (v[i]'(hl ▸ hi)).val := List.Forall₂.get hx hi (hl ▸ hi)
  have small (u : ZMod onP.p) : u.val < 2 ^ 44 := (ZMod.val_lt (n := Moulin.P) u).trans (by norm_num [Moulin.P])
  show glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack x out ⦃ _ ⦄
  unfold glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack
  step as ⟨n, hn⟩
  step as ⟨k, hk⟩
  refine spec_bind (reserve_spec _ _ _ (by scalar_tac)) fun o ho => ?_
  subst ho
  step as ⟨c, hc⟩
  unfold glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack_loop
  refine index_loop _ (fun m (w : alloc.vec.Vec U8) => bytes w.val = bytes o.val ++ onP.packed (v.take (2 * m))) _ _ _ _ (by simp) (by simp [Kind.packed, le]) ?_ ?_
  · intro i it it' w hi e hw
    have hi : 2 * i.val < x.val.length := by scalar_tac
    have lw : w.val.length = o.val.length + 11 * i.val := by
      have := congrArg List.length hw
      simp only [bytes_length, List.length_append, Kind.packed, le_length, List.length_take] at this; omega
    have room : w.val.length + 16 ≤ Usize.max := by scalar_tac
    have mx : x.val.length ≤ Usize.max := by scalar_tac
    simp only [glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    have nx : (if j1 < x.len then (do let i4 ← 2#usize * i; let i5 ← i4 + 1#usize; let f ← Slice.index_usize x i5; moulin_core.field.Fp.value f) else ok 0#u64) ⦃ r =>
        r.val = if h : 2 * i.val + 1 < v.length then v[2 * i.val + 1].val else 0 ⦄ := by
      split
      · step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨f, hf⟩
        show ok f ⦃ _ ⦄
        rw [spec_ok, dif_pos (by scalar_tac), ← get _ (by scalar_tac), hf]
        congr 2; scalar_tac
      · rw [spec_ok, dif_neg (by scalar_tac)]; rfl
    refine spec_bind nx fun next hn' => ?_
    step as ⟨a, ha⟩
    step as ⟨f, hf⟩
    have ef : f.val = v[2 * i.val].val := by rw [← get _ hi, hf]; congr 2
    have ln : next.val < 2 ^ 44 := by rw [hn']; split; exact small _; norm_num
    have lf : f.val < 2 ^ 44 := ef ▸ small _
    simp only [show moulin_core.field.Fp.value f = ok f from rfl, bind_tc_ok]
    step as ⟨p, hp, _⟩
    have both : (UScalar.cast .U128 f ||| p).val = f.val + 2 ^ 44 * next.val := by
      rw [UScalar.val_or, hp, to128, to128, Nat.shiftLeft_eq, size128, mod128 (by omega), or_up lf]; omega
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    have tk : v.take (2 * (i.val + 1)) = v.take (2 * i.val) ++ (v.drop (2 * i.val)).take 2 := by rw [Nat.mul_succ, List.take_add]
    rw [tk, packed_pair _ _ i.val (by rw [List.length_take]; omega), ← List.append_assoc, ← hw]
    split
    · have two : 2 * i.val + 1 < v.length := by scalar_tac
      step as ⟨s, s1, s2⟩
      refine spec_bind (put _ _ (by scalar_tac)) fun w1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h1, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons two, s1]
      congr 1
      have : bytes ((core.num.U128.to_le_bytes (UScalar.cast .U128 f ||| p)).val.take 11) = le 11 (f.val + 2 ^ 44 * next.val) := by
        rw [bytes_take, u128_to_le, le_take _ (by omega), both]
      rw [ef, hn', dif_pos two] at this
      rw [show ∀ a b : ZMod onP.p, ∀ l, List.take 2 (a :: b :: l) = [a, b] from fun _ _ _ => rfl]
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero]
      simpa only [List.slice, Array.val_to_slice, List.drop_zero, Nat.sub_zero] using this
    · have one : ¬ 2 * i.val + 1 < v.length := by scalar_tac
      step as ⟨s, s1, s2⟩
      refine spec_bind (put _ _ (by scalar_tac)) fun w1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h1, List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega), s1]
      congr 1
      have : bytes ((core.num.U128.to_le_bytes (UScalar.cast .U128 f ||| p)).val.take 6) = le 6 (f.val + 2 ^ 44 * next.val) := by
        rw [bytes_take, u128_to_le, le_take _ (by omega), both]
      simpa [List.slice, Nat.ofDigits, ef, hn', one] using this
  · intro it it' w e hw
    simp only [glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hw, List.take_of_length_le (by scalar_tac)]⟩

theorem cut_packWide (v : List ℤ) : GlazeJoined.cut 22 v.length (packWide v) = v.map fun x => le 22 x.toNat := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [GlazeJoined.cut, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, ← ih, GlazeJoined.cut, packWide, List.flatMap_cons, ← packWide]
    refine List.cons_eq_cons.2 ⟨by simp [List.take_left' (le_length 22 _)], List.map_congr_left fun i _ => ?_⟩
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [show 22 * (i + 1) = 22 + 22 * i by omega, ← List.drop_drop, List.drop_left' (le_length ..)]
theorem returns : Wide.Returns := fun v hv => by
  have q : Q2 < 256 ^ 22 := by norm_num [Q2, GlazeLasting.Q, Moulin.P]
  have e : ((GlazeJoined.cut 22 v.length (packWide v)).map number) = v.map Int.toNat := by
    rw [cut_packWide, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have := hv x hx
    simp only [Function.comp, number_le]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [unpackWide, e]
  rw [if_pos ⟨packWide_length v, fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; have := hv y hy; omega⟩, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id v]
  exact List.map_congr_left fun x hx => by have := hv x hx; simp only [Function.comp, id]; omega

end Refine.GlazeSamples.Wide.Own
