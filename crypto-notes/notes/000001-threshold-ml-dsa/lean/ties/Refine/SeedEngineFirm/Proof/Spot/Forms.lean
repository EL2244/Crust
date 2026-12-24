import Refine.SeedEngineFirm.Statement.Spot
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngineFirm.Proof.Pads
import Refine.SeedEngine.Proof.Wire
/-! # Signed entries and the bytes of spots -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open seed_engine.firm.spot (Spot Signed)
namespace Spots

theorem put_spec (W : Words64) (s : Signed) (out : alloc.vec.Vec U8) (h : out.val.length + (1 + s.values.val.length + s.signature.val.length) < 2 ^ 60) :
    firm.spot.Signed.put s out ⦃ r => bytes r.val = bytes out.val ++ (entryIn s).bytes ⦄ := by
  unfold firm.spot.Signed.put
  have := Reader.usize_max W
  simp only [Std.lift, bind_tc_ok]
  step as ⟨o1, h1⟩
  refine spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun o2 h2 => spec_mono (extend_spec _ _ (by simp [h2, h1]; omega)) fun o3 h3 => ?_
  simp [h3, h2, h1, Entry.bytes, entryIn, ← low_byte]
theorem put_all_spec (W : Words64) (l : Slice Signed) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 59) (h : Brief l.val) :
    firm.spot.Signed.put_all l out ⦃ r => bytes r.val = bytes out.val ++ l.val.flatMap (entryIn · |>.bytes) ⦄ := by
  unfold firm.spot.Signed.put_all firm.spot.Signed.put_all_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ (l.val.take k).flatMap (entryIn · |>.bytes) ∧
    o.val.length = out.val.length + ((l.val.take k).map fun s => 1 + s.values.val.length + s.signature.val.length).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi' : i.val < l.val.length := by simpa using hi
    have t : l.val.take (i.val + 1) = l.val.take i.val ++ [l.val[i.val]] := by rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have le := ((l.val.take_sublist (i.val + 1)).map fun s => 1 + s.values.val.length + s.signature.val.length).sum_le_sum (by simp)
    simp only [t, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at le
    simp only [firm.spot.Signed.put_all_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step with put_spec W s o (by rw [hs]; unfold Brief at h; omega) as ⟨r, hr⟩
    have := congrArg List.length hr
    simp only [Entry.bytes, entryIn, bytes_length, List.length_append, le_length, hs] at this
    exact ⟨_, rfl, by rw [hr, h1, t, hs, List.flatMap_append, List.append_assoc, List.flatMap_singleton], by
      simp only [t, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]; omega⟩
  · rintro it it' o e h
    simp only [firm.spot.Signed.put_all_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h.1⟩
theorem values_spec (l : Slice Signed) : firm.spot.Signed.impl.values l ⦃ r => r.val = l.val.map (·.values) ⦄ := by
  unfold firm.spot.Signed.impl.values firm.spot.Signed.impl.values_loop
  have := l.property
  refine spec_mono (list_loop _ some (fun i => l.val[i]?.map (·.values)) (fun _ => True) _ _ rfl ?_ ?_) fun r ⟨h, _⟩ => ?_
  · intro i it it' y hi e hy
    have hi' : i.val < l.val.length := by simpa using hi
    simp only [firm.spot.Signed.impl.values_loop.body, e, bind_tc_ok, vec_clone]
    step*
    exact ⟨_, _, rfl, out1_post, by simp [s_post, hi']⟩
  · intro it it' y e
    simp [firm.spot.Signed.impl.values_loop.body, e]
  · refine List.map_injective_iff.2 (Option.some_injective _) (h.trans (List.ext_getElem (by simp) fun i h1 h2 => ?_))
    simp at h1; simp [h1]
theorem list_spec (W : Words64) (b : Slice U8) (len : Usize) (h : len.val < 2 ^ 32) :
    firm.spot.Signed.list b len ⦃ r => Matches (fun x l => x.val.map entryIn = l) r (orElse .Malformed (entriesOf len.val (bytes b.val))) ⦄ := by
  unfold firm.spot.Signed.list firm.spot.Signed.list_loop entriesOf
  have := Reader.usize_max W
  have := b.property
  have s : firm.claims.SIGNATURE_BYTES.val = 4627 := by simp [firm.claims.SIGNATURE_BYTES]
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have en : n.val = 1 + len.val + 4627 := by omega
  refine spec_bind (Pₘ := fun c : Bool => c = true ↔ n.val ∣ b.val.length)
    (by simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, Nat.dvd_iff_mod_eq_zero]) fun c hc => ?_
  simp only [bytes_length, ← en]
  split
  swap
  · rename_i k; rw [if_neg (mt hc.2 k)]; exact (spec_ok _).2 rfl
  rename_i k
  rw [if_pos (hc.1 k)]
  step as ⟨m, hm⟩
  replace hm : m.val = b.val.length / n.val := hm
  rw [← hm]
  refine spec_bind (list_loop _ entryIn _ (fun _ => True) _ _ rfl ?_ ?_) fun r hr => (spec_ok _).2 hr.1
  · intro j it it' y hj e hy
    have : n.val * (j.val + 1) ≤ b.val.length := (Nat.mul_le_mul_left _ hj).trans (by rw [hm]; exact Nat.mul_div_le ..)
    have : m.val ≤ b.val.length := by rw [hm]; exact Nat.div_le_self ..
    simp only [firm.spot.Signed.list_loop.body, e, bind_tc_ok, to_vec_eq, Std.lift]
    rw [Nat.mul_add] at *
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [h2, Nat.mul_add] at h3
    step as ⟨x, hx, lx⟩
    have lx : x.val.length = n.val := by simp at lx; omega
    step as ⟨u, hu⟩
    step as ⟨i6, h6⟩
    step as ⟨v, hv, _⟩
    step as ⟨i7, h7⟩
    step as ⟨w, hw, _⟩
    step as ⟨z, hz⟩
    refine ⟨_, _, rfl, hz, ?_⟩
    have ex := slice_bytes hx
    simp only [entryIn, vec_mk_val, Entry.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [bytes_getD (by omega), hu]; simp [hx, List.slice, h1]
    · rw [slice_bytes hv, ex, List.drop_take, List.take_take, List.drop_drop, h1]; congr 1; omega
    · rw [hw, bytes_drop, ex, List.drop_take, List.drop_drop, h1, h7, Nat.add_assoc]; congr 1; omega
  · intro it it' y e
    simp [firm.spot.Signed.list_loop.body, e]
theorem number_spec (b : Slice U8) (a : Usize) (h : a.val + 4 ≤ b.val.length) :
    firm.spot.number b a ⦃ r => r.val = number (((bytes b.val).drop a.val).take 4) ∧ r.val < 2 ^ 32 ⦄ := by
  unfold firm.spot.number
  have := b.property
  simp only [Std.lift, bind_tc_ok]
  step*
  have e : (Array.make 4#usize [i, i2, i4, i6]).val = (b.val.drop a.val).take 4 := List.ext_getElem (by simp; omega) fun j h1 _ => by
    simp at h1; interval_cases j <;> simp [*]
  have c : ∀ x : U32, (UScalar.cast .Usize x).val = x.val := fun x => by scalar_tac
  rw [c, ← bytes_drop, ← bytes_take, ← e, ← u32_from_le]
  exact ⟨rfl, by scalar_tac⟩
theorem class_byte (c : firm.pads.Class) : [byte (IScalar.hcast .U8 (read_discriminant c : Isize))] = le 1 (classNo c) := by
  rw [← le_one, (Pads.class_no c).1]
theorem encode_spec (W : Words64) (s : Spot) : firm.spot.Spot.encode s ⦃ r => bytes r.val = spotBytes (siteIn s) ⦄ := by
  unfold firm.spot.Spot.encode
  have := Reader.usize_max W
  simp only [Std.lift, bind_tc_ok, to_vec_eq]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => ?_
  have l1 : o1.val.length = 68 := by simp [h1]
  step as ⟨o2, h2⟩
  refine spec_bind (extend_spec _ _ (by simp [h2, l1]; omega)) fun o3 h3 => spec_bind (extend_spec _ _ (by simp [h3, h2, l1]; omega)) fun o4 h4 =>
    spec_bind (extend_spec _ _ (by simp [h4, h3, h2, l1]; omega)) fun o5 h5 => spec_bind (extend_spec _ _ (by simp [h5, h4, h3, h2, l1]; omega)) fun o6 h6 =>
    spec_mono (extend_spec _ _ (by simp [h6, h5, h4, h3, h2, l1]; omega)) fun o7 h7 => ?_
  simp only [h7, h6, h5, h4, h3, h2, h1, bytes_append, to_slice_val, u32_to_le, u16_to_le, low_two, low_four, vec_mk_val, spotBytes, siteIn, ← class_byte]
  rfl
theorem digest_spec' (W : Words64) (s : Spot) (setup : Array U8 64#usize) :
    firm.spot.Spot.digest s setup ⦃ r => bytes r.val = spotDigest (bytes setup.val) (siteIn s) ⦄ := by
  unfold firm.spot.Spot.digest
  simp only [Std.lift, bind_tc_ok]
  step with encode_spec W s as ⟨v, hv⟩
  exact spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun r hr => by simpa [joined, Rust.parts, hv, spotDigest] using hr
theorem spot_length (s : Spot) : (spotBytes (siteIn s)).length = 147 := by simp [spotBytes, siteIn]
/-- A spot that a reader gives has these bytes. -/
theorem bytes_of {t b s} (h : s ∈ spotOf t b) : spotBytes s = b := by
  simp only [spotOf, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨l, ⟨c, -⟩, -⟩, rfl⟩ := h
  have k : ∀ a w, a + w ≤ 147 → le w (number ((b.drop a).take w)) = (b.drop a).take w := fun a w h => le_number _ (by simp; omega)
  have e : classNo ([firm.pads.Class.Bits, .Long, .Short, .Wide].getD (number ((b.drop 68).take 1)) .Large) = number ((b.drop 68).take 1) := by
    revert c; generalize number _ = n; rcases n with _ | _ | _ | _ | n <;> simp [classNo]
  simp only [spotBytes, e, k 64 4 (by omega), k 68 1 (by omega), k 69 2 (by omega), k 135 4 (by omega), k 139 4 (by omega), k 143 4 (by omega)]
  have j : ∀ a w, b.take a ++ (b.drop a).take w = b.take (a + w) := fun a w => (List.take_add ..).symm
  simp only [j, Nat.reduceAdd]
  exact List.take_of_length_le l.le
theorem ends_spec (W : Words64) : firm.spot.ENDS ⦃ a => nats a.val = [2 ^ 26, 2 ^ 22, 2 ^ 22, 2 ^ 22] ⦄ := by
  have w : System.Platform.numBits = 64 := W
  have shl : ∀ (k : I32) (n : ℕ), k.val = n → n < 64 → (1#usize <<< k : Result Usize) ⦃ r => r.val = 2 ^ n ⦄ := fun k n e h => by
    have := Nat.pow_lt_pow_right (a := 2) (by norm_num) h
    refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by omega) (by simp [w]; omega)) fun r ⟨hr, _⟩ => ?_
    rw [hr]; simp [IScalar.toNat, e, Nat.one_shiftLeft, Usize.size, Usize.numBits, w]; omega
  unfold firm.spot.ENDS
  step with shl 26#i32 26 rfl (by omega) as ⟨a, ha⟩
  step with shl 22#i32 22 rfl (by omega) as ⟨b, hb⟩
  step with shl 22#i32 22 rfl (by omega) as ⟨c, hc⟩
  step with shl 22#i32 22 rfl (by omega) as ⟨d, hd⟩
  simp [nats, *]
theorem decode_spec' (W : Words64) (t : keys.Terms) (b : Slice U8) (ht : Valid t) :
    firm.spot.Spot.decode t b ⦃ r => Matches (siteIn · = ·) r (orElse .Malformed (spotOf t (bytes b.val))) ⦄ := by
  unfold firm.spot.Spot.decode spotOf
  have M := Reader.usize_max W
  obtain ⟨-, t1, t2, -⟩ := ht
  have by147 : firm.spot.BYTES.val = 147 := by simp [firm.spot.BYTES]
  dsimp only
  split
  · rw [if_neg fun k => by rw [bytes_length] at k; scalar_tac]; exact (spec_ok _).2 rfl
  have l : b.val.length = 147 := by scalar_tac
  step as ⟨c, hc⟩
  have ec : number (((bytes b.val).drop 68).take 1) = c.val := by
    rw [← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons (by omega), hc, List.take_succ_cons, List.take_zero]; exact number_one _
  simp only [ec]
  split
  · rename_i k
    rw [if_neg fun k' => k'.2.1.1 (by have : 3 < c.val := by scalar_tac
                                      rw [List.getD_eq_default _ _ (by simp; omega)])]
    exact (spec_ok _).2 rfl
  have c3 : c.val ≤ 3 := by scalar_tac
  step with number_spec b 64#usize (by simp; omega) as ⟨n0, e0, b0⟩
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s1, h1, l1⟩
  step as ⟨s2, h2⟩
  step as ⟨s4, h4, l4⟩
  step as ⟨s5, h5⟩
  step as ⟨c', hc'⟩
  obtain rfl : c' = c := by rw [hc, hc']
  have cast : (UScalar.cast .Usize c').val = c'.val := by scalar_tac
  step as ⟨k, hk⟩
  have ek : k = [firm.pads.Class.Bits, .Long, .Short, .Wide].getD c'.val .Large := by
    rw [hk, List.getD_eq_getElem _ _ (by simp; omega)]; simp only [Array.make_val, cast]
  step with number_spec b 69#usize (by simp; omega) as ⟨n1, e1, _⟩
  step with number_spec b 135#usize (by simp; omega) as ⟨first, e2, b2⟩
  step with number_spec b 139#usize (by simp; omega) as ⟨count, e3, b3⟩
  step with number_spec b 143#usize (by simp; omega) as ⟨gap, e4, b4⟩
  step as ⟨size, hs⟩
  have set : (UScalar.cast .U32 n0).val = n0.val := by simp [UScalar.cast_val_eq]; omega
  have k4 : k ≠ .Large ∧ classNo k ≤ 3 := by
    rw [ek]; revert c3; generalize c'.val = n; rcases n with _ | _ | _ | _ | n <;> simp [classNo]
  refine spec_bind (Pₘ := fun a : Array Usize 4#usize => nats a.val = [2 ^ 26, 2 ^ 22, 2 ^ 22, 2 ^ 22]) (ends_spec W) fun a ha => ?_
  have kn := (Pads.class_no k).2
  step as ⟨z, hz⟩
  have ez : z.val = if k = .Bits then 2 ^ 26 else 2 ^ 22 := by
    rw [hz, ← Start.nats_get, ha, kn]; revert k4; cases k <;> simp [classNo]
  simp only [Pads.class_eq, bind_tc_ok]
  simp only [← e0, ← e2, ← e3, ← e4, ← ek]
  have er : (n1 &&& 65535#usize).val = number (((bytes b.val).drop 69).take 2) := by
    have l2 : 4 ≤ ((bytes b.val).drop 69).length := by simp; omega
    rw [Scalar.and_low (k := 16) (by simp), e1]
    generalize (bytes b.val).drop 69 = u at l2 ⊢
    rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩ <;> simp at l2
    have := x.isLt; have := y.isLt
    simp [number, Nat.ofDigits]; omega
  refine spec_bind (Pₘ := fun y : Array U8 64#usize × Array U8 64#usize × Bool => bytes y.1.val = (bytes b.val).take 64 ∧
    bytes y.2.1.val = ((bytes b.val).drop 71).take 64 ∧ (y.2.2 = true ↔ 1 ≤ count.val ∧ count.val ≤ (if k = .Wide then 512 else 256) ∧ gap.val ≤ z.val ∧
      first.val + (count.val - 1) * gap.val < z.val)) ?_ fun ⟨r, v, ok'⟩ ⟨y1, y2, y3⟩ => ?_
  · have p1 : bytes (Array.from_slice (Array.repeat 64#usize 0#u8) s2).val = (bytes b.val).take 64 := by
      rw [Array.from_slice_val _ _ (by simp [h2] at l1 ⊢; omega), h2, slice_bytes h1]; rfl
    have p2 : bytes (Array.from_slice (Array.repeat 64#usize 0#u8) s5).val = ((bytes b.val).drop 71).take 64 := by
      rw [Array.from_slice_val _ _ (by simp [h5] at l4 ⊢; omega), h5, slice_bytes h4]
    split
    swap; · exact (spec_ok _).2 ⟨p1, p2, by simp; scalar_tac⟩
    refine spec_bind (Pₘ := fun i : Usize => i.val = if k = .Wide then 512 else 256) (by
      by_cases w : k = .Wide <;> simp only [w, decide_true, decide_false, if_true, if_false, firm.spot.MOST] <;> step* <;>
        simp [*, Usize.size, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]) fun i hi => ?_
    split
    swap; · exact (spec_ok _).2 ⟨p1, p2, by simp; scalar_tac⟩
    split
    swap; · exact (spec_ok _).2 ⟨p1, p2, by simp; scalar_tac⟩
    have : (count.val - 1) * gap.val ≤ 2 ^ 32 * 2 ^ 26 := Nat.mul_le_mul (by omega) (by have : gap.val ≤ z.val := ‹gap ≤ z›; split at ez <;> omega)
    step*
    exact ⟨p1, p2, by simp; scalar_tac⟩
  dsimp only at y1 y2 y3
  simp only [uncurry_apply_pair]
  rw [set] at hs
  have size' : (UScalar.cast .Usize size).val = (members n0.val).card := by rw [← hs]; scalar_tac
  have B : Bounded ⟨(bytes b.val).take 64, ((bytes b.val).drop 71).take 64, k, n0.val, number (((bytes b.val).drop 69).take 2), first.val, count.val, gap.val⟩ ↔
      ok' = true := by rw [y3, ez]; simp [Bounded, k4.1]
  simp only [B, bytes_length, l, true_and]
  split
  swap; · rename_i c; rw [if_neg fun k => c k.1]; exact (spec_ok _).2 rfl
  split
  · rw [if_neg fun k => by scalar_tac]; exact (spec_ok _).2 rfl
  step as ⟨f2, hf⟩
  split
  · rw [if_neg fun k => by scalar_tac]; exact (spec_ok _).2 rfl
  step as ⟨y, hy, _⟩
  rw [set] at hy
  split
  · rw [if_neg fun k => by have := shr_zero.2 k.2.2.2; scalar_tac]; exact (spec_ok _).2 rfl
  · rw [if_pos ⟨‹_›, by scalar_tac, by scalar_tac, shr_zero.1 (by scalar_tac)⟩]
    exact (spec_ok _).2 (by simp only [orElse, Matches, siteIn, y1, y2, set, er])

end Spots
end Refine.SeedEngineFirm.Proof
