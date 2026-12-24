import Refine.GlazeJoined.Proof.Prove.Masks
import Refine.Glaze.Proof.Link.Ring
/-! # The loops of the witness on integers -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

theorem take_succ' {α : Type} (l : List α) (i : ℕ) (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
theorem hcast8 (x : U8) : (UScalar.hcast .I64 x).val = x.val := by
  have : x.val < 2 ^ 8 := x.hBounds
  rw [UScalar.hcast_val_eq]; exact bmod_id' (n := 63) (by omega)
theorem hcast32 (x : U32) : (UScalar.hcast .I64 x).val = x.val := by
  have : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.hcast_val_eq]; exact bmod_id' (n := 63) (by omega)
theorem hcastS (x : Usize) (h : x.val < 2 ^ 32) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact bmod_id' (n := 63) (by omega)
theorem hcastU (x : I64) (h : 0 ≤ x.val) : ((IScalar.hcast .U64 x).val : ℤ) = x.val := by
  have := bnd64 x
  rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
theorem shl64 (x : ℤ) (n : ℕ) (h : |x * 2 ^ n| < 2 ^ 63) : (x <<< n).bmod I64.size = x * 2 ^ n := by
  rw [Int.shiftLeft_eq, show I64.size = 2 ^ (63 + 1) by simp [I64.size, I64.numBits]]; exact bmod_id h

theorem equal_spec (x y : I64) : relation.equal x y ⦃ r => r.val = if x.val = y.val then 1 else 0 ⦄ := by
  unfold relation.equal
  simp only [lift, bind_tc_ok, core.num.I64.wrapping_neg, core.hint.black_box]
  step as ⟨s, es⟩
  have z : (x ^^^ y).val = 0 ↔ x.val = y.val := by
    rw [← IScalar.bv_toInt_eq, ← IScalar.bv_toInt_eq x, ← IScalar.bv_toInt_eq y, IScalar.bv_xor, BitVec.toInt_inj,
      show (0 : ℤ) = (0#_ : BitVec IScalarTy.I64.numBits).toInt by simp, BitVec.toInt_inj, BitVec.xor_eq_zero_iff]
  generalize x ^^^ y = d at z es
  have b := bnd64 d
  have vs : s.val = if ¬ x.val = y.val then -1 else 0 := by
    rw [es, shr_sign _ rfl]
    refine if_congr ?_ rfl rfl
    rw [or_neg, ← z]
    show _ ∨ (-d.bv).toInt < 0 ↔ _
    rw [BitVec.toInt_neg, IScalar.bv_toInt_eq]
    simp only [IScalarTy.numBits, Int.bmod]; omega
  rw [(sign_and (not_sign vs) 1#i64).1]; simp

theorem rotate_spec (g : Slice I16) (a : Std.Array I32 257#usize) (hg : g.length = 257 * 257) : relation.rotate g a ⦃ r =>
    ints r.val.val = (List.range 257).map fun t => ∑ i ∈ range 257, (ints g.val)[257 * t + i]! * (ints a.val)[i]! ⦄ := by
  have D := dim_val
  have big := usize_big
  have row (j : Usize) (hj : j.val < 257) : relation.rotate_loop0_loop0 ⟨0#usize, short.DIM⟩ g a j 0#i64 ⦃ v =>
      v.val = ∑ t ∈ range 257, (ints g.val)[257 * j.val + t]! * (ints a.val)[t]! ⦄ := by
    unfold relation.rotate_loop0_loop0
    refine index_loop _ (fun k v => v.val = ∑ t ∈ range k, (ints g.val)[257 * j.val + t]! * (ints a.val)[t]! ∧ |v.val| ≤ (k : ℤ) * 2 ^ 46) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi e ⟨h1, h2⟩
      simp only [relation.rotate_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨p, ep⟩
      rw [D] at ep
      step as ⟨q, eq⟩
      have hq : q.val < g.val.length := by simp only [Slice.length] at hg; omega
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      have o : |u.val * w.val| ≤ 2 ^ 46 := by
        have := bnd16 u; have := bnd32 w
        rw [abs_mul]; exact (mul_le_mul (b := 2 ^ 15) (d := 2 ^ 31) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have m := mul64 (IScalar.cast .I64 u) (IScalar.cast .I64 w) (by rw [cast64, cast64']; omega)
      rw [cast64, cast64'] at m
      have o' := abs_le.1 o; have h2' := abs_le.1 h2
      have s := add64 v (core.num.I64.wrapping_mul (IScalar.cast .I64 u) (IScalar.cast .I64 w)) (by rw [m, abs_lt]; omega)
      refine ⟨_, rfl, ?_, by rw [s, m, abs_le]; omega⟩
      rw [s, m, sum_range_succ, h1, show 257 * j.val + i.val = q.val by omega, ints_get _ _ hq, ints_get _ _ (by simp; omega), ← eu, ← ew]
    · rintro it it' v e h
      simp only [relation.rotate_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [D] at h; exact h.1⟩
  unfold relation.rotate relation.rotate_loop0
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec I64)) => ints r.val.val = (List.range k).map fun t =>
    ∑ i ∈ range 257, (ints g.val)[257 * t + i]! * (ints a.val)[i]!) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' ⟨r⟩ hj e h
    have l : r.val.length = j.val := by simpa using congrArg List.length h
    simp only [relation.rotate_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step with row j (by omega) as ⟨v, ev⟩
    step as ⟨r', er⟩
    exact ⟨_, rfl, by rw [List.range_succ, List.map_append, ← h, er]; simp [ints, ev]⟩
  · rintro it it' r e h
    simp only [relation.rotate_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [D] at h⟩

/-- The flag of a value that must lie in [-2^k, 2^k). -/
theorem window (x : I32) (k : ℕ) (hk : k ≤ 15) {u v : I64} (hu : u.val = x.val + 2 ^ k) (hv : v.val = u.val >>> (k + 1)) :
    (IScalar.hcast .U64 v).val = 0 ↔ -2 ^ k ≤ x.val ∧ x.val < 2 ^ k := by
  rw [hcast_zero, hv, hu, shr_eq, pow_succ]
  have p : (0 : ℤ) < 2 ^ k := by positivity
  rw [Int.ediv_eq_iff_of_pos (by omega)]
  omega
theorem norm_loop (a : Std.Array I32 257#usize) (off : U64) : relation.witness_loop1 ⟨0#usize, short.DIM⟩ a off 0#i64 ⦃ o n =>
    (o.val = 0 ↔ off.val = 0 ∧ ∀ v ∈ ints a.val, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧
    ((∀ v ∈ ints a.val, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) → n.val = Glaze.sq (ints a.val)) ⦄ := by
  have D := dim_val
  unfold relation.witness_loop1
  refine index_loop _ (fun k (s : U64 × I64) => (s.1.val = 0 ↔ off.val = 0 ∧ ∀ v ∈ (ints a.val).take k, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧
    ((∀ v ∈ ints a.val, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) → s.2.val = Glaze.sq ((ints a.val).take k))) _ _ _ _ (by simp) (by simp [Glaze.sq]) ?_ ?_
  · rintro i it it' ⟨o, n⟩ hi e ⟨h1, h2⟩
    have hi' : i.val < a.val.length := by simp; omega
    simp only [relation.witness_loop1.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    step as ⟨c, ec⟩
    have vc : c.val = 2 ^ 13 := by rw [ec, shl64 _ _ (by simp)]; simp
    have := bnd32 x; have c64 := cast64 x
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    rw [← ex] at ey ez; subst ey ez
    have t : (ints a.val).take (i.val + 1) = (ints a.val).take i.val ++ [z.val] := by rw [take_succ' _ _ (by simpa using hi'), ex]; simp [ints]
    refine ⟨_, rfl, ?_, fun r => ?_⟩
    · rw [or_zero, h1, window z 13 (by omega) (by omega) ev, t]; simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
      tauto
    · have b := r _ (ex ▸ mem_ints _ _ hi')
      have s := sq_le ((ints a.val).take i.val) (2 ^ 13) fun v m => by have := r v (List.mem_of_mem_take m); rw [abs_le]; omega
      have l : (((ints a.val).take i.val).length : ℤ) ≤ 257 := by simp
      have q : 0 ≤ z.val * z.val ∧ z.val * z.val ≤ 2 ^ 26 := ⟨mul_self_nonneg _, by nlinarith⟩
      have m := mul64 (IScalar.cast .I64 z) (IScalar.cast .I64 z) (by rw [c64, abs_lt]; omega)
      have s2 : Glaze.sq ((ints a.val).take i.val) ≤ 257 * 2 ^ 26 := by nlinarith
      dsimp only at h2 ⊢
      rw [add64 _ _ (by rw [m, c64, h2 r, abs_lt]; omega), m, c64, h2 r, t]; simp [Glaze.sq, pow_two]
  · rintro it it' ⟨o, n⟩ e h
    simp only [relation.witness_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [D])] at h⟩
theorem kappa_loop (a : Std.Array I32 128#usize) (off : U64) : relation.witness_loop2 ⟨0#usize, 128#usize⟩ a off ⦃ o =>
    o.val = 0 ↔ off.val = 0 ∧ ∀ v ∈ ints a.val, -2 ^ 15 ≤ v ∧ v < 2 ^ 15 ⦄ := by
  unfold relation.witness_loop2
  refine index_loop _ (fun k (s : U64) => s.val = 0 ↔ off.val = 0 ∧ ∀ v ∈ (ints a.val).take k, -2 ^ 15 ≤ v ∧ v < 2 ^ 15) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e h1
    have hi' : i.val < a.val.length := by simpa using hi
    simp only [relation.witness_loop2.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    step as ⟨c, ec⟩
    have vc : c.val = 2 ^ 15 := by rw [ec, shl64 _ _ (by simp)]; simp
    have := bnd32 x; have c64 := cast64 x
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    have t : (ints a.val).take (i.val + 1) = (ints a.val).take i.val ++ [x.val] := by rw [take_succ' _ _ (by simpa using hi'), ex]; simp [ints]
    refine ⟨_, rfl, ?_⟩
    rw [or_zero, h1, window x 15 (by omega) (by omega) ev, t]; simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
    tauto
  · rintro it it' o e h
    simp only [relation.witness_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem room_loop (k : Glaze.Ints) (f : alloc.vec.Vec I64) (hf : f.val.length = 257) (room : I64) (hr : |room.val| ≤ 2 ^ 40) :
    relation.witness_loop3 ⟨0#usize, 256#usize⟩ ⟨k⟩ ⟨f⟩ room 0#i64 ⦃ r n =>
      ((∀ t : ℕ, |(ints k.val)[t]!| ≤ 2 ^ 25) → r.val = room.val - Glaze.sq (ints k.val)) ∧
      ((∀ t : ℕ, |(ints k.val)[t]!| ≤ 2 ^ 16) → (∀ t : ℕ, |(ints f.val)[t]!| ≤ 2 ^ 36) → n.val = ∑ t ∈ range 256, (ints k.val)[t]! * (ints f.val)[t]! ∧ |n.val| ≤ 2 ^ 60) ⦄ := by
  unfold relation.witness_loop3
  refine index_loop _ (fun j (s : I64 × I64) =>
    ((∀ t : ℕ, |(ints k.val)[t]!| ≤ 2 ^ 25) → s.1.val = room.val - ∑ t ∈ range j, (ints k.val)[t]! ^ 2 ∧ |s.1.val - room.val| ≤ (j : ℤ) * 2 ^ 50) ∧
    ((∀ t : ℕ, |(ints k.val)[t]!| ≤ 2 ^ 16) → (∀ t : ℕ, |(ints f.val)[t]!| ≤ 2 ^ 36) → s.2.val = ∑ t ∈ range j, (ints k.val)[t]! * (ints f.val)[t]! ∧
      |s.2.val| ≤ (j : ℤ) * 2 ^ 52)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨r, n⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 256 := hi
    simp only [relation.witness_loop3.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    step as ⟨w, ew⟩
    rw [← ex] at ey ez; subst ey ez
    have gx : (ints k.val)[i.val]! = z.val := by rw [ints_get _ _ (by simp; omega), ex]
    have gw : (ints f.val)[i.val]! = w.val := by rw [ints_get _ _ (by omega), ew]
    have := abs_le.1 hr
    refine ⟨_, rfl, fun b => ?_, fun b b' => ?_⟩
    · obtain ⟨p, q⟩ := h1 b
      have c := abs_le.1 (gx ▸ b i.val); have q := abs_le.1 q
      have s : 0 ≤ z.val * z.val ∧ z.val * z.val ≤ 2 ^ 50 := ⟨mul_self_nonneg _, by nlinarith⟩
      have m := mul64 z z (by rw [abs_lt]; omega)
      dsimp only at p q ⊢
      rw [sub64 _ _ (by rw [m, abs_lt]; omega), m, sum_range_succ, gx, abs_le]
      exact ⟨by rw [p]; ring, by omega, by omega⟩
    · obtain ⟨p, q⟩ := h2 b b'
      have s := abs_le.1 (show |z.val * w.val| ≤ 2 ^ 52 by
        rw [abs_mul]; exact (mul_le_mul (gx ▸ b i.val) (gw ▸ b' i.val) (abs_nonneg _) (by norm_num)).trans (by norm_num))
      have q := abs_le.1 q
      have m := mul64 z w (by rw [abs_lt]; omega)
      dsimp only at p q ⊢
      rw [add64 _ _ (by rw [m, abs_lt]; omega), m, sum_range_succ, gx, gw, abs_le]
      exact ⟨by rw [p], by omega, by omega⟩
  · rintro it it' ⟨r, n⟩ e ⟨h1, h2⟩
    simp only [relation.witness_loop3.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun b => ?_, fun b b' => ⟨(h2 b b').1, (h2 b b').2.trans (by norm_num)⟩⟩
    rw [sq_sum, show (ints k.val).length = 256 by simp]; exact (h1 b).1

end Refine.GlazeJoined.Prover
