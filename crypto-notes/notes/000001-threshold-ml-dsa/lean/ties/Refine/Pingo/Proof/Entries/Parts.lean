import Refine.Pingo.Proof.Entries.Loops
import Refine.Pingo.Proof.Seeds.Make
import Refine.Glaze.Proof.Link.Ring
import Pingo.Squares.Main
/-! # The order of entries, and the tested squares -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar Finset
open _root_.Pingo.Relation (Entry)
namespace En

/-- The entry at a place. -/
def entryAt (i : ℕ) : Entry :=
  if i < 257 then .inl (.dir (.ofNat _ i)) else if i = 257 then .inl .u else .inr <|
  if i = 258 then .wrap else if i < 274 then .shell (.ofNat _ (i - 259)) else if i = 274 then .radius else if i = 275 then .pad else
  if i = 276 then .product else if i = 277 then .gap else if i < 291 then .half (.ofNat _ (i - 278)) else if i = 291 then .carry else
  if i < 295 then .root1 (.ofNat _ (i - 292)) else if i < 299 then .root3 (.ofNat _ (i - 295)) else if i < 302 then .root4 (.ofNat _ (i - 299)) else
  if i < 305 then .root5 (.ofNat _ (i - 302)) else if i < 308 then .root6 (.ofNat _ (i - 305)) else if i = 308 then .y1 else if i = 309 then .y2 else .z
theorem entryAt_index : ∀ e : Entry, entryAt e.index = e ∧ e.index < 311 := by decide +kernel
theorem order_at {R : Type} [Inhabited R] (x : Entry → R) (e : Entry) : (order x)[e.index]! = x e := by
  have inj : Function.Injective Entry.index := fun a b h => by rw [← (entryAt_index a).1, h, (entryAt_index b).1]
  rw [order, getElem!_pos _ _ (by simpa using (entryAt_index e).2), List.getElem_map, List.getElem_range, Function.comp,
    Function.leftInverse_invFun inj]

variable {C : Prop} {G : ℕ → ℤ} {D : ℕ → Prop}
theorem Ag.whole {l : List I128} {x : Entry → ℤ} (h : Ag C ((order x)[·]!) l (· < 311)) (c : C) : ints l = order x := by
  have lo : (order x).length = 311 := by simp [order]
  refine List.ext_getElem (by simp [h.1, lo]) fun i h1 h2 => ?_
  have : (l[i]!).val = (order x)[i]! := h.2 c i (lo ▸ h2)
  rw [getElem!_pos l i (by simpa using h1), getElem!_pos (order x) i h2] at this
  simpa [ints] using this

theorem deref_spec (v : alloc.vec.Vec I128) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := by
  simp [lift, alloc.vec.Vec.deref_mut]; rfl
/-- 4 i + 1, as the code forms it. -/
theorem odd_spec (i : U128) (hi : i.val < 2 ^ 62) : (i <<< 2#i32) ⦃ a =>
    ∀ n : U128, n.val = (a ||| 1#u128).val → n.val = 4 * i.val + 1 ∧ (UScalar.cast .U64 n).val = 4 * i.val + 1 ⦄ := by
  refine spec_mono (U128.ShiftLeft_IScalar_spec i 2#i32 (by simp) (by simp)) fun a ⟨ha, _⟩ n hn => ?_
  have e : a.val = 2 ^ 1 * (2 * i.val) := by
    rw [ha, Nat.shiftLeft_eq, U128.size, U128.numBits]; show _ * 2 ^ 2 % 2 ^ 128 = _; omega
  have o : n.val = 4 * i.val + 1 := by
    rw [hn, UScalar.val_or, e, ← Nat.two_pow_add_eq_or_of_lt (by decide)]; show _ + 1 = _; omega
  exact ⟨o, by rw [UScalar.cast_val_eq, o]; show _ % 2 ^ 64 = _; omega⟩
/-- put on roots whose squares have the sum n writes them and marks nothing. -/
theorem put_roots {N : Usize} {k : ℕ} (s : Slice I128) (h : Ag C G s.val D) (p : Usize) (a : Std.Array I128 N) (n bad : U128) (y : Fin k → ℤ)
    (ha : ints a.val = List.ofFn y) (hy : Squares.Roots y n.val) (hn : n.val < 2 ^ 64) (hk : k ≤ 4) (hp : p.val + k ≤ 311)
    (hG : C → ∀ t : Fin k, y t = G (p.val + t)) : relation.put s p a.to_slice n bad ⦃ r bad' =>
      Ag C G r.val (fun j => D j ∨ (p.val ≤ j ∧ j < p.val + k)) ∧ (bad'.val = 0 ↔ bad.val = 0) ⦄ := by
  have la : a.val.length = k := by simpa using congrArg List.length ha
  have get : ∀ t (ht : t < k), (a.val[t]!).val = y ⟨t, ht⟩ := fun t ht => by
    rw [getElem!_pos a.val t (by omega)]; exact intsAre_get ha t ht _
  have hl := h.1
  refine spec_mono (put_spec s p a.to_slice n bad (by simp; scalar_tac) (fun v hv => ?_) (by simp; scalar_tac)) ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 (show v ∈ a.val by simpa using hv)
    rw [intsAre_get ha t (by omega) ht]
    have := single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ ⟨t, by omega⟩)
    rw [hy.1] at this
    exact abs_lt_of_sq_lt_sq (by omega) (by norm_num)
  · rintro ⟨r, b⟩ ⟨h1, h2⟩
    have e : a.to_slice.val = a.val := by simp
    have e' : a.to_slice.length = a.val.length := by simp
    refine ⟨?_, h2.trans (and_iff_left ?_)⟩
    · rw [h1, e, e']
      exact (h.splice p.val a.val (by omega) fun c t ht => by rw [get t (by omega), hG c]).mono fun j hj => by rwa [la]
    · rw [e, ha, List.map_ofFn, List.sum_ofFn]; exact hy.1

/-- The product with the challenge is the model's spin. -/
theorem kc_spec (c full : Glaze.Ints) {y κ : Fin 256 → ℤ} (hc : IntsAre c.val y) (by1 : ∀ k, |y k| ≤ 1) (hf : IntsAre full.val κ)
    (bκ : ∀ k, |κ k| ≤ 2 ^ 18) : glaze.ring.mul_sparse c full ⦃ r => ∀ j (hj : j < 256),
      (r.val[j]!).val = Relation.spin y κ ⟨j, hj⟩ ∧ |(r.val[j]!).val| ≤ 2 ^ 28 ⦄ := by
  have gc : ∀ j (hj : j < 256), (Glaze.ip c)[j] = y ⟨j, hj⟩ := fun j hj => by
    rw [Glaze.ip_get c j hj, getElem!_pos c.val j (by simpa using hj)]; exact intsAre_get hc j hj _
  have gf : ∀ j (hj : j < 256), (Glaze.ip full)[j] = κ ⟨j, hj⟩ := fun j hj => by
    rw [Glaze.ip_get full j hj, getElem!_pos full.val j (by simpa using hj)]; exact intsAre_get hf j hj _
  refine spec_mono (Glaze.mul_sparse_small c full 19 (by norm_num) (Glaze.small_iff.2 fun j hj => by rw [gc j hj]; have := by1 ⟨j, hj⟩; omega)
    (Glaze.small_iff.2 fun j hj => by rw [gf j hj]; have := bκ ⟨j, hj⟩; omega)) fun r hr j hj => ⟨?_, (hr.2.get j hj).le⟩
  rw [← Glaze.ip_get r j hj, hr.1, Mldsa.intProduct, Vector.getElem_ofFn, Relation.spin]
  generalize (⟨j, hj⟩ : Fin 256) = k
  rw [← (Equiv.subLeft k).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  have iff : (k - e ≤ k) ↔ e ≤ k := by
    have := k.isLt; have := e.isLt
    rw [Fin.le_def, Fin.le_def, Fin.val_sub]; omega
  simp only [Equiv.subLeft_apply, sub_sub_cancel, iff, Fin.getElem_fin, gc, gf, Fin.eta, Int.cast_id]
  split_ifs <;> ring
theorem whole_small {κ : Fin 128 → ℤ} (h : ∀ t, |κ t| ≤ 2 ^ 18) (k) : |Relation.whole κ k| ≤ 2 ^ 18 := by
  unfold Relation.whole
  split_ifs
  · exact h _
  · rw [abs_neg]; exact h _
  · simp

theorem u128 (x : I128) (h : 0 ≤ x.val) : ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  have := x.hBounds
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  simp only [IScalarTy.numBits] at this
  exact Int.emod_eq_of_lt h (by show _ < 2 ^ 128; omega)
theorem u64 (x : I64) (h : x.val = 0) : (IScalar.hcast .U128 x).val = 0 := by rw [IScalar.hcast_val_eq, h]; rfl
theorem i128 {ty} (x : UScalar ty) (h : x.val < 2 ^ 100) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact b128 (by omega) (by omega)
theorem i64 (x : U16) : (UScalar.hcast .I64 x).val = x.val := by
  have : x.val < 2 ^ 16 := x.hBounds
  rw [UScalar.hcast_val_eq]; exact Sq.b64 (by omega) (by omega)
theorem low13 (x m : I64) (hm : m.val = 2 ^ 13 - 1) (h : (2 : ℤ) ^ 13 ∣ x.val) : (x &&& m).val = 0 := by
  have e : m.bv = 8191#64 := BitVec.eq_of_toInt_eq (hm.trans (by decide))
  have h' : x.bv.toInt = x.val := rfl
  have lt : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h'
  have : (x.bv &&& m.bv).toNat = 0 := by
    rw [BitVec.toNat_and, e]; show _ &&& (2 ^ 13 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]; split_ifs at h' <;> omega
  show (x.bv &&& m.bv).toInt = 0
  rw [BitVec.toInt_eq_toNat_cond, this]; simp
theorem kept {v x : ℤ} {b : ℕ} {i : ℕ} (h : (i : ℤ) = if 0 ≤ x ∧ x < 2 ^ b then x else 0) (e : x = v) :
    i < 2 ^ b ∧ (0 ≤ v → v < 2 ^ b → (i : ℤ) = v) := by
  subst e
  refine ⟨?_, fun a c => by rw [h, if_pos ⟨a, c⟩]⟩
  have : (0 : ℤ) < 2 ^ b := by positivity
  have : (i : ℤ) < 2 ^ b := by split_ifs at h <;> omega
  exact_mod_cast this

theorem norm_spec : relation.NORM ⦃ r => r.val = 8200 ⦄ := by
  unfold relation.NORM
  have : params.DIRECTION_BITS.val = 13 := by simp [params.DIRECTION_BITS]
  step as ⟨i, e, _⟩
  have : i.val = 8192 := by rw [e, this]; simp only [I64.size, I64.numBits]; decide
  step as ⟨j, ej⟩
  omega
theorem three_at (hw : Words64) (n : U64) (s : squares.Scan) {b J : ℕ} (e : (s.bits.val, s.tries.val) = (b, J)) (he : Even b) (hb : b ≤ 34)
    (hJ : J ≤ 98) (hn : n.val < 2 ^ b) : squares.three n s ⦃ r => ints r.val = List.ofFn (Squares.scan n.val b J) ⦄ := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact spec_mono (three_spec hw n s he hb hJ) fun r hr => by rwa [Nat.mod_eq_of_lt hn] at hr

end En

end Refine.Pingo
