import Refine.Freshet.Statement.Live
import Refine.Freshet.Proof.Base
import Refine.RangeKeys.Proof.Quiet
import Refine.RangeKeys.Proof.Bodies
import Refine.QuorumLock.Witness.Run
/-! # The field, calls from oracles, and the crate's bodies -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64)
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Nilas.Code (value value_ok)
open Refine.Nilas.Witness (vecOf vecOf_bytes)
open Refine.QuorumLock (Elem elem Reduced Design)

/-! ## The field -/

def wordsOf (v : Fin 9 → Fin 8380417) : Elem := .from (List.ofFn fun k => (⟨BitVec.ofNat 32 (v k).val⟩ : U32)) (by simp)
theorem wordsOf_val (v : Fin 9 → Fin 8380417) (k : Fin 9) : (wordsOf v).val[k.val]!.val = (v k).val := by
  rw [getElem!_pos _ k.val (by simp)]
  simp only [wordsOf, Std.Array.from_val, List.getElem_ofFn]
  exact u32_mk_val _ ((v k).isLt.trans (by norm_num))
theorem wordsOf_reduced (v : Fin 9 → Fin 8380417) : Reduced (wordsOf v) := fun k hk => wordsOf_val v ⟨k, hk⟩ ▸ (v _).isLt
theorem fieldExists : FieldExists := by
  refine ⟨⟨?_⟩, ?_⟩
  · have : Module.Finite (ZMod 8380417) Design := (AdjoinRoot.powerBasis' Refine.QuorumLock.monic).finite
    have : Finite Design := Module.finite_of_finite (ZMod 8380417)
    exact @Lock.mk Design _ (Fintype.ofFinite _) _ Refine.QuorumLock.design_root Refine.QuorumLock.design_onto
  · intro L
    have b : Function.Bijective fun v => elem U (wordsOf v) := ⟨fun v w h => funext fun k => Fin.ext (by
      rw [← wordsOf_val, Refine.QuorumLock.elem_inj Lock.root (wordsOf_reduced v) (wordsOf_reduced w) h, wordsOf_val]), fun y => by
      obtain ⟨a, ha, rfl⟩ := Lock.onto y
      exact ⟨fun k => ⟨_, ha k k.isLt⟩, congrArg _ (Refine.QuorumLock.elem_ext fun k hk => wordsOf_val _ ⟨k, hk⟩)⟩⟩
    rw [← Fintype.card_of_bijective b, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ## Calls from oracles -/

@[reducible] def calls (O : Oracles) : Ext where
  toQuorumLock := ⟨fun _ _ _ => fail .panic, fun _ _ => fail .panic, fun _ => fail .panic, fun _ _ _ _ => fail .panic,
    fun _ _ _ _ _ _ => fail .panic, fun _ _ _ _ => fail .panic, fun _ _ _ _ _ => fail .panic⟩
  toRangeKeys := Refine.RangeKeys.Witness.calls O.toRange
  ext_public_key := (Refine.RangeKeys.Witness.calls O.toRange).ext_kem_key
  ext_seal := (Refine.RangeKeys.Witness.calls O.toRange).ext_encapsulate
  ext_unseal s c := ok (arr 32#usize (fix 32 (O.decaps (bytes s.val) (bytes c.val))))
  ext_key_fits := (Refine.RangeKeys.Witness.calls O.toRange).ext_valid_key
  steer_row_score w t := ok ⟨BitVec.ofNat 32 (O.score (nats w.val) (nats t.val))⟩
theorem calls_run (O : Oracles) (L : Refine.RangeKeys.Code.Lengths O.toRange) (h : ∀ w t, O.score w t < 2 ^ 32) : Runs (calls O) O :=
  have R := Refine.RangeKeys.Witness.calls_run _ L
  ⟨R, R.valid, R.kemKey, R.encaps, fun _ _ => (spec_ok _).2 ((bytes_arr 32#usize _).trans (ofFn_fix 32 _ (L.decaps _ _))),
    fun _ _ _ => (spec_ok _).2 (u32_mk_val _ (h _ _))⟩
theorem callsExist : CallsExist := fun O L h => ⟨_, calls_run O L h⟩

/-! ## The bodies -/

theorem row_score_spec (w : Std.Array U16 256#usize) (t : Slice U16) (h : t.val.length = 256) :
    freshet_score.steer.row_score w t ⦃ r => r.val = rowScore (nats w.val) (nats t.val) ⦄ := by
  unfold freshet_score.steer.row_score freshet_score.steer.row_score_loop
  refine index_loop _ (fun k (s : U32) => s.val ≤ 737 * 737 * k ∧ s.val = ∑ j ∈ Finset.range k,
    let x := ((nats w.val)[j]! + (nats t.val)[j]!) % 2 ^ 16; ((min x (2 ^ 16 - x) - 26868) / 8) ^ 2) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj : j.val < 256 := hj
    unfold freshet_score.steer.row_score_loop.body freshet_score.steer.SAFE
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, core.num.I16.unsigned_abs]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have u16 (n : ℕ) : (⟨BitVec.ofNat 16 n⟩ : U16).val = n % 65536 := BitVec.toNat_ofNat n 16
    have sat (y z : U16) : (core.num.U16.saturating_sub y z).val = y.val - z.val :=
      (u16 _).trans (by have : y.val < 65536 := y.hBounds; omega)
    have size (y : U16) : (UScalar.hcast .I16 y).val.natAbs = min y.val (2 ^ 16 - y.val) := by
      have : y.val < 65536 := y.hBounds
      rw [UScalar.hcast_val_eq, show 2 ^ IScalarTy.I16.numBits = 65536 from rfl, Int.bmod_def]
      split_ifs <;> omega
    have s16 : UScalar.size .U16 = 2 ^ 16 := by simp [U16.size, U16.numBits]
    have s32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [sat, u16, size, core.num.U16.wrapping_add_val_eq, s16, hc, Nat.shiftRight_eq_div_pow] at hd
    have d1 : d.val ≤ 737 := by omega
    have d2 : d.val * d.val ≤ 737 * 737 := Nat.mul_le_mul d1 d1
    have cast : (UScalar.cast .U32 d).val = d.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    refine ⟨_, rfl, ?_⟩
    rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, s32, cast, Finset.sum_range_succ, ← h2,
      Refine.RangeKeys.nats_get, Refine.RangeKeys.nats_get, ← ha, ← hb, sq,
      show (min ((a.val + b.val) % 2 ^ 16) (2 ^ 16 - (a.val + b.val) % 2 ^ 16) - 26868) / 8 = d.val by omega]
    omega
  · rintro it it' s e ⟨-, h2⟩
    unfold freshet_score.steer.row_score_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

theorem joins : Joins := fun hq K Q hK => by
  obtain ⟨O, real, R, -⟩ := Refine.RangeKeys.joins hq K.kem hK.1
  let D (s c : Bytes) : Bytes := if h : ∃ e : A64 × Slice U8, bytes e.1.val = s ∧ bytes e.2.val = c then
    (value (K.decaps h.choose.1 h.choose.2)).elim [] fun k => bytes k.val else []
  have dec (s : A64) (c : Slice U8) : K.decaps s c ⦃ k => bytes k.val = D (bytes s.val) (bytes c.val) ⦄ := by
    obtain ⟨k, e, -⟩ := spec_imp_exists (hK.2 s c)
    have h : ∃ e : A64 × Slice U8, bytes e.1.val = bytes s.val ∧ bytes e.2.val = bytes c.val := ⟨(s, c), rfl, rfl⟩
    rw [e]
    refine (spec_ok _).2 ?_
    simp only [D]
    rw [dif_pos h, Refine.RangeKeys.array_inj h.choose_spec.1, Refine.RangeKeys.slice_inj h.choose_spec.2, value_ok e]; rfl
  exact ⟨⟨{ O with decaps := D }, rowScore⟩, real, rfl, ⟨R.nilas, R.values, R.opens, R.valid, R.kemKey, R.encaps,
    fun s c => to_slice_val c ▸ dec s c.to_slice, R.once, R.made, R.taken⟩, R.valid, R.kemKey, R.encaps, dec, row_score_spec⟩

end Refine.Freshet
