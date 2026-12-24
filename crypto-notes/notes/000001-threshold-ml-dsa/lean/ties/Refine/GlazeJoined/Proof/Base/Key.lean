import Refine.GlazeJoined.Proof.Base.Hash
import Refine.GlazeJoined.Statement.Calls
import Refine.Glaze.Proof.Start.Apart
/-! # What a key gives -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (draw_new_spec fill_spec two_bytes back_val)

abbrev Bytes32 := Std.Array U8 32#usize
theorem blank_spec (x : Slice U8) : keys.blank x ⦃ r => r = false ↔ ∃ y ∈ bytes x.val, y ≠ 0 ⦄ := by
  have loop : keys.blank_loop ⟨0#usize, x.len⟩ x 0#u8 ⦃ r => r.val = 0 ↔ ∀ y ∈ x.val, y.val = 0 ⦄ := by
    unfold keys.blank_loop
    refine index_loop _ (fun u (a : U8) => a.val = 0 ↔ ∀ y ∈ x.val.take u, y.val = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' o hi e h
      have hi : i.val < x.val.length := by simpa using hi
      simp only [keys.blank_loop.body, e, bind_tc_ok, lift]
      step as ⟨y, ey⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, h, List.take_succ_eq_append_getElem hi, List.forall_mem_append, List.forall_mem_singleton, ey]
    · intro it it' o e h
      simp only [keys.blank_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold keys.blank ct.open core.hint.black_box
  step with loop as ⟨a, ha⟩
  rw [decide_eq_false_iff_not, UScalar.eq_equiv, show (0#u8).val = 0 from rfl, ha]
  simp only [not_forall, bytes, List.mem_map]
  exact ⟨fun ⟨y, m, z⟩ => ⟨_, ⟨y, m, rfl⟩, fun e => z (congrArg Fin.val e)⟩, fun ⟨_, ⟨y, m, e⟩, z⟩ => ⟨y, m, fun k => z (e ▸ Fin.ext k)⟩⟩
theorem hedge_spec (K : keys.Key) ν (h : K.id.val < K.pairs.length) (step : U8) (request fresh : Slice U8)
    (hl : request.length < 2 ^ 40 ∧ fresh.length < 2 ^ 40) :
    K.hedge step request fresh ⦃ r => bytes r.val = hedge cshake (keyWith K ν) step.val (bytes request.val) (bytes fresh.val) ⦄ := by
  unfold keys.Key.hedge
  simp only [keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun d hd => ?_
  simp only [Array.to_slice_mut]
  step with fill_spec d _ hd as ⟨d', y, g1, g2, g3⟩
  have ly : y.val.length = 64 := by simpa using g1
  rw [back_val (N := 64#usize) _ y ly, g2, hedge, keyWith, Glaze.strs_index _ _ h, ← ha]
  simp [parts, two_bytes, digest, le_one, Array.make]
theorem kappa_spec (K : keys.Key) (h : Glaze.Small 31 (ip K.tested.kappa)) : K.kappa ⦃ r => ints r.val = (ip K.tested.kappa).toList.take 128 ⦄ := by
  unfold keys.Key.kappa keys.Key.kappa_loop
  refine spec_mono (fill_loop _ (fun j (v : I32) => v.val = K.tested.kappa.val[j]!.val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 128 := hi
    simp only [keys.Key.kappa_loop.body, e, keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, bind_tc_ok]
    step as ⟨y, ey⟩; step as ⟨z, ez⟩; step as ⟨a, ea⟩
    have ey' : y = K.tested.kappa.val[i.val]! := by rw [ey, getElem!_pos]
    have b := h y.val (by rw [ey', ip]; exact Vector.mem_ofFn.2 ⟨⟨i.val, by omega⟩, rfl⟩)
    rw [abs_lt] at b
    exact ⟨z, by rw [ez, ← ey', IScalar.cast_val_eq, Int.bmod_def]; simp only [IScalarTy.I32_numBits_eq, IScalarTy.I64_numBits_eq, show min 32 64 = 32 from rfl]; split_ifs <;> omega, by rw [ea]⟩
  · intro it it' x e
    simp [keys.Key.kappa_loop.body, e]
  · intro r ⟨hr, _⟩
    refine List.ext_getElem (by simp [ints]) fun j h1 h2 => ?_
    have hj : j < 128 := by simpa [ints] using h1
    have := hr j (by simp) hj
    rw [getElem!_pos r.val j (by simpa using hj)] at this
    rw [getElem!_pos K.tested.kappa.val j (by simp; omega)] at this
    simp [ints, ip, this]
theorem keys_apart_spec (pairs : Slice Bytes32) (set : Slice Usize) (i : Usize) (h : i.val < pairs.length) :
    keys.keys_apart pairs set i ⦃ r => r = true ↔ Apart (strs pairs.val) (nats set.val) i.val ⦄ := by
  have inner (j : Usize) (hj : j.val < pairs.val.length) (s : U8) : keys.keys_apart_loop0_loop0 ⟨0#usize, 32#usize⟩ pairs i j s ⦃ r =>
      r.val = 0 ↔ s.val = 0 ∧ (strs pairs.val)[j.val]! = (strs pairs.val)[i.val]! ⦄ := by
    unfold keys.keys_apart_loop0_loop0
    refine index_loop _ (fun u (x : U8) => x.val = 0 ↔ s.val = 0 ∧ ∀ t < u, pairs.val[j.val].val[t]! = pairs.val[i.val].val[t]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro t it it' o ht e g
      have ht : t.val < 32 := by simpa using ht
      simp only [keys.keys_apart_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨a, ea⟩; step as ⟨x, ex⟩; step as ⟨b, eb⟩; step as ⟨y, ey⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, g, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, ← UScalar.eq_equiv, ex, ey, ← ea, ← eb,
        getElem!_pos a.val t.val (by simpa using ht), getElem!_pos b.val t.val (by simpa using ht), and_assoc]
    · intro it it' o e g
      simp only [keys.keys_apart_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, g.trans (and_congr_right fun _ => ?_)⟩
      rw [Glaze.strs_index _ _ hj, Glaze.strs_index _ _ h, bytes_inj]
      refine ⟨fun g => List.ext_getElem (by simp) fun t h1 h2 => ?_, fun g t _ => by rw [g]⟩
      have := g t (by simpa using h1)
      rwa [getElem!_pos _ t h1, getElem!_pos _ t h2] at this
  have bit (c : Prop) [Decidable c] : (UScalar.cast_fromBool .U8 (decide c)).val = 0 ↔ ¬ c := by
    by_cases z : c <;> simp [UScalar.cast_fromBool, z] <;> first | rfl | decide
  have loop : keys.keys_apart_loop0 ⟨0#usize, pairs.len⟩ pairs i 0#u8 ⦃ r =>
      r.val = 0 ↔ ∀ j < pairs.val.length, j ≠ i.val → (strs pairs.val)[j]! ≠ (strs pairs.val)[i.val]! ⦄ := by
    unfold keys.keys_apart_loop0
    refine index_loop _ (fun u (x : U8) => x.val = 0 ↔ ∀ j < u, j ≠ i.val → (strs pairs.val)[j]! ≠ (strs pairs.val)[i.val]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' o hj e g
      simp only [keys.keys_apart_loop0.body, e, bind_tc_ok, lift]
      step with inner j (by simpa using hj) _ as ⟨d, hd⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, g, bit, UScalar.eq_equiv, show (0#u8).val = 0 from rfl, hd, bit, UScalar.eq_equiv, Nat.forall_lt_succ_right]
      tauto
    · intro it it' o e g
      simp only [keys.keys_apart_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
  have l : (strs pairs.val).length = pairs.val.length := by simp [strs]
  unfold keys.keys_apart ct.open Apart
  step with loop as ⟨a, ha⟩
  rw [l, ← ha]
  split
  · rename_i c
    have c : a.val = 0 := by simpa [UScalar.eq_equiv] using c
    refine spec_mono (Glaze.Start.pairs_apart_spec pairs set _) fun r hr => ?_
    rw [hr, Glaze.others, l, List.filter_congr (q := (· < pairs.val.length)) fun j _ => ?_]
    · simp [c, zeros]
    · have := pairs.property
      simp only [ne_eq, decide_eq_decide, core.num.Usize.MAX]
      exact ⟨And.right, fun g => ⟨by scalar_tac, g⟩⟩
  · rename_i c
    have c : a.val ≠ 0 := by simpa [UScalar.eq_equiv] using c
    simp [c]

end Refine.GlazeJoined
