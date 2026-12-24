import Refine.GlazeSamples.Proof.Weigh.Sum
import Refine.GlazeSamples.Proof.Weigh.Masks
import Refine.GlazeSamples.Proof.Values.Ranges
import Refine.MoulinUnaided.Proof.CoreMaps
/-! # Both ends of the check -/
noncomputable section
namespace Refine.GlazeSamples.Score.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open _root_.Refine.MoulinUnaided (Word fp_from_i64)
open _root_.Refine.GlazeSamples.Tags (sec_new sec_deref sec_mut)

theorem images_moved (s O) (M : ℕ → Kq) (v : ℕ → F) (x : F) (i) :
    images s O (fun p => M p + inK (x * v p)) i = images s O M i + inK x * images s O (inK <| v ·) i := by
  have a (j) : adjoint (fun p => M p + inK (x * v p)) j = adjoint M j + inK x * adjoint (inK <| v ·) j := by
    unfold adjoint inK; simp only [map_mul]; split_ifs <;> ring
  unfold images; split_ifs <;> simp only [kc, turned, a, mul_sum, ← sum_add_distrib] <;> refine sum_congr rfl fun j _ => ?_ <;> simp only [inK, map_mul] <;> ring
theorem moved_same (A B : Kq) (x : F) (h : ∀ d : Fin 5, d.val ≠ 0 → B.coords d = 0) (d : Fin 5) (z : d ≠ 0) : (A + inK x * B).coords d = A.coords d := by
  rw [Kq.coords_add, inK, ← Algebra.smul_def, Kq.coords_smul, Pi.add_apply, Pi.smul_apply, h d fun e => z (Fin.ext e), smul_zero, add_zero]
theorem inv_spec {a : U64} {x : F} (h : Word a x) : moulin_core.field.Fp.inv a ⦃ r => Word r x⁻¹ ⦄ := MoulinUnaided.fp_inv h

variable [Quintic.Laws] [V : Values] {W : relation.weigh.Weights} {G z} {chi : List Kq} {s : Input} (hf : s.Formed) (lc : chi.length = count s.row.slack - 385)
  (hW : Has W s G z (chi[·]!) fun i => chi[count s.row.slack - 472 + i]!)
include hf lc hW
attribute [local irreducible] weighed images in
theorem weighs : Weighs W s G z chi := by
  rintro st p O rfl ok' hp n
  obtain ⟨n1, n2⟩ := Val.count_val hf.2.2.2.1.2.2.2.2.2.2.2.2
  have weigh := @weigh_spec _ W G z chi st ok' hf (by omega) n2 lc _ hW rfl O
  refine ⟨fun w tags m masks v M M' mu hw hm ht h0 h1 => ?_, fun keys sent d masks K D K' U hk hd hm hs => ?_⟩
  · have flat (i) (d : Fin 5) (h : d.val ≠ 0) : (inK (v i) : Kq).coords d = 0 := by rw [inK, Kq.coords_lift, Pi.single_eq_of_ne fun e => h (congrArg Fin.val e)]
    unfold relation.weigh.Weights.prove
    simp only [zn, zd, sec_new, sec_deref, bind_tc_ok]
    refine spec_bind (maps_five st tags hf hp (by omega) ht) fun base hb => ?_
    refine spec_bind (GlazeJoined.Prover.to_vec_any _ (fun _ => rfl) tags) fun k ek => spec_bind (GlazeJoined.Prover.to_vec_any _ (fun _ => rfl) _) fun mp em => ?_
    set y := fun x : F => weighed (input st) O G z (fun p => M p + inK (x * v p)) (inK x) chi
    refine spec_bind (Pₘ := fun r => AreE r.val.val 4 fun i => y ([0, 1, -1, 2] : List ℤ)[i]!) ?_ fun r hr => ?_
    · unfold relation.weigh.Weights.prove_loop
      refine range_loop _ 4 (fun j (a : relation.weigh.Maps × zeroize.Zeroizing (Std.Array field.K 4#usize) × alloc.vec.Vec field.K × alloc.vec.Vec field.K) => a.1 = m ∧
        AreE a.2.1.val.val 4 (fun i => if i < j then y ([0, 1, -1, 2] : List ℤ)[i]! else 0) ∧ (∃ C, AreE a.2.2.1.val n C ∧ ∀ i, ∀ d : Fin 5, d ≠ 0 → (C i).coords d = (M i).coords d) ∧
        ∃ C, AreE a.2.2.2.val 770 C ∧ ∀ i, ∀ d : Fin 5, d ≠ 0 → (C i).coords d = (images (input st) O M i).coords d) _ _ _ rfl (by simp)
        ⟨rfl, by simpa using zeros 4, ⟨M, ek ▸ ht, fun _ _ _ => rfl⟩, _, by rw [em, dv]; exact hb, fun _ _ _ => rfl⟩ ?_ ?_
      · rintro j it it' ⟨_, a, kk, mm⟩ hj e ⟨rfl, I1, ⟨C, I2, I3⟩, C', I4, I5⟩
        unfold relation.weigh.Weights.prove_loop.body
        simp only [e, bind_tc_ok, sec_mut, sec_deref, zm, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        step as ⟨c, ec⟩
        have vc : c.val = ([0, 1, -1, 2] : List ℤ)[j.val]! := by
          obtain ⟨j, hj'⟩ : {i : ℕ // j.val = i} := ⟨_, rfl⟩
          simp only [hj'] at ec hj ⊢; interval_cases j <;> rw [ec] <;> simp
        refine spec_bind (fp_from_i64 c) fun x hx => spec_bind (moved_spec kk.slice tags w I2 ht hw hx fun i _ d h => ⟨I3 i d fun e => h (congrArg Fin.val e), flat i d h⟩) fun k' hk' => ?_
        refine spec_bind (moved_spec mm.slice _ _ I4 (dv _ ▸ hb) (dv _ ▸ hm) hx fun i _ d h => ⟨I5 i d fun e => h (congrArg Fin.val e), images_lift _ _ v i d h⟩) fun m' hm' => spec_bind (e_of hx) fun dd hd => ?_
        refine spec_bind (weigh (K := fun p => M p + inK (c.val * v p)) (by rw [dv]; exact hk'.congr fun i _ => by rw [inK, inK, inK, map_mul])
          (by rw [dv]; exact hm'.congr fun i _ => (images_moved ..).symm) hd) fun r hr => spec_bind (upd I1 j _ rfl hj hr) fun a' ha' => ?_
        refine (spec_ok _).2 ⟨_, rfl, rfl, ha'.congr fun i _ => ?_, ⟨_, hk', fun i => moved_same _ _ _ (flat i)⟩, _, hm', fun i => moved_same _ _ _ (images_lift _ _ v i)⟩
        rw [Function.update_apply]; split
        · rename_i q; rw [q, if_pos (Nat.lt_succ_self _), ← vc]
        · simp only [show i < j.val + 1 ↔ i < j.val by omega]
      · rintro it ⟨_, a, kk, mm⟩ e ⟨-, I1, -⟩
        unfold relation.weigh.Weights.prove_loop.body
        simp only [e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, I1.congr fun i hi => if_pos hi⟩
    have y0 := aidx hr 0#usize 0 rfl (by decide); have y1 := aidx hr 1#usize 1 rfl (by decide); have y2 := aidx hr 2#usize 2 rfl (by decide); have y3 := aidx hr 3#usize 3 rfl (by decide)
    refine spec_bind (fp_from_i64 _) fun f hf' => spec_bind (inv_spec hf') fun half hh => spec_bind y1 fun _ a1 => spec_bind y2 fun _ a2 => spec_bind (e_add a1 a2) fun _ a3 => ?_
    refine spec_bind (e_scale a3 hh) fun _ a4 => spec_bind y0 fun _ a5 => spec_bind (e_sub a4 a5) fun ev he => spec_bind y1 fun _ a6 => spec_bind y2 fun _ a7 => ?_
    refine spec_bind (e_sub a6 a7) fun _ a8 => spec_bind (e_scale a8 hh) fun od ho => spec_bind y3 fun _ a9 => spec_bind y0 fun _ a10 => spec_bind (e_sub a9 a10) fun _ a11 => ?_
    refine spec_bind (e_times he _ 4 rfl) fun _ a12 => spec_bind (e_sub a11 a12) fun _ a13 => spec_bind (e_sub a13 ho) fun _ a14 => spec_bind (e_sub a14 ho) fun _ a15 => ?_
    refine spec_bind (fp_from_i64 _) fun g hg => spec_bind (inv_spec hg) fun sixth hs => spec_bind (e_scale a15 hs) fun th ht' => ?_
    have lm : masks.val.length = 2 := masks.property
    step as ⟨mk, emk⟩; step as ⟨mv, emv⟩
    rw [getElem!_pos _ _ (by omega), ← emk] at h0; rw [getElem!_pos _ _ (by omega), ← emv] at h1
    refine spec_bind y0 fun _ b0 => spec_bind (aidx h0 _ 0 rfl (by decide)) fun _ b1 => spec_bind (e_add b0 b1) fun u0 e0 => spec_bind (e_sub ho ht') fun _ b2 => ?_
    refine spec_bind (aidx h0 _ 1 rfl (by decide)) fun _ b3 => spec_bind (e_add b2 b3) fun _ b4 => spec_bind (aidx h1 _ 0 rfl (by decide)) fun _ b5 => spec_bind (e_add b4 b5) fun u1 e1 => ?_
    refine spec_bind (aidx h0 _ 2 rfl (by decide)) fun _ b6 => spec_bind (e_add he b6) fun _ b7 => spec_bind (aidx h1 _ 1 rfl (by decide)) fun _ b8 => spec_bind (e_add b7 b8) fun u2 e2 => ?_
    refine spec_bind (aidx h1 _ 2 rfl (by decide)) fun _ b9 => spec_bind (e_add ht' b9) fun u3 e3 => (spec_ok _).2 ?_
    refine (four_are e0 e1 e2 e3).congr fun i hi => ?_
    have c2 : (((2#i64 : I64).val : ℤ) : F) = 2 := by simp
    have c6 : (((6#i64 : I64).val : ℤ) : F) = 6 := by simp
    interval_cases i <;> simp only [proven, y, c2, c6, List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero, List.getElem!_cons_succ, Algebra.smul_def, inK,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] <;> ring
  · unfold relation.weigh.Weights.solve
    simp only [sec_deref, bind_tc_ok]
    refine spec_bind (maps_five st keys hf hp (by omega) hk) fun mp hmp => spec_bind (aidx hm _ 2 rfl (by decide)) fun _ a0 => spec_bind (idx hs _ 1 rfl (by decide)) fun _ a1 => ?_
    refine spec_bind (e_sub a0 a1) fun _ a2 => spec_bind (idx hs _ 2 rfl (by decide)) fun _ a3 => spec_bind (e_mul a3 hd) fun _ a4 => spec_bind (e_sub a2 a4) fun _ a5 => ?_
    refine spec_bind (e_mul a5 hd) fun _ a6 => spec_bind (aidx hm _ 1 rfl (by decide)) fun _ a7 => spec_bind (e_add a6 a7) fun _ a8 => spec_bind (idx hs _ 0 rfl (by decide)) fun _ a9 => ?_
    refine spec_bind (e_sub a8 a9) fun _ a10 => spec_bind (e_mul a10 hd) fun _ a11 => spec_bind (weigh hk (dv _ ▸ hmp) hd) fun _ a12 => ?_
    refine spec_bind (aidx hm _ 0 rfl (by decide)) fun _ a13 => spec_bind (e_add a12 a13) fun _ a14 => spec_mono (e_add a14 a11) fun r hr => hr.to ?_
    simp only [solved, sum_range_succ, sum_range_zero]; ring

end Refine.GlazeSamples.Score.Weighing
namespace Refine.GlazeSamples.Score
open Weighing Aeneas.Std.WP

attribute [local irreducible] Glaze.Runs in
theorem Weigh.claim : Weigh.Claim := by
  intro _ _ _ _ _
  refine ⟨k_mul, fun st _ _ k _ _ => maps_one st k, fun s n g h1 h2 => ?_, fun st x g z chi ok f hx lc lg hg lz => ?_, mask_values_spec, mask_keys_spec⟩
  · exact draw_runs s n g h1 h2
  have := (Val.count_val f.2.2.2.1.2.2.2.2.2.2.2.2).1
  refine spec_mono (new_spec st x g z (c := (chi[·]!)) ok f (le_trans (by decide) this) ⟨hx.length_eq.trans lc, fun i hi => ?_⟩ lg hg lz) fun _ h => weighs f lc h
  have := hx.get hi (hx.length_eq ▸ hi); dsimp only; rwa [getElem!_pos chi i (hx.length_eq ▸ hi)]

end Refine.GlazeSamples.Score
