import Refine.MoulinMajorityFull.Proof.CheckSizes
import Refine.MoulinMajorityFull.Proof.PackedProgCheckBase
import Rust.MoulinMajorityFull.Funs.PackedProgram
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem tab_of_words {x : List field.Fp} {l : List Moulin.Fp} (hw : x.map fpOf = l) (hok : ∀ w ∈ x, FpOk w) :
    Check.Tab Check.IsP x l.length (fun i => l.getD i 0) := by
  refine ⟨by rw [← hw, List.length_map], fun i hi => ⟨hok _ (List.getElem_mem hi), ?_⟩⟩
  rw [← hw]; simp [List.getD_eq_getElem?_getD, hi]

theorem in_order_spec (a b c : Slice field.Fp) (h : a.val.length + b.val.length + c.val.length ≤ Usize.max) :
    packed.program.in_order a b c ⦃ r => r.val = a.val ++ b.val ++ c.val ⦄ := by
  unfold packed.program.in_order
  step*
  all_goals simp_all [alloc.vec.Vec.with_capacity]
  all_goals omega
theorem fp_vec_clone_ck (v : alloc.vec.Vec field.Fp) :
    alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := field.Fp.Insts.CoreCloneClone.clone) (s := v.slice)
    fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem secret_fp_clone (x : alloc.vec.Vec field.Fp) :
    secret.Secret.Insts.CoreCloneClone.clone (core.clone.CloneallocvecVec field.Fp.Insts.CoreCloneClone)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes) x = ok x := by
  simp [secret.Secret.Insts.CoreCloneClone.clone, core.clone.CloneallocvecVec, fp_vec_clone_ck]
theorem tab_of_wordsQ {x : List field.Fq} {l : List Fq} (hw : x.map fqOf = l) (hok : ∀ w ∈ x, FqOk w) :
    Check.Tab Check.IsQ x l.length (fun i => l.getD i 0) := by
  refine ⟨by rw [← hw, List.length_map], fun i hi => ⟨hok _ (List.getElem_mem hi), ?_⟩⟩
  rw [← hw]; simp [List.getD_eq_getElem?_getD, hi]
theorem fit_tabs {G : Setup} {t : MoulinMajority.Task G} {v : Dealt} {b : Bool} {L gl : List field.Fp}
    (hL : Check.Tab Check.IsP L (count t b).1 (fun j => let e := (count t b).1 - rest t b
      if j < e then v b (rest t b + j) else v b (j - e)))
    (hG : Check.Tab Check.IsP gl (givenCount t b) (fun j => v b ((count t b).1 + j)))
    (hR : rest t b + 24 ≤ (count t b).1) :
    Check.Tab Check.IsP (L.drop ((count t b).1 - rest t b) ++
        L.slice 0 ((count t b).1 - rest t b - 8) ++ gl)
      ((count t b).1 - 8 + givenCount t b) (fun k => (fitIn t v b k).1) ∧
    Check.Tab Check.IsP (L.slice ((count t b).1 - rest t b - 8) ((count t b).1 - rest t b)) (0 + 8)
      (fun k => (fitIn t v b ((count t b).1 - 8 + givenCount t b + k)).1) := by
  refine ⟨?_, ?_⟩
  · have T3 := hL.drop ((count t b).1 - rest t b)
    rw [show (count t b).1 - ((count t b).1 - rest t b) = rest t b by omega] at T3
    have T3' : Check.Tab Check.IsP (L.drop ((count t b).1 - rest t b)) (rest t b)
        (fun k => (fitIn t v b k).1) :=
      T3.congr fun i hi => by simp only [fitIn]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
    have T4 := hL.slice (a := 0) (b := (count t b).1 - rest t b - 8) (by omega)
    simp only [Nat.sub_zero, zero_add] at T4
    have T4' : Check.Tab Check.IsP (L.slice 0 ((count t b).1 - rest t b - 8))
        ((count t b).1 - rest t b - 8) (fun i => (fitIn t v b (rest t b + i)).1) :=
      T4.congr fun i hi => by simp only [fitIn]; rw [if_pos (by omega), if_pos (by omega)]
    have h1 := T3'.append T4'
    rw [show rest t b + ((count t b).1 - rest t b - 8) = (count t b).1 - 8 by omega] at h1
    have TG' : Check.Tab Check.IsP gl (givenCount t b) (fun j => (fitIn t v b ((count t b).1 - 8 + j)).1) :=
      hG.congr fun j hj => by simp only [fitIn]; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
    exact h1.append TG'
  · have := hL.slice (a := (count t b).1 - rest t b - 8) (b := (count t b).1 - rest t b) (by omega)
    rw [show (count t b).1 - rest t b - ((count t b).1 - rest t b - 8) = 0 + 8 by omega] at this
    refine this.congr fun i hi => ?_
    simp only [fitIn]
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1; omega
end Refine.MoulinMajorityFull.Packed
