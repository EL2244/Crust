import Refine.MoulinMajorityFull.Proof.PrepBase
import Refine.MoulinMajorityFull.Proof.Program
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Aeneas.Std.WP
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem prep_extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T)
    (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
omit X in
theorem prep_secret_extend (v : secret.Secret (alloc.vec.Vec field.Fp)) (s : Slice field.Fp)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_mono (spec_bind (prep_extend_spec _ (fun _ => rfl) v s h) fun _ e => by simpa using e) fun _ e => e

omit X in
theorem sizes_program_ok (hw : System.Platform.numBits = 64) (sz : dealt.Sizes) (x : dealt.Points)
    (pre : Prog.PreStart sz.signs.val (sizesDealt sz)) (hx : SizesFit sz x) :
    sz.program x ⦃ r => SizesMade sz x r.1 r.2 ⦄ := by
  have ⟨p1, p2⟩ := pre
  simp only [sizesDealt, Bool.false_eq_true, if_false, if_true] at p1 p2
  unfold dealt.Sizes.program
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  by_cases he : x.plain.val = []
  · have hb : alloc.vec.Vec.is_empty Global x.plain = ok true := by simp [alloc.vec.Vec.is_empty, he]
    rw [hb]; simp only [bind_tc_ok, if_true]
    unfold dealt.Sizes.followed
    step as ⟨pl, hpl⟩
    step as ⟨i, hi⟩
    have hd : Prog.dealtOf (Array.make 2#usize [pl, sz.kept] (by simp)) = sizesDealt sz := by
      funext b; cases b <;> simp [Prog.dealtOf, sizesDealt, Array.make, hpl]
    have key : ∀ pt, program.Program.public sz.signs (Array.make 2#usize [pl, sz.kept] (by simp)) i ⦃ c =>
        Prog.Is c (Prog.start true pt sz.signs.val (sizesDealt sz)) ⦄ := by
      intro pt
      have := Prog.public_spec hw sz.signs i (Array.make 2#usize [pl, sz.kept] (by simp)) (by rw [hd]; exact pre) pt
      rwa [hd] at this
    obtain ⟨c, hc, -⟩ := spec_imp_exists (key fun _ _ => 0)
    rw [hc]; simp only [bind_tc_ok, spec_ok]
    refine ⟨fun _ => ⟨fun pt => ?_, rfl⟩, fun h => absurd he h⟩
    have := key pt; rw [hc] at this; simpa using this
  · have hb : alloc.vec.Vec.is_empty Global x.plain = ok false := by simp [alloc.vec.Vec.is_empty, he]
    rw [hb]; simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    obtain ⟨h1, h2, h3, h4⟩ := hx he
    simp only [sizesDealt, Bool.false_eq_true, if_false] at h1
    have bp := x.plain.property
    have bk := x.kept.property
    step as ⟨pl, hpl⟩
    step as ⟨i1, hi1⟩
    simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨s, hs⟩
    step with prep_secret_extend as ⟨o1, ho1⟩
    · simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hs]; omega
    simp only [alloc.vec.Vec.truncate, bind_tc_ok]
    step as ⟨s2, hs2⟩
    step with prep_secret_extend as ⟨a2, ha2⟩
    step as ⟨i2, hi2⟩
    have hd : Prog.dealtOf (Array.make 2#usize [pl, sz.kept] (by simp)) = sizesDealt sz := by
      funext b; cases b <;> simp [Prog.dealtOf, sizesDealt, Array.make, hpl]
    have hal : a2.val = x.plain.val.take (sz.signs.val + sz.masks.val) ++ x.kept.val.take sz.kept.val := by
      simp [ha2, hs2, hpl]
    step with Prog.new_spec hw a2 sz.signs i2 (Array.make 2#usize [pl, sz.kept] (by simp)) (by rw [hd]; exact pre)
      (by rw [hd, hal]; simp [sizesDealt]; omega)
      (by rw [hal]; intro a ha; simp only [List.mem_append] at ha; rcases ha with ha | ha
          · exact h3 a (List.mem_of_mem_take ha)
          · exact h4 a (List.mem_of_mem_take ha)) as ⟨c, hc⟩
    rw [hd, hal] at hc
    have e : sizesDealt sz false = sz.signs.val + sz.masks.val := by simp [sizesDealt]
    refine ⟨fun h => absurd h he, fun _ => ⟨by rw [e]; exact hc, ?_, rfl, rfl, rfl⟩⟩
    simp [ho1, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hs, hpl, e]

end Refine.MoulinMajorityFull
