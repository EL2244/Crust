import Refine.MoulinMajorityFull.Proof.CheckSteps
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedCheckSmall
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open _root_.Rust Moulin MoulinMajority MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Common (Bytes)
open Moulin.Engine (nth)

set_option maxHeartbeats 1000000 in
theorem last_entry_spec' {P : Plan} (hP : Check.Sized P) {folded : packed.check.Folded}
    {c₃ c₃' : InnerProduct} {keeps : Bool}
    (hx : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from folded.x).val (P.k2 + 1) c₃.x)
    (hy : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from folded.y).val (P.k2 + 1) c₃.y)
    (hk : keeps = true → Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from folded.xk).val (P.k2 + 1) c₃'.x ∧
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from folded.yk).val (P.k2 + 1) c₃'.y ∧
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from folded.z).val 1 (fun _ => c₃'.z))
    (hn : keeps = false → (show alloc.vec.Vec field.Kp from folded.z).val = [])
    {own : Slice field.Fp} {M : ℕ → Moulin.Fp} (hown : keeps = true → Check.Tab Check.IsP own.val (32 + 16 * P.k1 + 16 * P.k2) M)
    {sums : Slice field.Fp} {s : ℕ → Moulin.Fp} (hs : Check.Tab Check.IsP sums.val (16 * P.k2) s)
    {τ : Sums} (hτ : ∀ m < 2 * P.k2, nth τ m = quad4 s m)
    {r : field.Kp} {ρ₂ : Check.Kp} (hr : Check.Is4 r ρ₂) {a : Array Usize 2#usize} (ha : a.val.map (·.val) = [P.k1, P.k2])
    {fits : Array (secret.Secret (alloc.vec.Vec U8)) 3#usize} {f0 f1 f2 : Bytes}
    (hf0 : bytes (show alloc.vec.Vec U8 from fits.val[0]!).val = f0) (hf1 : bytes (show alloc.vec.Vec U8 from fits.val[1]!).val = f1)
    (hf2 : bytes (show alloc.vec.Vec U8 from fits.val[2]!).val = f2) (hl0 : f0.length ≤ 64) (hl1 : f1.length ≤ 64)
    (hl2 : f2.length ≤ 64) :
    packed.check.last_entry folded own sums r a fits ⦃ w =>
      bytes w.val = MoulinMajority.pack [(false, 16)] (ofP (flatten (nth ![(P.fourth.folded c₃ 0 0 ρ₂).x 0, (P.fourth.folded c₃ 0 0 ρ₂).y 0]))) ++
           f0 ++ (if keeps then MoulinMajority.pack [(false, 24)] (ofP (flatten (nth ![
             (P.fourth.folded c₃' (fun m => quad4 (fun j => M (16 * P.k1 + 32 + j)) m) τ ρ₂).x 0,
             (P.fourth.folded c₃' (fun m => quad4 (fun j => M (16 * P.k1 + 32 + j)) m) τ ρ₂).y 0,
             (P.fourth.folded c₃' (fun m => quad4 (fun j => M (16 * P.k1 + 32 + j)) m) τ ρ₂).z]))) ++ f1 ++ f2 else []) ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hP.bounds
  have hbig := Audit.usize_big
  have ha0 : (a.val[0]'(by simp [a.property])).val = P.k1 := by have := congrArg (·[0]?) ha; simpa using this
  have ha1 : (a.val[1]'(by simp [a.property])).val = P.k2 := by have := congrArg (·[1]?) ha; simpa using this
  unfold packed.check.last_entry
  step as ⟨k1, ek1⟩
  step as ⟨k2, ek2⟩
  have hk1 : k1.val = P.k1 := by rw [ek1]; exact ha0
  have hk2 : k2.val = P.k2 := by rw [ek2]; exact ha1
  step with Check.integers_as_points_spec k2 (by omega) as ⟨p1, hp1⟩
  rw [hk2] at hp1
  step with Check.weights_at_spec hr (points := alloc.vec.Vec.deref p1) hp1.deref as ⟨w, hw⟩
  have put {E : ℕ → Check.Kp} {a b : alloc.vec.Vec field.Fp} {f : field.Kp} {s : Slice field.Fp} (e : ℕ)
      (ha : Check.Tab Check.IsP a.val (8 * e) (flatten E)) (hf : Check.Is4 f (E e)) (es : s = f.to_slice)
      (eb : b.val = a.val ++ s.val) : Check.Tab Check.IsP b.val (8 * (e + 1)) (flatten E) := by
    rw [eb, es, Nat.mul_succ, Array.val_to_slice]
    exact ha.append ((Check.is4_iff.1 hf).congr fun k hk => (Check.part_quads _ _ _ hk).symm)
  set x := P.fourth.folded c₃ 0 0 ρ₂ with hxd
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have t0 : Check.Tab Check.IsP (alloc.vec.Vec.with_capacity U64 16#usize).val 0 (flatten (nth ![x.x 0, x.y 0])) :=
    by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.IsP) _
  have := t0.1
  step with Check.inner_spec hw.deref hx.deref le_rfl as ⟨f, hf⟩
  step as ⟨s3, es3⟩
  step as ⟨l1, el1⟩
  have t1 := put 0 t0 (by rw [hxd]; show Check.Is4 f (P.fourth.ext c₃.x ρ₂ 0); rwa [Check.fourth_ext]) es3 el1
  have := t1.1
  step with Check.inner_spec hw.deref hy.deref le_rfl as ⟨g, hg⟩
  step as ⟨s6, es6⟩
  step as ⟨l2, el2⟩
  have t2 := put 1 t1 (by rw [hxd]; show Check.Is4 g (P.fourth.ext c₃.y ρ₂ 0); rwa [Check.fourth_ext]) es6 el2
  step with Check.write_p t2.deref (by norm_num) as ⟨bw, hbw⟩
  step as ⟨s10, es10⟩
  have lbw : bw.val.length ≤ 128 := by rw [Check.length_of_pack hbw]; decide
  have e10 : bytes (alloc.vec.Vec.deref s10).val = f0 := by rw [Check.deref_val, es10, ← hf0]; simp
  have l10 : (alloc.vec.Vec.deref s10).val.length ≤ 64 := by rw [← bytes_length, e10]; exact hl0
  obtain ⟨en, een, hen⟩ := spec_imp_exists (Check.joined_spec (alloc.vec.Vec.deref bw) (alloc.vec.Vec.deref s10)
    (by simp only [Check.deref_val] at l10 ⊢; scalar_tac))
  simp only [een, bind_tc_ok]
  have hen' : bytes en.val = MoulinMajority.pack [(false, 16)] (ofP (flatten (nth ![x.x 0, x.y 0]))) ++ f0 := by
    rw [hen, bytes_append, Check.deref_val, hbw, e10]
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  cases hkp : keeps
  · rw [if_pos (by simp [show (show alloc.vec.Vec field.Kp from folded.z).val = [] from hn hkp])]
    exact (spec_ok _).2 (by rw [hen']; simp)
  · obtain ⟨hxk, hyk, hz⟩ := hk hkp
    replace hown := hown hkp
    have hzl : (show alloc.vec.Vec field.Kp from folded.z).val.length = 1 := hz.len
    rw [if_neg (by intro h; simp at h; rw [h] at hzl; simp at hzl)]
    step with starts_spec k1 (by omega) as ⟨a1, ea1⟩
    have ha12 : (a1.val[2]'(by simp [a1.property])).val = 16 * P.k1 + 32 := by
      have := congrArg (·[2]?) ea1; simpa [hk1] using this
    have hol : own.val.length = 32 + 16 * P.k1 + 16 * P.k2 := hown.len
    step as ⟨i, ei⟩
    have hi : i.val = 16 * P.k1 + 32 := by rw [ei]; exact ha12
    step as ⟨s12, es12⟩
    have hs12 : Check.Tab Check.IsP s12.val (16 * P.k2) fun j => M (16 * P.k1 + 32 + j) := by
      rw [es12, hi]
      refine ⟨by simp [hol]; omega, fun j hj => ?_⟩
      simp only [List.getElem_drop]
      exact hown.get (16 * P.k1 + 32 + j) (by simp at hj; omega)
    step with unmasked_spec hs hs12 (by omega) as ⟨h, hh⟩
    replace hh : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from h).val (2 * P.k2) fun m =>
        nth τ m + quad4 (fun j => M (16 * P.k1 + 32 + j)) m := by
      rw [show 2 * P.k2 = 16 * P.k2 / 8 by omega]
      refine hh.congr fun m hm => ?_
      rw [hτ m (by omega)]
    step as ⟨i1, ei1⟩
    step with Check.integers_as_points_spec i1 (by omega) as ⟨p2, hp2⟩
    rw [ei1, hk2] at hp2
    step with Check.weights_at_spec hr (points := alloc.vec.Vec.deref p2) hp2.deref as ⟨all, ha⟩
    set x' := P.fourth.folded c₃' (fun m => quad4 (fun j => M (16 * P.k1 + 32 + j)) m) τ ρ₂ with hx'd
    have u0 : Check.Tab Check.IsP (alloc.vec.Vec.with_capacity U64 24#usize).val 0 (flatten (nth ![x'.x 0, x'.y 0, x'.z])) :=
      by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.IsP) _
    have := u0.1
    step with Check.inner_spec hw.deref hxk.deref le_rfl as ⟨g0, hg0⟩
    step as ⟨s16, es16⟩
    step as ⟨m1, em1⟩
    have u1 := put 0 u0 (by rw [hx'd]; show Check.Is4 g0 (P.fourth.ext c₃'.x ρ₂ 0); rwa [Check.fourth_ext]) es16 em1
    have := u1.1
    step with Check.inner_spec hw.deref hyk.deref le_rfl as ⟨g1, hg1⟩
    step as ⟨s19, es19⟩
    have hl19 : m1.val.length + s19.val.length ≤ Usize.max := by
      rw [es19, Array.val_to_slice, u1.1]; simp; scalar_tac
    step with Check.secret_extend m1 s19 hl19 as ⟨m2, em2⟩
    have u2 := put 1 u1 (by rw [hx'd]; show Check.Is4 g1 (P.fourth.ext c₃'.y ρ₂ 0); rwa [Check.fourth_ext]) es19 em2
    have := u2.1; have := hh.1; have := ha.1
    step with Check.vec_get all 0#usize ha (by simp) as ⟨a0, ha0⟩
    step with Check.vec_get h 0#usize hh (by simp; omega) as ⟨h0, hh0⟩
    step as ⟨f6, hf6⟩
    step with Check.vec_get all 1#usize ha (by simp; omega) as ⟨a1', ha1'⟩
    step with Check.vec_get folded.z 0#usize hz (by decide) as ⟨z0, hz0⟩
    step as ⟨s8, es8, _⟩
    have h8 := hh.of_slice es8 (P.k2 - 1) (by omega) (by scalar_tac)
    step with Check.less_spec hz0 h8 as ⟨f9, hf9⟩
    step as ⟨f10, hf10⟩
    step as ⟨f11, hf11⟩
    step as ⟨s9, es9, _⟩
    have h9 := ha.of_drop es9 (2 * P.k2 - 1) (by scalar_tac)
    step as ⟨s10', es10', _⟩
    have h10 := hh.of_drop es10' (2 * P.k2 - 1) (by scalar_tac)
    step with Check.inner_spec h9 h10 le_rfl as ⟨f12, hf12⟩
    step as ⟨f13, hf13⟩
    step as ⟨s11, es11⟩
    have hl11 : m2.val.length + s11.val.length ≤ Usize.max := by
      rw [es11, Array.val_to_slice, u2.1]; simp; scalar_tac
    step with Check.secret_extend m2 s11 hl11 as ⟨m3, em3⟩
    have u3 := put 2 u2 (by
      rw [hx'd]; show Check.Is4 f13 (P.fourth.folded c₃' _ τ ρ₂).z
      rw [Check.fourth_z P _ _ _ _ (by omega)]
      simpa [Nat.add_comm 1, Nat.add_comm 2] using hf13) es11 em3
    step with Check.write_p u3.deref (by norm_num) as ⟨bk, hbk⟩
    have lbk : bk.val.length ≤ 256 := by rw [Check.length_of_pack hbk]; decide
    have len' : en.val.length ≤ 256 := by rw [hen, List.length_append]; simp only [Check.deref_val] at l10 ⊢; omega
    obtain ⟨e1, ee1, he1⟩ := spec_imp_exists (Check.joined_spec (alloc.vec.Vec.deref en) (alloc.vec.Vec.deref bk)
      (by simp only [Check.deref_val]; scalar_tac))
    simp only [ee1, bind_tc_ok]
    step as ⟨s29, es29⟩
    have e29 : bytes (alloc.vec.Vec.deref s29).val = f1 := by rw [Check.deref_val, es29, ← hf1]; simp
    have l29 : (alloc.vec.Vec.deref s29).val.length ≤ 64 := by rw [← bytes_length, e29]; exact hl1
    have le1 : e1.val.length ≤ 512 := by rw [he1, List.length_append]; simp only [Check.deref_val]; omega
    obtain ⟨e2, ee2, he2⟩ := spec_imp_exists (Check.joined_spec (alloc.vec.Vec.deref e1) (alloc.vec.Vec.deref s29)
      (by simp only [Check.deref_val] at l29 ⊢; scalar_tac))
    simp only [ee2, bind_tc_ok]
    step as ⟨s32, es32⟩
    have e32 : bytes (alloc.vec.Vec.deref s32).val = f2 := by rw [Check.deref_val, es32, ← hf2]; simp
    have l32 : (alloc.vec.Vec.deref s32).val.length ≤ 64 := by rw [← bytes_length, e32]; exact hl2
    have le2 : e2.val.length ≤ 1024 := by rw [he2, List.length_append]; simp only [Check.deref_val] at l29 ⊢; omega
    refine spec_mono (Check.joined_spec (alloc.vec.Vec.deref e2) (alloc.vec.Vec.deref s32)
      (by simp only [Check.deref_val] at l32 ⊢; scalar_tac)) fun o ho => ?_
    rw [ho, bytes_append, Check.deref_val, he2, bytes_append, Check.deref_val, he1, bytes_append, Check.deref_val, hen',
      Check.deref_val, hbk, e29, e32]
    simp only [List.append_assoc, if_true]
    rfl
end Refine.MoulinMajorityFull.Packed
