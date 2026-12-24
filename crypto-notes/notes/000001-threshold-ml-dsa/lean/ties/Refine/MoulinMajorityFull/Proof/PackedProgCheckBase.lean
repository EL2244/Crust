import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedCheckReady
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.ProgramVecWires
import Refine.MoulinMajorityFull.Proof.Slots
import MoulinMajority.Proof.Packed.Base
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open Refine.MoulinMajorityFull.Check (Is4 Is8)
variable {G : Setup} {t : MoulinMajority.Task G} {v : Dealt}
  {c c0 : packed.program.Packed}

def ownCount (t : MoulinMajority.Task G) : ℕ := 32 + 16 * (plan t).k1 + 16 * (plan t).k2

structure AfterTake (c c0 : packed.program.Packed) (t : MoulinMajority.Task G) : Prop where
  shape : c = { c0 with wide := c.wide, summed := c.summed }
  wide : ∀ m, Prog.Is c0.wide m → Prog.Is c.wide (m.take false 16).2
  summed : ∀ m, Prog.Is c0.summed m → Prog.Is c.summed (m.take true (ownCount t)).2
  claims : c.wide.claims = c0.wide.claims ∧ c.summed.claims = c0.summed.claims

structure AfterClose (c c0 : packed.program.Packed) (t : MoulinMajority.Task G) : Prop where
  shape : c = { c0 with wide := c.wide, summed := c.summed, closed := true }
  wide : ∀ m, Prog.Is c0.wide m → Prog.Is c.wide ((m.take false 16).2.take false (8 + rest t false)).2
  summed : ∀ m, Prog.Is c0.summed m → Prog.Is c.summed ((m.take true (ownCount t)).2.take true (8 + rest t true)).2
  claims : c.wide.claims = c0.wide.claims ∧ c.summed.claims = c0.summed.claims

def fitIn (t : MoulinMajority.Task G) (v : Dealt) (b : Bool) : Vals := fun k =>
  let F := (count t b).1; let g := givenCount t b
  (v b (if k < F - 8 then k else if k < F - 8 + g then F + (k - (F - 8)) else F - 8 + (k - (F - 8 + g))), 0)

theorem take_full {c : program.Program} {m : Prog} (h : Prog.Is c m) (k : program.Dealt) (n : Usize)
    (pre : m.PreTake (dealtKind k) n.val) :
    c.take k n ⦃ r => Prog.Is r.2 (m.take (dealtKind k) n.val).2 ∧ IsW r.2 r.1 (m.take (dealtKind k) n.val).1 ∧ Ext c r.2 ∧
      r.2 = { c with taken := r.2.taken } ⦄ := by
  unfold program.Program.take
  have hd := h.dealt
  have ht := h.taken
  have hw := h.wires
  have hr := h.room.1.1
  have ub := Prog.Vec.usize_big
  rw [Prog.Vec.getD_two _ _ _ (by omega), Prog.Vec.getD_two _ _ _ (by omega)] at hd ht
  simp only [Prog.one] at hw
  have e0 : (0#usize).val = 0 := rfl
  cases k
  · simp only [program.Dealt.index, bind_tc_ok, dealtKind, Prog.PreTake, ↓reduceIte] at pre ⊢
    step*
    all_goals (subst_vars; simp only [Std.Array.set_val_eq, e0, List.getElem_set_self] at *)
    · scalar_tac
    · scalar_tac
    · refine spec_bind (Prog.Vec.dealt_wv _ (by scalar_tac) (by scalar_tac)) fun w hw => ?_
      simp only [spec_ok]
      refine ⟨Prog.Vec.is_with_taken h _ _ ⟨?_, ?_⟩, ?_, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩, trivial⟩
      · rw [Prog.Vec.getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, i1_post, ht.1]
      · rw [Prog.Vec.getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, ht.2]
      · have e : (m.take false n.val).1 = wv w := by
          rw [hw.2]; simp only [Prog.take, Prog.first, Wv.run]; simp only [i6_post, i8_post, i5_post, i1_post, ht.1]; congr 1 <;> simp
        rw [e]; exact Prog.Vec.isW_run hw.1
  · have e1 : (1#usize = 0#usize) = False := by simp
    have e1' : (1#usize).val = 1 := rfl
    simp only [program.Dealt.index, bind_tc_ok, dealtKind, Prog.PreTake, e1, ↓reduceIte] at pre ⊢
    step*
    all_goals (subst_vars; simp only [Std.Array.set_val_eq, e1', List.getElem_set_self] at *)
    all_goals try scalar_tac
    refine spec_bind (Prog.Vec.dealt_wv _ (by scalar_tac) (by scalar_tac)) fun w hw => ?_
    simp only [spec_ok]
    refine ⟨Prog.Vec.is_with_taken h _ _ ⟨?_, ?_⟩, ?_, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩, trivial⟩
    · rw [Prog.Vec.getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, ht.1]
    · rw [Prog.Vec.getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, i1_post, ht.2]
    · have e : (m.take true n.val).1 = wv w := by
        rw [hw.2]; simp only [Prog.take, Prog.first, Wv.run, ↓reduceIte]
        simp only [i6_post, i8_post, i5_post, i1_post, ht.2, hd.1]; congr 1 <;> omega
      rw [e]; exact Prog.Vec.isW_run hw.1
end Refine.MoulinMajorityFull.Packed
