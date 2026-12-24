import NistP.Cores.A64P384.Lifted
import NistP.Kernel.For.ArmLift
/-! # A part without the cuts to 32 bits that nothing observes -/
namespace NistP.Routines.A64
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Lanes NistP.Cores.A64P384

theorem exact_lifts {F : Calls} {i : Nat} {f g : Fn} (e : Exact F i f)
    (h : (plain f && plain g && g.nIn == f.nIn && Tab.lifts f (wholeWords f.nIn) (wholeWords f.outs.length) g) = true) : Exact F i g := fun x => by
  simp only [Bool.and_eq_true, beq_iff_eq, Tab.lifts] at h
  obtain ⟨_, k⟩ := foundOk_elim h.2
  rw [beq_iff_eq, Tab.liftBy_eq] at k
  have l := liftFor_eval (F := F) (G := F) k (fun _ _ _ _ _ e => nomatch e) x
  have n : f.outs.length = (f.eval F x).length := by simp [Fn.eval]
  rw [pick_whole, pick_whole, n, pad_length, ← h.1.2, eval_pad] at l
  exact ⟨(e x).1.trans l.symm, fun _ => pre_of_plain h.1.1.2 x, fun _ => (e x).2.2 (pre_of_plain h.1.1.1 x)⟩

end NistP.Routines.A64
