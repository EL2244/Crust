import NistP.Kernel.For.ArmLift
import NistP.Cores.A64P384.Follow
import NistP.Arith.LanesPlan
/-! # A part without the cuts to 32 bits that nothing observes -/
namespace NistP.Cores.A64P384
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Lanes

theorem exact_lifted {F : Calls} {i : Nat} {f g : Fn} (e : Exact F i f)
    (h : (plain f && plain g && g.nIn == f.nIn && lift f (wholeWords f.nIn) (wholeWords f.outs.length) == some g) = true) : Exact F i g := fun x => by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have l := lift_eval h.2 F F x
  have n : f.outs.length = (f.eval F x).length := by simp [Fn.eval]
  rw [pick_whole, pick_whole, n, pad_length, ← h.1.2, eval_pad] at l
  exact ⟨(e x).1.trans l.symm, fun _ => pre_of_plain h.1.1.2 x, fun _ => (e x).2.2 (pre_of_plain h.1.1.1 x)⟩

end NistP.Cores.A64P384
