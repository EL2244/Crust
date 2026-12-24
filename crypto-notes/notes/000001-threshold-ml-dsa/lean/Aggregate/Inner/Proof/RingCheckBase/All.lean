import Aggregate.Inner.Proof.RingCheckBase.A
import Aggregate.Inner.Proof.RingCheckBase.BLive
import Aggregate.Inner.Proof.RingCheckBase.Link
open Aggregate.Iop.Inner.FrontProof

namespace Aggregate.Iop.Inner

theorem front_live : FrontLiveStmt := by
  intro K E _ _ _ _ _ _ _ β p l lr0 m1 s g δ a hok h6 h1 h2 hg hb hc h0 hδ
  refine ⟨front_a_live β hok hb hc h0 hδ, front_b_live β p l lr0 m1 s g δ a hok h6 h1 h2 hg h0 hδ,
    link_one_live β (by omega) h0 ((hδ p.gW (by simp)).trans_le ?_)⟩
  unfold pass
  rw [div_le_one (by positivity)]
  have h : eighths (p.gW / 64) ≤ 2 ^ (p.gW % 64 + 8) :=
    (OpFrame.eighths_le _).trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_left 8 _))
  exact_mod_cast h

theorem front_all : FrontAStmt ∧ FrontBStmt ∧ LinkOneStmt ∧ LinkWeightStmt ∧ FrontLiveStmt :=
  ⟨front_a, front_b, link_one, link_weight, front_live⟩

end Aggregate.Iop.Inner
