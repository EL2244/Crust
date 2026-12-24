import Model.Sign.Exp
import Model.Sign.Reject
import Model.Sign.Tilt
namespace Sig.RealForm
open Lean.Grind Sig.Real Sig.Accept
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

theorem isExp_exp : Noise.IsExp exp := ⟨exp_add, add_one_le_exp⟩

theorem isExpUnit_exp : Noise.IsExpUnit (exp (-Noise.xU)) :=
  have h := exp_neg_bounds (x := Noise.xU) (by unfold Noise.xU; grind) (by unfold Noise.xU; grind)
  ⟨h.1, h.2⟩

theorem ofRat_sumTo (n : Nat) (f : Nat → Rat) : ofRat (sumTo n f) = sumTo n (fun i => ofRat (f i)) := by
  induction n with
  | zero => rw [sumTo_zero, sumTo_zero]; rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, ofRat_add, ih]

theorem ofRat_avg (N : Nat) (f : Nat → Rat) : ofRat (Noise.avg N f) = Noise.avg N (fun i => ofRat (f i)) := by
  unfold Noise.avg; rw [ofRat_div, ofRat_sumTo]; rfl

theorem ofRat_avgVec (N m : Nat) : ∀ F : (Nat → Nat) → Rat,
    ofRat (Noise.avgVec N m F) = Noise.avgVec N m (fun U => ofRat (F U)) := by
  induction m with
  | zero => intro F; rfl
  | succ m ih =>
    intro F
    show ofRat (Noise.avg N _) = Noise.avg N _
    rw [ofRat_avg]
    exact Noise.avg_congr (fun u _ => ih _)

theorem ofRat_expE (G : Nat → Rat) : ofRat (Noise.expE G) = Noise.expE (fun e => ofRat (G e)) := by
  unfold Noise.expE
  rw [ofRat_avgVec]
  exact Noise.avgVec_congr 12 (fun U _ => ofRat_avgVec _ _ _)

theorem ofRat_iv (p : Prop) [Decidable p] : ofRat (iv p) = iv p := by unfold iv; split <;> rfl

theorem ofRat_accP (p : ParamSet) (n v : Int) : ofRat (Noise.accP p n v) = Noise.accP p n v := by
  unfold Noise.accP; rw [ofRat_expE]; simp only [ofRat_iv]

theorem theta_eq (g : Nat → Int) (c : NP Int) (x s : Nat → NP Int) :
    ofRat (theta g c x s) = ((sixSigmaTheta g c x s : Int) : ℝ) / (6 * 472433829120) := by
  have h := congrArg ofRat (six_sigma_theta g c x s)
  rw [ofRat_mul, ofRat_mul, ofRat_intCast] at h
  rw [← h]
  show ofRat (theta g c x s) = (6 : ℝ) * 472433829120 * ofRat (theta g c x s) / (6 * 472433829120)
  grind

end Sig.RealForm
