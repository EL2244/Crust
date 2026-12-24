import Quantum.Phases.Proof.Points
import Quantum.Weak.Witness.Parts
/-! # The bound by the control bit is met with equality, and needs hosts that agree -/
noncomputable section
namespace Quantum.Phases.Witness
open Classical Common Matrix Reset Puncture Puncture.Witness Weak.Witness
open Textbook (M pr pr_nonneg Alg)
open Textbook.Witness (spot)
open scoped ENNReal

/-- One query on eight points, one of them marked for the second host. The premises of Bit hold, the bit reads |0> - |1>
with chance 1/8, and the points of the event lie 2 sqrt (1/8) apart. So the factor 2 cannot be lowered. -/
def Tight : Prop := let L := game spot false Bool; let h : Host L := (game spot true Bool).host
  let V (v : Verdict (Fin 8 × Bool)) := ∃ b, v = .done b ∧ b.2 = true
  Fits L .closed probe (fun _ => true) (fun _ => true) (fun _ => true) 0 1 1 0 ∧
  Law.Pointwise (fun _ => true) (Sum.elim (fun _ : Empty => true) fun _ => true) 0 h ∧ (∀ s x, ¬ isMark s x → h x s = L.host x s) ∧
  chance L .closed () (dualRun L probe h isMark) (· = true) = 1 / 8 ∧
  ‖Weak.point L .closed () probe isMark none' 1 V - Weak.point (withHost L h) .closed () probe isMark none' 1 V‖ = 2 * √(1 / 8)
/-- One classical call. -/
def caller : Alg Unit (Fin 8) Bool Bool := ⟨Wit.one 1, Wit.first 1, fun _ => .ask 0 .ret⟩
/-- A control. If a classical call on which the hosts differ does not read the bit, the bit never reads |0> - |1>, and the
chances of the event are 0 and 1/8. -/
def Needed : Prop := let L := game spot false Bool; let h : Host L := (game spot true Bool).host
  let V (v : Verdict (Fin 8 × Bool)) := ∃ b, v = .done b ∧ b.2 = true
  Fits L .closed caller (fun _ => true) (fun _ => true) (fun _ => true) 0 0 0 1 ∧
  chance L .closed () (dualRun L caller h none') (· = true) = 0 ∧
  Weak.outcome L .closed () caller none' none' 1 V = 0 ∧ Weak.outcome (withHost L h) .closed () caller none' none' 1 V = 1 / 8
def Claim : Prop := Tight ∧ Needed

theorem tight : Tight := by
  unfold Tight
  intro L h V
  refine ⟨(sits false).fits, (sits true).pointwise, fun s x hx => congrArg (fun v => Prog.ret (v, s)) (spot.agree s x hx), ?_, ?_⟩
  · refine (over_eq _ _ (.ofReal (1 / 8)) fun g e => ?_).trans (ENNReal.toReal_ofReal (by norm_num))
    refine (at_dual (sits false) (sits true).pointwise isMark _ g e).trans ((tsum_congr fun r => congrArg _ ?_).trans (psum_const _ _))
    refine (dual_gap (S := probe.S) _ _ _ _ _ _ _ _ _).trans ?_
    obtain ⟨⟨_, w : Fin 8⟩, e'⟩ := r
    have v (b : Bool) : adds (S := Hiding.Wit.regs 8) (sure .closed g) (game spot b Bool).host Hiding.Wit.single w e' =
        fun x => if spot.F b w x then 1 else 0 := funext fun x => sure_of _ rfl
    have m : ∑ x, ((if spot.F false w x then -Hiding.Wit.flat 8 x else Hiding.Wit.flat 8 x) -
        if spot.F true w x then -Hiding.Wit.flat 8 x else Hiding.Wit.flat 8 x) ^ 2 = 1 / 2 := by
      have : (√8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      rw [Finset.sum_eq_single w (fun x _ hx => by simp [spot, hx]) (by simp)]
      simp [Hiding.Wit.flat, spot]; field_simp; linarith
    simp only [probe, Hiding.Wit.probe, Hiding.Wit.last, gap]
    rw [M_sub_ops (Hiding.Wit.test_keeps Hiding.Wit.mass_flat)]
    erw [v false, v true, Hiding.Wit.shift_vec, Hiding.Wit.shift_vec, Hiding.Wit.vec_sub, M, Hiding.Wit.mass_vec, m,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · have u (b : Bool) := Weak.unit_point (i := ()) (sits b).fits isMark none' (fun _ _ u => u.elim) (V := V) (by simp [V])
    have a : (Weak.point L .closed () probe isMark none' 1 V).re = 0 := (congrArg Real.sqrt hosts.1).trans Real.sqrt_zero
    have a' : (Weak.point (withHost L h) .closed () probe isMark none' 1 V).re ^ 2 = 7 / 16 :=
      (congrArg (√· ^ 2) hosts.2.1).trans (Real.sq_sqrt (by norm_num))
    have b : (Weak.point L .closed () probe isMark none' 1 V).im = 1 :=
      (pow_eq_one_iff_of_nonneg (a := (Weak.point L .closed () probe isMark none' 1 V).im) (Real.sqrt_nonneg _) two_ne_zero).1
        (by have := u false; rw [a] at this; linarith)
    have b' : (Weak.point (withHost L h) .closed () probe isMark none' 1 V).im = 3 / 4 :=
      (pow_left_inj₀ (a := (Weak.point (withHost L h) .closed () probe isMark none' 1 V).im) (Real.sqrt_nonneg _) (by norm_num)
        two_ne_zero).1 (by have : _ + (Weak.point (withHost L h) .closed () probe isMark none' 1 V).im ^ 2 = 1 := a' ▸ u true; linarith)
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, a, b, b', mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
theorem needed : Needed := by
  unfold Needed
  intro L h V
  have one : mass (Wit.first 1) = 1 := Wit.mass_first (by norm_num)
  have fit (b : Bool) : Sits (game spot b Bool) .closed caller (fun _ => true) (fun _ => true) (fun _ => true) 0 0 0 1 :=
    ⟨⟨one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, (sits b).pointwise, fun x => x.elim⟩
  refine ⟨(fit false).fits, ?_, ?_, ?_⟩
  · refine (over_eq _ _ 0 fun g e => ?_).trans ENNReal.toReal_zero
    refine (at_dual (fit false) (sits true).pointwise none' _ g e).trans ((tsum_congr fun r => congrArg _ ?_).trans (psum_const _ _))
    refine (dual_gap (S := caller.S) _ _ _ _ _ _ _ _ _).trans ?_
    simp [caller, gap, M, mass]
  · refine (tested_eq (fit false) spot.ω (fun u => ((), u)) rfl _ none' zero_le_one le_rfl V (fun _ => 0) fun g w e => ?_).trans
      (by rw [avg_const]; simp)
    simp [caller, Weak.weak, Puncture.game, fm_ret, Textbook.ind, V, spot]
    exact fun x u => by cases u
  · refine (tested_eq (fit true) spot.ω (fun u => ((), u)) rfl _ none' zero_le_one le_rfl V (Textbook.ind (· = (0 : Fin 8))) fun g w e => ?_).trans ?_
    · simp [caller, Weak.weak, Puncture.game, fm_ret, Textbook.ind, V, spot, M, one]
      exact if_congr ⟨fun ⟨_, u⟩ => Eq.symm (by simpa using (Prod.ext_iff.1 u).2), fun u => ⟨w, by simp [u]⟩⟩ rfl rfl
    · exact (Textbook.pr_eq _ _).symm.trans ((Textbook.Witness.pr_point (0 : Fin 8)).trans (by norm_num))
theorem witnesses : Claim := ⟨tight, needed⟩
end Quantum.Phases.Witness
