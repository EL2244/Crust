import MoulinMajority.Sealed.Adaptive.Late.Proof.TopEnds
import MoulinMajority.Sealed.Adaptive.Late.Proof.TopSum
import MoulinMajority.Adaptive.Proof.TopSim
/-! # From the steps to the simulation, with late names -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} (g : Oracles)

theorem one_set (h : AllLate) (fit : G.Fit) {C : Finset (Party G)} (b : G.Bears C) (A : Prog (Act G) Act.Reply Win) :
    realOnLate g C A ≤ .ofReal (samplerFactor G) * simOn g (lateOf (simHost g C)) (·.toFinset = C) A := by
  let _ := Bad.of C
  have ok := ok_at fit b
  obtain ⟨B, down, up⟩ := h.wraps G g C A fit b
  have back (k : ℕ) : freeWorthLate g 0 B ≤ freeWorthLate g k B := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (h.hands G g B k ok)
  refine (down.trans (h.redraws G g B ok)).trans ((h.wides G g B ok).trans ((mul_le_mul_right ((h.sums G g B ok).trans
    (mul_le_mul_right ((h.links G g B ok).trans ((back _).trans (up.trans (h.ahead G g C A fit b)))) _)) _).trans_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl
theorem real_parts (A : Prog (Act G) Act.Reply Win) : val (lateOf (realHost g)) (fun o z => realPay g o z.1) A (.init, ()) ≤
    val (flagged (lateOf (realHost g))) (fun _ z => if z.2 = true ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) +
      val (flagged (lateOf (realHost g))) (fun _ z => if z.2 = false ∧ z.1.1.Split ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) +
      ∑ C with G.Bears C, realOnLate g C A := by
  unfold realOnLate
  rw [val_flagged _ _ _ _ false, ← val_sum, ← val_add, ← val_add]
  refine val_le_on (·.1.1.Orderly) (flagged_keeps (late_orderly (real_orderly g))) (fun o z hz => ?_) _ _ orderly_init
  by_cases cap : z.1.1.Capped
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    unfold realPay Stand.wins
    rw [if_neg fun c => cap c.1, fixed_pure, PMF.pure_apply, if_neg (by decide)]
  have one : realPay g o z.1.1 ≤ 1 := PMF.coe_le_one _ _
  cases hb : z.2
  swap
  · rw [if_pos ⟨rfl, cap⟩]; exact one.trans (le_self_add.trans le_self_add)
  by_cases sp : z.1.1.Split
  · rw [if_pos (show false = false ∧ _ from ⟨rfl, sp, cap⟩)]; exact one.trans (le_add_self.trans le_self_add)
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (single_le_sum (f := fun C => if false = false ∧ ¬ z.1.1.Split ∧ z.1.1.fallen = C then realPay g o z.1.1 else 0)
    (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ _, hz.2⟩))
  rw [if_pos ⟨rfl, sp, rfl⟩]
theorem simulated_of (h : AllLate) : Simulated := by
  intro G A fit
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := (G.maxRuns : ℝ≥0∞) * G.sets * .ofReal (2 ^ (-329.2 : ℝ)) + G.maxRuns * G.sets ^ 2 / 2 ^ 690 with hd
  have fix (g : Oracles) : fixed g ((gameFallsLate (Stand.wins true)).play A) true ≤
      ENNReal.ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorFallsLate G).run A)) true +
        fixed g (pure false : X Bool) true + d := by
    refine (endsLate G g A).1.trans_le ((real_parts g (A ())).trans ?_)
    rw [fixed_pure, PMF.pure_apply, if_neg (by decide), add_zero]
    refine le_trans (add_le_add (add_le_add (h.checks G Win g _ fit) (h.splits G Win g _ fit)) ?_) (add_comm ..).le
    refine (sum_le_sum fun C hC => one_set g h fit (mem_filter.1 hC).2 _).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_right ((told_sum g _ h.more fit).trans_eq (endsLate G g A).2.symm) _
  have l := lazy_le Ora.law _ _ _ _ d fix
  rw [chance_eq, chance_eq]
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have lf : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by finiteness, ENNReal.div_ne_top (by finiteness) (by positivity)⟩
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := samplerFactor G)) (PMF.apply_ne_top (lazy Ora.law
    ((idealGame G.caps).play ((simulatorFallsLate G).run A)) fun _ => none) true)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, dt⟩) l
  rw [ENNReal.toReal_add m dt, ENNReal.toReal_mul, ENNReal.toReal_ofReal r0] at this
  refine this.trans ?_
  rw [add_comm]
  exact add_le_add (fall_terms fit) le_rfl
end MoulinMajority.Adaptive.Late
