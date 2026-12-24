-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.CountBad`.
import Moulin.Proof.Majority.Alg.Field
import MoulinHelped.Proof.Check.Num
import MoulinHelped.Adaptive.Static.Proof.Check.Roots
import MoulinHelped.Adaptive.Static.Proof.Soundness.Count
import MoulinHelped.Adaptive.Static.Proof.Soundness.RarePlan
open Common MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Check (Sums)
open scoped ENNReal
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {d : Transcript G}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem Stop.count_of_new {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) (P : Plan) (b : Bool) :
    P.count t b = if b then (P.kept + 8, P.keptModQ + 16) else (P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2, 16) := by
  cases t with
  | keygen _ => rfl
  | batch _ _ _ => rfl
  | reshare S k ρ' => simp only [Task.receivers] at hn; exact absurd hn ht.2.2.2.2.2.ne_empty
theorem Stop.points_high {P : Plan} {t : Task G} {j : Party G} {o : PartyState G} {b : Bool} {n : ℕ}
    (hn : (P.count t b).1 ≤ n) : (P.points t j o b n).1 = 0 := by
  unfold Plan.points
  split_ifs
  · simp [Plan.outputs, cut, not_lt.2 hn]
  · rfl
theorem Stop.points_highq {P : Plan} {t : Task G} {j : Party G} {o : PartyState G} {b : Bool} {n : ℕ}
    (hn : (P.count t b).2 ≤ n) : (P.points t j o b n).2 = 0 := by
  unfold Plan.points
  split_ifs
  · simp [Plan.outputs, cut, not_lt.2 hn]
  · rfl
theorem Stop.err_high {b : Bool} {j : Party G} {n : ℕ} (hn : ((ρ d.task).count d.task b).1 ≤ n) : (w.err ρ d b j n).1 = 0 := by
  have h0 : ∀ a, (w.points ρ d b a n).1 = 0 := fun a => Stop.points_high hn
  simp [World.err, MoulinMajority.through, Finset.sum_apply, smul_eq_mul, Prod.fst_sum, h0]
theorem Stop.err_highq {b : Bool} {j : Party G} {n : ℕ} (hn : ((ρ d.task).count d.task b).2 ≤ n) : (w.err ρ d b j n).2 = 0 := by
  have h0 : ∀ a, (w.points ρ d b a n).2 = 0 := fun a => Stop.points_highq hn
  simp [World.err, MoulinMajority.through, Finset.sum_apply, smul_eq_mul, Prod.snd_sum, h0]

theorem Stop.card_bad_zero (hF : (ρ d.task).Fits d.task) (ht : d.task.Ok) (hn : d.task.receivers = ∅) {y} (hy : (ρ d.task).trace d = some y) :
    #(w.badP ρ d y.2.1 y.2.2 0) ≤ 2 ^ 22 := by
  have hl := Stop.trace_len hF hy
  by_cases hfit : w.FitP ρ d
  · have e : w.badP ρ d y.2.1 y.2.2 0 = (ρ d.task).Bad0 (w.dealtP ρ d) y.2.1 := if_pos hfit
    calc #(w.badP ρ d y.2.1 y.2.2 0) = #((ρ d.task).Bad0 (w.dealtP ρ d) y.2.1) := congrArg Finset.card e
      _ ≤ y.2.1.length := (ρ d.task).card_bad0 hF.sized (w.dealtP ρ d) hl.2
      _ ≤ 2 ^ 22 := hl.1
  · have e : w.badP ρ d y.2.1 y.2.2 0 = w.rootsP ρ d := if_neg hfit
    simp only [World.FitP, not_forall] at hfit
    obtain ⟨b, j, hj, hc, n, hne⟩ := hfit
    have hc4 := Stop.count_of_new ht hn (ρ d.task) b
    have hN : n < ((ρ d.task).weighs d.task b).1 + 8 := by
      by_contra h
      refine hne (Stop.err_high ?_)
      cases b <;> simp only [Plan.weighs, hc4, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> omega
    have hW : ((ρ d.task).weighs d.task b).1 ≤ 2 ^ 22 := by
      have := hF.counts
      cases b <;> simp only [Plan.weighs, if_true, if_false, Bool.false_eq_true] <;> omega
    calc #(w.badP ρ d y.2.1 y.2.2 0) = #(w.rootsP ρ d) := congrArg Finset.card e
      _ ≤ #({r | (wide (fitSum ((ρ d.task).weighs d.task b) (r, 0) (w.err ρ d b j))).1 = 0} : Finset Kp) :=
          card_le_card fun r hr => by
            simp only [World.rootsP, mem_filter, mem_univ, true_and] at hr ⊢
            exact hr b j hj hc
      _ ≤ ((ρ d.task).weighs d.task b).1 := Stop.card_zeroP _ ((ρ d.task).weighs d.task b).2 0 _ hN hne
      _ ≤ 2 ^ 22 := hW
theorem Stop.card_badP (hF : (ρ d.task).Fits d.task) (ht : d.task.Ok) (hn : d.task.receivers = ∅) {y} (hy : (ρ d.task).trace d = some y)
    {v : ℕ} (hv : v < 3) : #(w.badP ρ d y.2.1 y.2.2 v) ≤ Stop.roots (ρ d.task) v := by
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · exact Stop.card_bad_zero hF ht hn hy
  · exact Plan.card_bad1 hF.sized ..
  · exact Plan.card_bad2 hF.sized ..
theorem Stop.card_badQ (hF : (ρ d.task).Fits d.task) (ht : d.task.Ok) (hn : d.task.receivers = ∅) :
    #(w.badQ ρ d) ≤ Stop.roots (ρ d.task) 3 := by
  simp only [World.badQ, Stop.roots]
  split_ifs with hfit
  · simp
  · simp only [World.FitQ, not_forall] at hfit
    obtain ⟨j, hj, hc, n, hne⟩ := hfit
    have hc4 := Stop.count_of_new ht hn (ρ d.task) true
    have hN : n < ((ρ d.task).weighs d.task true).2 + 16 := by
      by_contra h
      refine hne (Stop.err_highq ?_)
      rw [hc4]
      simp only [Plan.weighs, if_true] at h ⊢
      omega
    refine (card_le_card fun r hr => ?_).trans ((Stop.card_zeroQ ((ρ d.task).weighs d.task true).1 _ 0 _ hN hne).trans ?_)
    · simp only [World.rootsQ, mem_filter, mem_univ, true_and] at hr ⊢
      exact hr j hj hc
    · have := hF.counts
      simp only [Plan.weighs, if_true]
      omega
theorem Stop.figure {P : Plan} (hS : P.Sized) :
    (Stop.roots P 0 : ℝ≥0∞) / Fintype.card Kp + Stop.roots P 1 / Fintype.card Kp + Stop.roots P 2 / Fintype.card Kp +
      Stop.roots P 3 / Fintype.card Kq ≤ .ofReal (2 ^ (-329.2 : ℝ)) := by
  have c4 : (Fintype.card Kp : ℝ≥0∞) = (Moulin.P : ℝ≥0∞) ^ 8 := by
    rw [card_F4]; push_cast; rfl
  have c8 : (Fintype.card Kq : ℝ≥0∞) = (q : ℝ≥0∞) ^ 16 := by rw [card_F8]; push_cast; rfl
  rw [c4, c8]
  have := hS.2.2.2
  exact check_error le_rfl (by simp only [Stop.roots]; omega) le_rfl
end MoulinHelped.Adaptive
