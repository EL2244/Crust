import Complete.Spill
import Complete.Mean
import Orc.RunOut
/-! The chance that an attempt is accepted, over the challenge. -/
namespace MlDsa.Complete
open Skel Skel.Dist Orc Signer Signer.Spec Classical

theorem sum_wt (x : Nat → Nat) (l : List Nat) : (l.map fun n => wt (x n)).sum = l.length * w0 + (l.map fun n => ex (x n)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, wt] at ih ⊢; omega
theorem ball_short : (octets 256).Pr (fun b => decide ((ball b).2 < 256)) ≤ 1 / 2 ^ 400 := ball_short_le
attribute [local irreducible] ex wt chal ball ok below squares octets maskLaw passZ passR
theorem accept (hA : Attempt) (hL : Line) (hM : Margin) : Accept := fun A s t₀ hE hs ht => by
  obtain ⟨m, -, -, -, sl, tp⟩ := hM
  have z : 0 ≤ passZ := by unfold passZ; exact Rat.pow_nonneg (by decide +kernel)
  have r : 0 ≤ passR := by unfold passR; exact Rat.pow_nonneg (by decide +kernel)
  rw [sub_sub' _ spill] at m
  refine Rat.le_trans m (mean_ge (octets_mass _) z r (by decide +kernel) sl tp
    (V := fun b => (((List.range 1024).map fun n => ex (times (chal b) t₀ n).natAbs).sum : Nat))
    (fun _ => Rat.natCast_nonneg) (fun _ => E_nonneg _ fun _ => ind_nonneg _) (fun b c => ?_)
    (Rat.le_trans (mean_weights ht.1) (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 ht.2.1) (by decide +kernel)) (by decide +kernel))))
    (Rat.le_trans (pr_or ..) (Rat.le_trans (Rat.add_le_add_right.2 (spills_le ht)) (Rat.add_le_add_left.2 ball_short))))
  obtain ⟨c', c⟩ := Bool.or_eq_false_iff.1 c
  simp only [Nat.le_of_not_lt (of_decide_eq_false c), decide_true, Bool.true_and]
  refine Rat.le_trans (scale_le z r ?_) (hA A s t₀ _ hE hs (chal_ok b) fun n hn => Nat.le_of_not_lt fun x => of_decide_eq_false c' ⟨n, hn, x⟩)
  rw [sum_wt, List.length_range]
  exact hL _
end MlDsa.Complete
