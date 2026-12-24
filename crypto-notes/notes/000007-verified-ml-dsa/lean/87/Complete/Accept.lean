import Complete.Ball
import Complete.Mean
import Orc.RunOut
/-! The chance that an attempt is accepted, over the challenge. -/
namespace MlDsa.Complete
open Skel Skel.Dist Orc Signer Signer.Spec

theorem sum_wt (x : Nat → Nat) (l : List Nat) : (l.map fun n => wt (x n)).sum = l.length * w0 + (l.map fun n => ex (x n)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, wt] at ih ⊢; omega
theorem ball_short : (octets 384).Pr (fun b => decide ((ball b).2 < 256)) ≤ 1 / 2 ^ 400 := Rat.le_trans ball_short_le (by decide +kernel)
attribute [local irreducible] ex wt chal ball ok below squares octets maskLaw passZ passR
theorem times_range {t₀ : Nat → Int} (h : Small t₀) (b : Bytes) (n : Nat) (hn : n < 2048) : (times (chal b) t₀ n).natAbs ≤ xmax := by
  obtain ⟨m, hm, hc⟩ := chal_ok b
  have k := Sig.challenge_mul_abs_le (b := 4096) (s := Problems.polys t₀ (n / 256)) hc (fun j hj => by
    have := h.1 (256 * (n / 256) + j) (by omega)
    rw [Problems.polys, Sig.NP.coeff_ofCoeffs _ hj]; omega) (n % 256)
  have := times_le (chal b) t₀ n
  unfold xmax; omega
theorem accept (hA : Attempt) (hL : Line) (hM : Margin) : Accept := fun A s t₀ hE hs ht => by
  obtain ⟨m, -, -, -, sl, tp⟩ := hM
  have z : 0 ≤ passZ := by unfold passZ; exact Rat.pow_nonneg (by decide +kernel)
  have r : 0 ≤ passR := by unfold passR; exact Rat.pow_nonneg (by decide +kernel)
  refine Rat.le_trans m (mean_ge (octets_mass _) z r (by decide +kernel) sl tp
    (V := fun b => (((List.range 2048).map fun n => ex (times (chal b) t₀ n).natAbs).sum : Nat))
    (fun _ => Rat.natCast_nonneg) (fun _ => E_nonneg _ fun _ => ind_nonneg _) (fun b c => ?_)
    (Rat.le_trans (mean_weights ht.1) (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 ht.2) (by decide +kernel)) (by decide +kernel))))
    ball_short)
  simp only [Nat.le_of_not_lt (of_decide_eq_false c), decide_true, Bool.true_and]
  refine Rat.le_trans (scale_le z r ?_) (hA A s t₀ _ hE hs (chal_ok b) (times_range ht b))
  rw [sum_wt, List.length_range]
  exact hL _
end MlDsa.Complete
