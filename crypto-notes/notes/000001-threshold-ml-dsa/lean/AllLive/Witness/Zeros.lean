import AllLive.Witness.Won
import AllLive.Proof.Facts.Pack
import Rime.Witness.Game.Steer
import Rime.Witness.Live.SignBase
/-! # Values at zero -/
noncomputable section
namespace AllLive.Witness
open Classical Common Function
open Rime.Live (samp_of fine fine_ball times_eq fine_energy)
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_call ev_sample ev_mem mem_unif)
open Finset hiding image
open Rime (Strings gaussianSample)
open Rime.Lemmas.Sampler (ladder)
set_option maxRecDepth 100000

abbrev row : Row := stock3of5
theorem nonce_zero : ∃ X, gaussianSample (32 * 96523268, 1) (96523268, 1) X = some 0 :=
  ⟨_, samp_of _ _ (ladder (32 * 96523268) 1) (ladder 96523268 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
theorem pad_zero : ∃ X, gaussianSample (2 ^ 31, 1) (1, 1) X = some 0 :=
  ⟨_, samp_of _ _ (ladder (2 ^ 31) 1) (ladder 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
theorem fine_filter : Filter (Common.sampleInBall fine) := by
  rw [fine, fine_ball, Filter, sum_filter, Fin.sum_univ_def, times_eq, fine_energy]; norm_num
theorem cells_zero : (Rime.cells 0 row.hid (row.opened 0)).w1 0 = 0 ∧ (Rime.cells 0 row.hid (row.opened 0)).o 0 = fun _ => 256 * ((5 : ℕ) : ℤ) :=
  Rime.Witness.cells_zero (t := 5) le_rfl _
theorem choose_zero {ρ : Row} (hh : ρ.hid ≤ 30000) {X : Rime.Cells} (e : X.o 0 = fun _ => 256 * ((5 : ℕ) : ℤ)) {c} (a : Filter c) :
    ρ.choose 0 X (fun _ => c) = some 0 := by
  have t : (fun p : Fin (6 * 256) => (Common.low (0 : Vec 6 Fq) p * 2 ^ 19 + q / 2) / q) = 0 := by
    funext p; simp [Common.low_form, modpm, q]
  have r : (ρ.hid * 24 / 10 * 2 ^ 19 / q : ℕ) ≤ 5000 := by unfold q; omega
  unfold Row.choose
  rw [List.filter_eq_self.2 fun _ _ => decide_eq_true a, t, List.finRange_succ]
  simp only [Rime.Live.Sign.scale_zero]
  generalize (ρ.hid * 24 / 10 * 2 ^ 19 / q : ℕ) = r2 at r
  refine Rime.Witness.least_first _ _ _ fun m _ => ?_
  simp only [Fin.zero_eta, e]
  refine le_trans (le_of_eq (sum_eq_zero fun p _ => ?_)) (sum_nonneg fun p _ => ?_)
  · have (d : ℤ) (hd : 15104 ≤ d) : max ((r2 : ℤ) - d) 0 = 0 := max_eq_right (by omega)
    norm_num [this]
  · split
    · positivity
    · exact Rime.Witness.score_pos (Int.natCast_nonneg _) (abs_nonneg _)
theorem shift_zero (c) : shift c 0 = 0 := by simp only [shift, Prod.fst_zero, Prod.snd_zero, Rime.Live.Sign.scale_zero]; rfl
theorem accept_zero (c) : row.accept 0 0 c (fun _ => 0) 0 = true := by
  have w : wt 0 0 = 0 := by simp [wt]
  simp only [Row.accept, Row.reached, shift_zero, w]
  decide +kernel
end AllLive.Witness
