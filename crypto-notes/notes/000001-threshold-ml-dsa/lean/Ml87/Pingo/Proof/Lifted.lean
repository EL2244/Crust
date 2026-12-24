import Ml87.Pingo.Proof.Ramp
import Ml87.Pingo.Proof.Lift.Main
/-! # The lift (`Lift.Lifts`) on a ramp, and part (b) -/
set_option exponentiation.threshold 400
noncomputable section
namespace Ml87.Pingo.Proof
open Classical Finset Common _root_.Pingo Coin Pingo.Ramp Game.Ramp Hidden Pingo.Ramp.Proof
open JointTest hiding Ends
open scoped ENNReal
variable {ρ : Row} {K : Pingo.Ramp} {U : Finset (Fin ρ.N)}

theorem fraction_eq : Lift.fraction = frac := funext fun _ => by simp only [Lift.fraction, frac]; norm_num
theorem whole_eq : Lift.whole = int := funext fun _ => by simp only [Lift.whole, int]; norm_num
theorem hidden_eq {W : World} (G : Reader K ρ W.Q W.R) (o : K.Draw ρ) : indep₂ ((posterior U G).hidden o).1 ((posterior U G).hidden o).2 =
    around (√(K.onRow ρ spread).1, √(K.onRow ρ spread).2) (centre U o) := by
  have dev (x : ℝ) : 2 ^ 10 * (x / 2 ^ 10) = x := mul_div_cancel₀ _ (by norm_num)
  simp only [posterior, deviations, dev]; rfl
theorem real_eq {W : World} (G : Reader K ρ W.Q W.R) : (posterior U G).real = W.Pr (W.matrix >>= fun a => sample ((K.draw ρ).map (opened U)) >>= fun o =>
    sample (around (√(K.onRow ρ spread).1, √(K.onRow ρ spread).2) (centre U o)) >>= fun z =>
      G.before a.2 >>= fun x => G.after x o (frac (z + G.shift x o)) (image a.2 (int (z + G.shift x o)))) := by
  rw [← fraction_eq, ← whole_eq]
  refine congrArg W.Pr (bind_congr fun a => bind_congr fun o => ?_)
  refine (congrArg (sample · >>= _) (hidden_eq G o)).trans ?_
  exact bind_congr fun z => (LawfulMonad.bind_assoc _ _ _).trans (bind_congr fun x => LawfulMonad.pure_bind _ _)
/-- The game against `posterior`, which has a Gaussian in place of the hidden sum. -/
theorem play_le {W : World} (G : Reader K ρ W.Q W.R) (size : Shaped ρ) (keep : K.Keeps ρ) (hU : #U = ρ.f) (hW : W.matrix = sample (unif _)) :
    W.Pr (G.play U) ≤ Real.exp (2⁻¹ ^ 300) * (posterior U G).real := by
  have e1 : W.env.law (G.play U) True = mean (unif Mat) fun A => mean (first W.env G A) fun r => mean (K.draw ρ) fun d =>
      last W.env G A 0 r (opened U d) (Game.Ramp.hidden U d) := by
    simp only [last, zero_add]
    exact (law_sample ..).trans (congrArg _ (funext fun A => (law_first W.env G A _).trans (congrArg _ (funext fun _ => val_sample ..))))
  have e2 : ENNReal.ofReal (posterior U G).real = mean (unif Mat) fun A => mean (first W.env G A) fun r => mean (K.draw ρ) fun d =>
      mean (around (√(K.onRow ρ spread).1, √(K.onRow ρ spread).2) (centre U (opened U d))) (last W.env G A 0 r (opened U d)) := by
    rw [real_eq, hW]
    refine (W.env.ofReal_pr _).trans ?_
    simp only [law_sample, law_first, mean_unif_prod, mean_const, mean_map, mean_comm (first W.env G _), last, zero_add]
  have main : W.env.law (G.play U) True ≤ .ofReal (Real.exp (2⁻¹ ^ 300)) * .ofReal (posterior U G).real := by
    rw [e1, e2, ← mean_mul]; refine mean_mono _ fun A _ => ?_
    rw [← mean_mul]; exact mean_mono _ fun r _ => (Hidden.law size keep hU (last W.env G A 0 r)).1
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (show 0 ≤ (posterior U G).real from W.env.pr_nonneg _)]
theorem lifted : Lifted := by
  intro ρ K U W G ϱ β size keep hU hW a p1 p2 l1 l2 u1 u2 hβ
  have l := (Lift.Proof.lifts W (posterior U G) a ϱ (·.centre U) 0 β p1 p2 l1 l2 u1 u2 hβ
    fun y => ⟨fun j => .of_eq rfl (by simp), fun j => .of_eq rfl (by simp)⟩).2
  rw [mul_zero, Real.exp_zero, one_mul] at l
  rw [mul_assoc]
  exact (play_le G size keep hU hW).trans (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le)

theorem solver_eq (B : K.Draw ρ × Pair → KeyOnly.Public → Common.P (Bytes × Sig)) :
    Ladder.onUniform World.rom ((posterior (W := .rom) U (dealer (accepting B))).solver (deviations K ρ) (·.centre U)) =
      Common.Pr (do let x ← sample (unif (Rho × Mat)); let o ← sample (shownAt K U); accepting B o x (← sample (unif _))) := by
  refine (World.rom_pr _).trans <| congrArg ENNReal.toReal ((Hidden.swap _).trans (Eq.trans (mean_congr _ fun A _ => ?_) (Hidden.swap _).symm))
  refine Eq.trans ?_ (mean_const (unif Rho) _)
  refine mean_congr _ fun s _ => ?_
  simp only [shownAt, chance_sample, mean_bind', mean_pure']
  let g (d : K.Draw ρ) := Ladder.gaussAt (2 ^ 10 * (deviations K ρ).1) (2 ^ 10 * (deviations K ρ).2) ((d.opened U).centre U)
  let F (r : Rho) (d : K.Draw ρ) (z : Pair) (t : Vec 8 Fq) := chance (accepting B (d.opened U, frac (z + (d.opened U).total)) (r, A) t)
  have left : ∀ t, chance ((posterior (W := .rom) U (dealer (accepting B))).solver (deviations K ρ) (·.centre U) (s, A) t) =
      mean (K.draw ρ) fun d => mean (unif Rho) fun r => mean (g d) fun z => F r d z t := fun t =>
    (chance_sample ..).trans ((mean_map (K.draw ρ) (fun d => d.opened U) _).trans (mean_congr _ fun d _ =>
      (chance_sample (unif Rho) _).trans (mean_congr _ fun r _ => chance_sample (g d) _)))
  refine (chance_sample ..).trans ((mean_congr _ fun t _ => left t).trans ?_)
  simp only [mean_comm (unif (Vec 8 Fq))]
  rw [mean_comm]
  exact mean_congr _ fun r _ => mean_congr _ fun d _ => mean_congr _ fun z _ => (chance_sample ..).symm

theorem solver_le (B : K.Draw ρ × Pair → KeyOnly.Public → Common.P (Bytes × Sig)) :
    Ladder.onUniform World.rom ((posterior (W := .rom) U (dealer (accepting B))).solver (deviations K ρ) (·.centre U)) ≤
      World.rom.stmsis87 (solving (shownAt K U) B) := (solver_eq B).trans_le (uniform_le _ B)

theorem onLift_of (core : Core) : OnLift := by
  intro _ ρ b ϱ shape C U β row hC hU hβ K
  obtain ⟨-, -, shaped, -, -, -, s1, s2⟩ := ramp_checks _ row
  obtain ⟨-, -, -, a4, -, a6, a7⟩ := side s1 (few_pieces shaped.2.2)
  obtain ⟨-, -, -, b4, -, b6, b7⟩ := side s2 (few_pieces shaped.2.2)
  have keep := (rampRows'.2 _ row).2.2.2.1.1
  refine ⟨(Lift.Proof.lifts .rom (posterior (K := K) U (dealer fun _ _ _ => pure False)) (deviations K ρ) (ϱ.1, ϱ.2) (·.centre U) 0 β a6 b6 a4.1 b4.1 a7 b7 hβ
    fun y => ⟨fun j => .of_eq rfl (by simp), fun j => .of_eq rfl (by simp)⟩).1, ramp_ends core row hC hU fun B => ?_⟩
  have l := lifted ρ K U .rom (dealer (accepting B)) (ϱ.1, ϱ.2) β shaped keep hU rfl a6 b6 a4.1 b4.1 a7 b7 hβ
  refine (play_dealer shape shaped keep (accepting B)).trans_le (l.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_
    (add_le_add_right ((solver_eq B).trans_le (uniform_le _ B)) _) (by rw [sub_nonneg, div_le_one (by linarith)]; exact hβ.le)) (by positivity)))
  have x0 := (Env.pr_nonneg ..).trans_eq (Lift.Proof.right_side (W := .rom) (posterior U (dealer (accepting B))) (deviations K ρ) (·.centre U)).symm
  have : (0 : ℝ) < 1 / 2 ^ 380 := by positivity
  linarith
end Ml87.Pingo.Proof
