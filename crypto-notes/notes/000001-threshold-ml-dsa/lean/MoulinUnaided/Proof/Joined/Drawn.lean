import MoulinUnaided.Proof.Joined.Top
import MoulinUnaided.Proof.Joined.Members
import MoulinUnaided.Engine.Main
import Common.Hops.Proof.LawPlay
/-! # The engine's theorem for the functionality with an explicit sampler -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs

theorem lazyT_eq {O α : Type} {V : O → Type} (ν : (z : O) → PMF (V z)) (p : Prog O V α) (T) : lazyT ν p T = lawWith (Env.random ν).answer p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask z k ih =>
    simp only [lazyT, lawWith, Env.random]
    cases T z <;> simp only [ih, PMF.pure_bind, PMF.bind_map, comp_def, Env.random]
section
variable {G : Engine.Setup} {F : Engine.Face G} {α : Type} (K : Engine.After F α) (h : (x : F.Q) → K.σ → Prog K.Z K.V (F.R x × K.σ))
  (e : ∀ x w, (h x w).Same (K.answer x w))
include e
/-- Answers with the same distribution give the same games. -/
theorem ideal_eq (B) : (Engine.After.ideal { K with answer := h }).chance B = K.ideal.chance B := by
  rw [Engine.After.ideal, Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1]
  exact congrArg (fun μ : PMF Bool => (μ true).toReal)
    ((Prog.Same.right _ fun y => (Prog.Same.serve_host _ e _).left _).lazy_eq K.ν fun _ => none)
theorem real_eq (ρ A) : (Engine.After.real { K with answer := h } ρ).chance A = (K.real ρ).chance A := by
  have a (x w) : (Engine.After.around { K with answer := h } x w).Same (K.around x w) := by cases x; exacts [e .., .refl _, .refl _]
  refine Hop.chance_congr (Prog.Same.lazy_eq ?_ K.ν fun _ => none)
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1]
  exact Prog.Same.right _ fun y => (Prog.Same.serve_host _ (fun x t => (Prog.Same.serve_host _ a _).map _) _).left _
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem draw_same (hG : Gives) (ok : Z.Ok C) {v a u out coins} (hc : Engine.Consistent layout coins a u out) (w) : (draw Q Z C R v a u out w).Same
    (sample (given Engine.prior (a.Agrees u)) >>= fun u' => (rest Q Z C R).enter v (Engine.honestPart (a.entry u' out)) w) := by
  by_cases h : Takes Q C w.1.shared.1.1 v.sid (taskOf v.key a.t)
  · have law : redrawn v a u out = (given Engine.prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out)) := by
      unfold redrawn; exact (hG Z C R v coins a u out 0 ok hc).symm
    rw [draw, if_pos h, law, ← bind_pure_comp]
    exact (Prog.Same.sample_bind ..).trans (Prog.Same.right _ fun u' => .of_eq (if_pos h).symm)
  · rw [draw, if_neg h]
    exact (Prog.Same.sample_const ..).symm.trans (Prog.Same.right _ fun u' => .of_eq (if_neg h).symm)
theorem draw_right (hG : Gives) (ok : Z.Ok C) : (draw Q Z C R).Right layout := fun v a u out coins w T _ hc => by
  have := draw_same (Q := Q) (v := v) hG ok hc w
  unfold Prog.Same at this
  simp only [lazyT_eq]
  exact this _ _ T
theorem drawn_same (hG : Gives) (ok : Z.Ok C) (x w) : ((drawn Q Z C R).answer x w).Same ((after Q Z C R).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  show Prog.Same ((draw Q Z C R).functionality layout (.inr (some v, .final a u out)) w)
    ((rest Q Z C R).functionality layout (.inr (some v, .final a u out)) w)
  simp only [Engine.Draw.functionality, Engine.Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG ok h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos trivial).symm)
  · exact .refl _
theorem total_mono {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : total Q n A x ≤ total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toScheme (hG : Gives) (hT : Translates) : ToScheme := fun Q Z C R n A ok => by
  have e := drawn_same (Q := Q) (R := R) hG ok
  have := engine_realizes_drawn _ _ _ (draw Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (draw_right hG ok)
  exact ((real_eq (after Q Z C R) _ e ..).symm.trans_le this).trans
    (total_mono ((ideal_eq (after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)))
theorem toSigner (hS : ToScheme) (hO : Online) : ToSigner := fun Q Z C R n A ok hn =>
  (hS Q Z C R n A ok).trans (total_mono (hO Q C (reduce Q n A) hn))
theorem small : Small := fun n hn m hm x hx => by
  obtain ⟨-, f, -⟩ := Engine.numbers n (hn.trans (by norm_num))
  have n' : (n : ℝ) ≤ 2 ^ 62 + 2 ^ 55 := by exact_mod_cast hn
  have m' : (m : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hm
  have r : (2 : ℝ) ^ (-0.7 : ℝ) ≤ 0.62 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-0.7 * (10 : ℕ) : ℝ) = (-7 : ℤ) by norm_num, Real.rpow_intCast]; norm_num)
  have a : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 0.62 / 2 ^ 130 := by
    rw [show (-130.7 : ℝ) = -0.7 - (130 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
  have b : (2 : ℝ) ^ (-135 : ℝ) = 1 / 2 ^ 135 := by rw [show (-135 : ℝ) = (-135 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
  have c : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have d : Engine.factor n * (n * 2 ^ (-135 : ℝ) + x) ≤ 1.0003 * ((2 ^ 62 + 2 ^ 55) * (1 / 2 ^ 135) + 1 / 2 ^ 71) :=
    (mul_le_mul_of_nonneg_left (by rw [b]; gcongr) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right f (by positivity))
  have s : Engine.soundnessError n ≤ 1 / 2 ^ 200 + (2 ^ 62 + 2 ^ 55) * (0.62 / 2 ^ 130) := add_le_add c (by gcongr)
  have t : (m : ℝ) / 2 ^ 294 ≤ 2 ^ 40 / 2 ^ 200 :=
    div_le_div₀ (by positivity) m' (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  exact ⟨f, (add_le_add (add_le_add t s) d).trans (by norm_num)⟩
end MoulinUnaided.Joined
