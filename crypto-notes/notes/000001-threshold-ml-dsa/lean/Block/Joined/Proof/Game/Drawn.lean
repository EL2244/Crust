import Block.Joined.Proof.Game.Counts
import Block.Joined.Proof.Given.Members
import Block.Engine.Proof.Drawn
/-! # The engine's theorem for the functionality with a written draw, and the claims that follow from it -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Moulin Classical Function
open MoulinBlock.Engine (Face After Consistent Draw Rest prior honestPart factor soundnessError)
open Block.Joined.Layout (coinOf)
attribute [local irreducible] Prog.Same layout handed redrawn MoulinBlock.Engine.crs

/-- Answers with the same distribution give the same game. -/
theorem real_eq {G : Engine.Setup} {F : Face G} {α : Type} (K : After F α) (h : (x : F.Q) → K.σ → Prog K.Z K.V (F.R x × K.σ))
    (e : ∀ x w, (h x w).Same (K.answer x w)) (ρ A) : (After.real { K with answer := h } ρ).chance A = (K.real ρ).chance A := by
  have a (x w) : (After.around { K with answer := h } x w).Same (K.around x w) := by cases x; exacts [e .., .refl _, .refl _]
  refine Hop.chance_congr (Prog.Same.lazy_eq ?_ K.ν fun _ => none)
  simp only [Game.play, Hop.play, After.real, After.under, (Hop.plays.1 _ _ _).1]
  exact Prog.Same.right _ fun y => (Prog.Same.serve_host _ (fun x t => (Prog.Same.serve_host _ a _).map _) _).left _
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem draw_same (hG : Gives) (ok : Z.Ok C) {v a u out coins} (hc : Consistent layout coins a u out) (w) :
    (draw Q false Z C R v a u out w).Same
      (sample (given prior (a.Agrees u)) >>= fun u' => (rest Q Z C R).enter v (honestPart (a.entry u' out)) w) := by
  by_cases h : Takes Q false C w.1.shared.1.1 v.sid (taskOf v.key (coinOf out.told) a.t)
  · have law : redrawn v a u out = (given prior (a.Agrees u)).bind fun u' => handed v (honestPart (a.entry u' out)) := by
      unfold redrawn; exact (hG Z C R v coins a u out 0 ok hc).symm
    rw [draw, if_pos h, law, ← bind_pure_comp]
    exact (Prog.Same.sample_bind ..).trans (Prog.Same.right _ fun u' => .of_eq (if_pos h).symm)
  · rw [draw, if_neg h]
    exact (Prog.Same.sample_const ..).symm.trans (Prog.Same.right _ fun u' => .of_eq (if_neg h).symm)
theorem draw_right (hG : Gives) (ok : Z.Ok C) : (draw Q false Z C R).Right layout := fun v a u out coins w T _ hc => by
  have := draw_same (Q := Q) (v := v) hG ok hc w
  unfold Prog.Same at this
  simp only [MoulinUnaided.Joined.lazyT_eq]
  exact this _ _ T
theorem right (hG : Gives) : Right := fun _ _ _ _ ok => draw_right hG ok
theorem drawn_same (hG : Gives) (ok : Z.Ok C) (x w) : ((drawn Q false Z C R).answer x w).Same ((after Q Z C R).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  show Prog.Same ((draw Q false Z C R).functionality layout (.inr (some v, .final a u out)) w)
    ((rest Q Z C R).functionality layout (.inr (some v, .final a u out)) w)
  simp only [Draw.functionality, Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG ok h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos trivial).symm)
  · exact .refl _
theorem total_mono {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : total Q n A x ≤ total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
omit p
theorem toScheme (hG : Gives) (hF : Layout.LayoutsFit) (hX : Tosses) (hT : Translates) : ToScheme := fun Q Z C R n A ok => by
  have := MoulinBlock.Engine.claimDrawn _ _ _ (draw Q false Z C R) (rules n) (admitted A) (setup_ok ok) (rules_ok hF n) (draw_right hG ok)
  exact ((real_eq (after Q Z C R) _ (drawn_same hG ok) ..).symm.trans_le this).trans
    (total_mono ((hX Q Z C R n A).trans (hT Q Z C R _)))
theorem toSigner (hS : ToScheme) (hO : Online) : ToSigner := fun Q Z C R n A ok hn =>
  (hS Q Z C R n A ok).trans (total_mono (hO Q C (reduce Q n A) hn))
theorem secure (hS : ToScheme) [Params] {N l} (hC : Block.Secure N l) : Secure N l :=
  fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 h6 h7 h8 => by
  have c := counted Q Z C R n A k M h6 h7
  have s := hC Q C (reduce Q n A) α k M h1 h2 ⟨h3, h4, h5, c.1, c.2, h8⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_mono s.1), (hS Q Z C R n A ok).trans (total_mono s.2)⟩
theorem sets : Sets := ⟨rfl, rfl⟩
theorem lines (hS : ToScheme) (h1 : Block.Lines) (h2 : WideLines) : Lines :=
  ⟨⟨@secure hS .small _ _ h1.1, @secure hS .small _ _ h1.2⟩, @secure hS .large _ _ h2.1, @secure hS .large _ _ h2.2⟩
theorem below {e d : ℕ} {f x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (hx : 2 ^ e * (0.575 / 2 ^ 73) ≤ x) (hf : 1 / (1 - x) ≤ f)
    (hd : 2 ^ 40 / 2 ^ 200 + (1 / 2 ^ 200 + 2 ^ e * (0.62 / 2 ^ 130)) + f * (2 ^ e * (1 / 2 ^ 135) + 1 / 2 ^ 71) ≤ 1 / 2 ^ d) :
    Below e f d := fun n hn m hm x hx' => by
  have n' : (n : ℝ) ≤ 2 ^ e := by exact_mod_cast hn
  have m' : (m : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hm
  have r : (2 : ℝ) ^ (-0.7 : ℝ) ≤ 0.62 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-0.7 * (10 : ℕ) : ℝ) = (-7 : ℤ) by norm_num, Real.rpow_intCast]; norm_num)
  have r' : (2 : ℝ) ^ (-0.8 : ℝ) ≤ 0.575 := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-0.8 * (5 : ℕ) : ℝ) = (-4 : ℤ) by norm_num, Real.rpow_intCast]; norm_num)
  have a : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 0.62 / 2 ^ 130 := by
    rw [show (-130.7 : ℝ) = -0.7 - (130 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
  have a' : (2 : ℝ) ^ (-73.8 : ℝ) ≤ 0.575 / 2 ^ 73 := by
    rw [show (-73.8 : ℝ) = -0.8 - (73 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
  have g : factor n ≤ f := (Real.exp_le_exp.2 ((mul_le_mul n' a' (by positivity) (by positivity)).trans hx)).trans
    ((Real.exp_bound_div_one_sub_of_interval x0 x1).trans hf)
  have b : (2 : ℝ) ^ (-135 : ℝ) = 1 / 2 ^ 135 := by rw [show (-135 : ℝ) = (-135 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
  have c : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have k : factor n * (n * 2 ^ (-135 : ℝ) + x) ≤ f * (2 ^ e * (1 / 2 ^ 135) + 1 / 2 ^ 71) :=
    (mul_le_mul_of_nonneg_left (by rw [b]; gcongr) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right g (by positivity))
  have s : soundnessError n ≤ 1 / 2 ^ 200 + 2 ^ e * (0.62 / 2 ^ 130) := add_le_add c (by gcongr)
  have t : (m : ℝ) / 2 ^ 294 ≤ 2 ^ 40 / 2 ^ 200 :=
    div_le_div₀ (by positivity) m' (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  exact ⟨g, (add_le_add (add_le_add t s) k).trans hd⟩
theorem small : Small :=
  ⟨below (x := 0.00008) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    below (x := 0.001124) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
end Block.Joined
