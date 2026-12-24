import Common.Ladder.Statement.Telling
import Common.Ladder.Witness.Problems
import Common.Laws
/-! # Controls for the assumptions of `Common/Seeded`: proofs -/
noncomputable section
namespace Common.Ladder.Problems
open Classical Finset Function
open scoped ENNReal

theorem pr_draw {β : Type} (p : PMF β) (f : β → Prop) :
    Env.closed.Pr (sample p >>= fun b => pure (f b)) = (mean p fun b => ind (f b)).toReal := by
  rw [pr_eq]
  refine congrArg ENNReal.toReal ((mean_congr Env.closed.start fun s _ => ?_).trans (mean_const _ _))
  simp only [win_sample_bind, win_pure]; rfl
theorem mean_coin (g : Bool → ℝ≥0∞) : mean (unif Bool) g = (g true + g false) / 2 := by
  rw [mean_unif]; simp
theorem half : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by simp
theorem pair_half {β : Type} [Fintype β] [Nonempty β] (e : Bool × Bool ≃ β) (f : β → Prop) (h : ∀ a b, f (e (a, b)) ↔ a = b) :
    Env.closed.Pr (sample (unif β) >>= fun y => pure (f y)) = 1 / 2 := by
  rw [pr_draw, ← mean_unif_congr e, mean_unif_prod, ← half]
  refine congrArg ENNReal.toReal ((mean_congr _ fun a _ => ?_).trans (mean_const _ _))
  simp only [h, mean_coin]; cases a <;> simp

theorem tells_hold : Tells :=
  ⟨fun _ _ _ _ _ _ => sub_self _,
    (congrArg₂ (· - ·) ((pr_pure _).trans (if_pos rfl)) ((pr_pure _).trans (if_neg nofun))).trans (sub_zero _),
    (congrArg₂ (· - ·) ((pr_pure _).trans (if_neg nofun)) ((pr_pure _).trans (if_pos rfl))).trans (zero_sub _)⟩
theorem generators_hold : Generators :=
  ⟨fun _ _ _ _ _ _ _ => sub_self _,
    (congrArg₂ (· - ·) (coin_sure (fun _ => false = false) fun _ => rfl) (coin_half (· = false) (by simp))).trans
      (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2),
    (congrArg₂ (· - ·) (coin_sure (fun k => k = k) fun _ => rfl) (pair_half (.refl _) (fun y => y.1 = y.2) fun _ _ => .rfl)).trans
      (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)⟩
theorem mean_one {β : Type} (p : Fin 1 → PMF β) (g : (Fin 1 → β) → ℝ≥0∞) : mean (each 1 p) g = mean (p 0) fun a => g fun _ => a := by
  simp only [each, mean_bind', mean_pure']
  exact congrArg _ (funext fun a => congrArg g (funext fun i => Fin.cases rfl (·.elim0) i))
theorem circles_hold : Circles := by
  refine ⟨fun Q K M C R _ _ E N key f D => ?_, fun Q R E m D => ?_, ?_, ?_⟩
  · have : (do let _ ← key; each N fun _ => unif C) = unif (Fin N → C) := (PMF.bind_const _ _).trans unif_pi.symm
    exact (congrArg (fun p => tell E (sample p) (sample (unif _)) D) this).trans (sub_self _)
  · have : (do let k ← unif Bool; each 1 fun _ => pad k m) = unif (Fin 1 → Bool) := ext_mean fun g => by
      simp only [unif_pi, mean_bind', mean_one, pad, mean_pure', mean_coin]
      cases m <;> simp [add_comm]
    exact (congrArg (fun p => tell E (sample p) (sample (unif _)) D) this).trans (sub_self _)
  · refine (congrArg₂ (· - ·) (pr_draw _ _) (pr_draw _ _)).trans ?_
    simp only [unif_pi, mean_bind', mean_one, pad, mean_pure', mean_coin]
    simp [ENNReal.div_self, one_add_one_eq_two]; norm_num
  · refine (congrArg₂ (· - ·) (pr_draw _ _) (pair_half (finTwoArrowEquiv Bool).symm (fun c => c 0 = c 1) fun _ _ => .rfl)).trans ?_
    simp only [each, mean_bind', pad, mean_pure', mean_coin]
    simp [ENNReal.div_self, one_add_one_eq_two]; norm_num
theorem expands_hold : Expands := by
  refine ⟨fun S => ext_mean fun g => ?_, fun _ _ => ⟨rfl, fun _ _ _ _ _ => rfl⟩⟩
  simp only [Env.law, mean_map, mean_bind]
  refine (mean_congr _ fun (s : S.env.σ) _ => ?_).trans (mean_const _ _)
  show mean (lawWith S.env.answer (sample (unif Rho) >>= fun rho => S.expand rho >>= fun A => pure (rho, A)) s)
    (fun a : (Rho × Mat) × S.env.σ => g a.1.1) = _
  simp only [lawWith_sample, mean_map, lawWith_bind, lawWith_pure, mean_bind, mean_pure, mean_const]
theorem publishedMsis_holds : PublishedMsis := fun W y l => pr_eq_zero _ fun s r hr => by
  simp only [pure_bind, mem_bind, mem_pure] at hr
  obtain ⟨a, -, rfl⟩ := hr
  exact fun w => (l _).elim (fun l => absurd w.2.2.1 (not_le.2 l)) fun l => absurd w.2.2.2 (not_le.2 l)
end Common.Ladder.Problems
