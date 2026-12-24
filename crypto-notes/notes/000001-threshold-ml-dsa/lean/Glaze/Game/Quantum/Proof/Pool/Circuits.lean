import Glaze.Game.Quantum.Statement.PoolCircuits
import Glaze.Game.Quantum.Proof.Whole.Solvers
import Glaze.Game.Quantum.Proof.Joined.Tools
/-! # The pool against quantum calls: Born's rule, the solvers and other depths -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum

open Joining in
theorem poolBorn : PoolBorn := by
  intro Γ n Qr C Z V ν 𝒜 q d h M u L E
  refine ⟨Lifting.tabled_random .., fun T => ?_⟩
  have pr : (plain (poolCode Γ n Qr C)).Profile Move.isOracle (fun _ => true) id := JointTest.Quantum.Proof.profile_plain fun x s hx => by
    rcases x with y | _ | _ | _
    · exact .inr ⟨y, id, rfl, rfl⟩
    all_goals cases hx
  have pw : Law.Pointwise (Sum.elim Move.isOracle fun _ => true) (Sum.elim (fun _ => true) fun _ => true) 1 L.host :=
    pointwise_of (Pass.profile_comp (profile_holding ν) pr) (max_le le_rfl le_rfl)
  have same := through_same pw u.1 ()
  rw [composes, holding_run] at same
  have pl : (plain (poolCode Γ n Qr C)).run (𝒜.plays ν) = (poolCode Γ n Qr C).run (𝒜.plays ν) := JointTest.Quantum.Proof.plain_run _ _
  replace same : Same ((poolCode Γ n Qr C).run (𝒜.plays ν) ()) (aside L.ν ((𝒜.through L).shadow ())) := pl ▸ same
  have run : (model₂ Γ n.Qa n.Qs Qr).game C ((model₂ Γ n.Qa n.Qs Qr).unapproved 0) (𝒜.plays ν) = (poolCode Γ n Qr C).run (𝒜.plays ν) () := by
    refine .trans (Law.bind_assoc ..) (.trans ?_ (Law.map_bind ..).symm)
    refine congrArg _ (funext fun ⟨a, b, c⟩ => ?_)
    exact congrArg (fun f => (Prog.serve (model₂ Γ n.Qa n.Qs Qr).answer (𝒜.plays ν (a, f)) _).bind _) (funext fun i => by congr)
  have env : (world₂ Γ).env = Env.random (poolLaw Γ) := congrArg (Env.random (R := Hashes₂ Γ)) (funext fun y => by rcases y with _ | _ | _ <;> rfl)
  refine .trans ?_ (pr_born (poolLaw Γ) same (through_meets pw u.1) T)
  rw [← env]
  exact congrArg (world₂ Γ).env.Pr run

open Whole Clerked in
theorem poolSolvers : PoolSolvers := by
  intro Γ n Qr C Z V ν 𝒜 q d h M c U j J β pre last e row he ℬ n' ν' L all
  obtain ⟨hK, hN⟩ := Sess.row_sizes row
  obtain ⟨I, f⟩ := fund_solver n' C U j pre last row he
  refine ⟨?_, circuit ℬ L (Pass.profile_comp (profile_holding _ passed) (Pass.profile_comp (profile_realizer n Qr C)
    (profile_solver n' C U j pre last))) le_rfl (by norm_num) (caps_clerked hN c)
    ((flat_holding _ _ 1).comp ((flat_realizer n Qr C row (2 ^ 18) 1).comp f)) (costs_messages C hN c _) ?_⟩
  · simp only [L]
    rw [composes, composes, run_holding, Whole.run_realizer, run_solver]; rfl
  · simp only [poolReads, n']; omega

theorem poolDepths : PoolDepths := by
  have z := Real.sqrt_nonneg
  refine ⟨fun q d h M N Qr => ?_, fun h M Qr => ?_⟩
  · have c : (q + h : ℝ) ≤ q + (poolReads h M : ℕ) := add_le_add_right (Nat.cast_le.2 (Nat.le_add_right ..)) _
    set w : ℝ := ((q : ℝ) + h) * (2 * Qr) / 2 ^ 256 with hw
    have e : √w ≤ √(poolPlain q h M N Qr) := by
      apply Real.sqrt_le_sqrt
      unfold poolPlain; generalize poolReads h M = s at c ⊢; dsimp only
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [hw]; gcongr
      exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
    have x : √w ≤ poolRoot q d h M N Qr := by
      unfold poolRoot; generalize poolReads h M = s at c ⊢; dsimp only
      have : √w ≤ √((q + s) * (2 * Qr) / 2 ^ 256) := Real.sqrt_le_sqrt (by rw [hw]; gcongr)
      have t : 0 ≤ 8 * ((q : ℝ) + s) * √(2 ^ 6 * (M + 1) / 2 ^ 512) := by positivity
      linarith [z (d * q / 2 ^ 256), z (d * q * N.choose 2 / 2 ^ 256), z (d * q * (2 * Qr) / 2 ^ 512)]
    calc _ = (√w + √w) ^ 2 := by rw [← two_mul, mul_pow, Real.sq_sqrt (by positivity), hw]; ring
      _ ≤ _ := by gcongr
  · have a : (13 / 2 ^ 16 : ℝ) ≤ √(((2 ^ 96 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (Nat.choose 20 2 : ℕ) / 2 ^ 256) :=
      Real.le_sqrt_of_sq_le (by norm_num [Nat.choose])
    have : (2 * (13 / 2 ^ 16) : ℝ) ≤ poolRoot (2 ^ 128) (2 ^ 96) h M 20 Qr := by
      unfold poolRoot; generalize poolReads h M = s; dsimp only
      have t : (0 : ℝ) ≤ 8 * (((2 ^ 128 : ℕ) : ℝ) + s) * √(2 ^ 6 * (M + 1) / 2 ^ 512) := by positivity
      linarith [z (((2 ^ 96 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) / 2 ^ 256), z ((((2 ^ 128 : ℕ) : ℝ) + s) * (2 * Qr) / 2 ^ 256),
        z (((2 ^ 96 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (2 * Qr) / 2 ^ 512)]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) this 2)

end Glaze.Game.Quantum.Pool
