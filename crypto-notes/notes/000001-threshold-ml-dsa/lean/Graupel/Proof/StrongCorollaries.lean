import Graupel.Proof.StandardSolvers
import Graupel.Proof.OneMore.Main
import Graupel.Proof.OneMore.Solvers
import Graupel.Proof.Strong.Main
import Graupel.Proof.Strong.Solvers
import Graupel.Statement.StrongCorollaries
/-! # Graupel: standard problems in the one-more and strong bounds -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (own_messages)
open Graupel.Solver (Counted shaped_profile serve_keep lazy_decide)
open Graupel.Top (calls_nonneg generator_le)

theorem Standard.msisGame : Standard.MsisGame := by
  refine ⟨fun S => ?_, Solver.hosted fun _ => inferInstanceAs (Countable Out)⟩
  rw [Standard.msis, chance_on]
  refine (congrArg (fun p : PMF Prop => (p True).toReal) (Env.law_random ..)).trans ?_
  refine congrArg ENNReal.toReal ((lazy_decide ..).symm.trans (congrArg (lazy _ · _ true) ?_))
  refine congrArg (Prog.draw _) (funext fun a => ?_)
  refine Eq.trans ?_ (congrArg (· >>= _) (serve_keep ..)).symm
  refine (_root_.map_bind (m := Common.P) _ (S a) _).trans (Eq.trans ?_ (bind_map_left (m := Common.P) ..).symm)
  exact congrArg (S a >>= ·) (funext fun ⟨_, _⟩ => congrArg Prog.ret (decide_eq_decide.2 .rfl))
/-- Larger terms for the generator and the key give larger bounds. -/
theorem Top.rises {n ε o a b c g g' f f' : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) (m : 0 ≤ a + b + g + c) (f0 : 0 ≤ f) (lg : g ≤ g')
    (lf : f ≤ f') : bound n ε o (a + b + g + c) (2 ^ (1.21 : ℝ) * f) ≤ bound n ε o (a + b + g' + c) (2 ^ (1.21 : ℝ) * f') ∧
      quantumBound n ε o (a + b + g + c) (2 ^ (1.21 : ℝ) * f) ≤ quantumBound n ε o (a + b + g' + c) (2 ^ (1.21 : ℝ) * f') :=
  Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ n0 e m (by positivity) le_rfl le_rfl le_rfl (by linarith)
    (mul_le_mul_of_nonneg_left lf (by positivity))
theorem Top.generator_term {x} (h : x ∈ generatorTerms) (D) (u : Asks D (2 ^ 64)) : advantage generator D ≤ x D := by
  rcases h with rfl | rfl
  exacts [le_rfl, generator_le D u]
theorem Top.key_term {y} (h : y ∈ keyTerms) (B) : World.rom.nma65 true B ≤ y B := by
  rcases h with rfl | rfl
  exacts [le_rfl, Ending.toLattices B]
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {x : Generator.Blocks.Teller → ℝ}
  {y : Ladder.KeyOnly .rom → ℝ}

namespace OneMore
variable (n : ℕ) (A : ManyAdversary F T N)
theorem blocks : Asks ((Solver.generator F T N C n).run A ()) (2 ^ 64) :=
  (congrFun (Solver.run_generator F T N C n A) ()).symm ▸
    (Sign.Blind.labelled_shaped caps engine _ fun _ => calls_one _).2 (tableless F T N C (packed F T N n A)) ()
theorem terms (h : x ∈ generatorTerms) : 0 ≤ machinery F T N C (packed F T N n A) ∧
    advGenerator F T N C (packed F T N n A) ≤ x ((Solver.generator F T N C n).run A ()) ∧
    advForgery F T N C (packed F T N n A) = World.rom.nma65 true ((Solver.forger F T N C n).run A) :=
  let ⟨_, _, _, _, g, _, f⟩ := Solver.named E F T N C n A
  ⟨add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _),
    g.trans_le (Top.generator_term h _ (blocks F T N C n A)), f⟩
theorem unforgeableWith (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
  fun E F T N C ε A qH M n tn most c e ok b => let ⟨m, g, k⟩ := terms F T N C n A u
  (Top.oneMoreUnforgeable E F T N C ε A qH M n tn most c e ok b).trans
    (add_le_add le_rfl (Top.rises (calls_nonneg _ M) e m ENNReal.toReal_nonneg g (k.trans_le (f _))).1)
theorem fromStandard : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith u (Top.key_term v), fun E F T N C ε B q d h M n tn most c e ok caps b =>
    let ⟨m, g, k⟩ := terms F T N C n B.shadow u
    (Top.quantumOneMoreUnforgeable E F T N C ε B q d h M n tn most c e ok caps b).trans (add_le_add le_rfl
      (Top.rises (add_nonneg (by positivity) (calls_nonneg _ M)) e m ENNReal.toReal_nonneg g (k.trans_le (Top.key_term v _))).2)⟩,
    fun passes pre S low high => unforgeableWith u fun B => Ending.toStock B passes pre S low high⟩
theorem standardSolvers : StandardSolvers := fun E F T N C M n => by
  obtain ⟨core, -⟩ := Sign.profiles caps engine
  have last := Sign.Blind.labelled_shaped caps engine (R := fun _ : Unit => Streams × PlainBlock) _ fun _ => calls_one ()
  refine ⟨fun A qH b => Standard.few ⟨_, by omega, Solver.counted_forger F T N C n fun x => (b x).2⟩
    (Solver.profile_forger F T N C n) (fun x => (b x).1) (blocks F T N C n A), fun B q d h caps' sends => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨one, told⟩ := Solver.counted_central F T N C n sends
    exact Standard.solved caps' ⟨_, by omega, Solver.counted_forger F T N C n sends⟩ (Solver.profile_forger F T N C n)
      ⟨_, by omega, (one.comp told (shaped_profile core.1) rfl core.1.2).comp (own_messages (shaped_profile core.1) core.2 told)
        (shaped_profile last.1) rfl last.1.2⟩ (blocks F T N C n B.shadow)
  · have row := (Solver.lifted E F T N C B q d h M n caps' sends).1 a
    exact ⟨row, (Standard.msisGame.1 _).trans (Standard.msisGame.2 _ _ _ _ _ _ _ _ _ _ _ _ row).1.symm⟩
end OneMore

namespace Marked
variable (A : StrongAdversary F T N)
theorem blocks : Asks ((Solver.generator F T N C).run A ()) (2 ^ 64) :=
  (congrFun (Solver.run_generator F T N C A) ()).symm ▸
    (Sign.Blind.labelled_shaped caps engine _ fun _ => calls_one _).2 (tableless F T N C (first F T N A)) ()
theorem terms (h : x ∈ generatorTerms) : 0 ≤ machinery F T N C (first F T N A) ∧
    advGenerator F T N C (first F T N A) ≤ x ((Solver.generator F T N C).run A ()) ∧
    advForgery F T N C (first F T N A) = World.rom.nma65 true ((Solver.forger F T N C).run A) :=
  let ⟨_, _, _, _, _, g, _, f⟩ := Solver.named E F T N C A
  ⟨add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _),
    g.trans_le (Top.generator_term h _ (blocks F T N C A)), f⟩
theorem unforgeableWith (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
  fun E F T N C ε A qH M tn most c e ok b => let ⟨m, g, k⟩ := terms F T N C A u
  (Top.stronglyUnforgeableAtLastMessage E F T N C ε A qH M tn most c e ok b).trans
    (add_le_add le_rfl (Top.rises (calls_nonneg _ M) e m ENNReal.toReal_nonneg g (k.trans_le (f _))).1)
theorem fromStandard : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith u (Top.key_term v), fun E F T N C ε B q d h M tn most c e ok caps b =>
    let ⟨m, g, k⟩ := terms F T N C B.shadow u
    (Top.quantumStronglyUnforgeableAtLastMessage E F T N C ε B q d h M tn most c e ok caps b).trans (add_le_add le_rfl
      (Top.rises (add_nonneg (by positivity) (calls_nonneg _ M)) e m ENNReal.toReal_nonneg g (k.trans_le (Top.key_term v _))).2)⟩,
    fun passes pre S low high => unforgeableWith u fun B => Ending.toStock B passes pre S low high⟩
theorem standardSolvers : StandardSolvers := fun E F T N C M => by
  obtain ⟨core, -⟩ := Sign.profiles caps engine
  have last := Sign.Blind.labelled_shaped caps engine (R := fun _ : Unit => Streams × PlainBlock) _ fun _ => calls_one ()
  refine ⟨fun A qH b => Standard.few ⟨_, by omega, Solver.counted_forger F T N C fun x => (b x).2⟩
    (Solver.profile_forger F T N C) (fun x => (b x).1) (blocks F T N C A), fun B q d h caps' sends => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨one, told⟩ := Solver.counted_central F T N C sends
    exact Standard.solved caps' ⟨_, by omega, Solver.counted_forger F T N C sends⟩ (Solver.profile_forger F T N C)
      ⟨_, by omega, (one.comp told (shaped_profile core.1) rfl core.1.2).comp (own_messages (shaped_profile core.1) core.2 told)
        (shaped_profile last.1) rfl last.1.2⟩ (blocks F T N C B.shadow)
  · have row := (Solver.lifted E F T N C B q d h M caps' sends).1 a
    exact ⟨row, (Solver.named E F T N C B.shadow).1.trans ((Standard.msisGame.1 _).trans
      (Standard.msisGame.2 _ _ _ _ _ _ _ _ _ _ _ _ row).1.symm)⟩
end Marked
end Graupel
