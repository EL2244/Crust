import Graupel.Proof.StandardSolvers
import Graupel.Proof.Resharing.CcaMain
import Graupel.Proof.Resharing.Main
import Graupel.Proof.Resharing.NumCosts
import Graupel.Proof.Resharing.LastMessageMain
import Graupel.Proof.Resharing.LastMessageNumCosts
import Graupel.Reshare.Statement.Corollaries
/-! # Graupel across resharing: standard problems in place of two terms -/
noncomputable section
namespace Graupel.Reshare.Top
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (own_messages)
open Graupel.Solver (Counted shaped_profile)
open Graupel.Top (calls_nonneg factor_nonneg generator_le)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F) (m : Moment)
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}

theorem machinery_nonneg : 0 ≤ staying F C A m + advantage generator ((telling F C m).run A ()) := by
  refine add_nonneg ?_ (abs_nonneg _)
  cases m <;> exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
theorem telling_asks : Asks ((telling F C m).run A ()) (2 ^ 64) := by
  cases m
  exacts [(Solver.asks_below F C A).2.2.1, (LastMessage.Solver.asks_below F C A).2.2.1]
theorem terms_opened : machinery F C A = staying F C A .opened + advantage generator ((telling F C .opened).run A ()) ∧
    core F C A = factor .opened * World.rom.nma65 true ((forging F C .opened).run A) :=
  let ⟨_, g, f⟩ := Solver.named E L kem F C .opened A
  ⟨g.trans (add_right_comm ..), f.trans (one_mul _).symm⟩
theorem terms_answered :
    LastMessage.machinery F C A = staying F C A .answered + advantage generator ((telling F C .answered).run A ()) ∧
    2 ^ (1.21 : ℝ) * LastMessage.core F C A = factor .answered * World.rom.nma65 true ((forging F C .answered).run A) :=
  let ⟨g, f⟩ := LastMessage.Solver.named E L kem F C A
  ⟨g.trans (add_right_comm ..), congrArg _ f⟩
theorem unforgeableWith (g : ∀ D, Asks D (2 ^ 64) → advantage generator D ≤ x D) (f : ∀ B, World.rom.nma65 true B ≤ y B) :
    UnforgeableWith x y := fun m E L kem F C ε A qH M fits e ok b => by
  refine le_trans ?_ (Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (calls_nonneg qH M) e (machinery_nonneg F C A m)
    (mul_nonneg (factor_nonneg m) ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
    (add_le_add le_rfl (g _ (telling_asks F C A m))) (mul_le_mul_of_nonneg_left (f _) (factor_nonneg m))).1
  cases m
  · exact (unforgeable E L kem F C ε A qH M fits e ok b).trans_eq
      (congrArg₂ _ (terms_opened F C A).1 (terms_opened F C A).2)
  · exact (unforgeableAtLastMessage E L kem F C ε A qH M fits e ok b).trans_eq
      (congrArg₂ _ (terms_answered F C A).1 (terms_answered F C A).2)
theorem quantumUnforgeableWith (g : ∀ D, Asks D (2 ^ 64) → advantage generator D ≤ x D)
    (f : ∀ B, World.rom.nma65 true B ≤ y B) : QuantumUnforgeableWith x y :=
  fun m E L kem F C ε B q d h M fits e ok caps sends => by
  refine le_trans ?_ (Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (add_nonneg (by positivity) (calls_nonneg _ M)) e
    (machinery_nonneg F C B.shadow m) (mul_nonneg (factor_nonneg m) ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
    (add_le_add le_rfl (g _ (telling_asks F C B.shadow m))) (mul_le_mul_of_nonneg_left (f _) (factor_nonneg m))).2
  cases m
  · exact (quantumUnforgeable E L kem F C ε B q d h M fits e ok caps sends).trans_eq
      (congrArg₂ _ (terms_opened F C B.shadow).1 (terms_opened F C B.shadow).2)
  · exact (quantumUnforgeableAtLastMessage E L kem F C ε B q d h M fits e ok caps sends).trans_eq
      (congrArg₂ _ (terms_answered F C B.shadow).1 (terms_answered F C B.shadow).2)
theorem fromLweAndLattices : FromLweAndLattices := unforgeableWith generator_le Ending.toLattices
theorem fromLattices : FromLattices := unforgeableWith (fun _ _ => le_rfl) Ending.toLattices
theorem fromLwe : FromLwe := unforgeableWith generator_le fun _ => le_rfl
theorem fromStock : FromStock := fun passes pre S low high =>
  ⟨unforgeableWith (fun _ _ => le_rfl) fun B => Ending.toStock B passes pre S low high,
    unforgeableWith generator_le fun B => Ending.toStock B passes pre S low high⟩
theorem quantumFromLattices : QuantumFromLattices := quantumUnforgeableWith (fun _ _ => le_rfl) Ending.toLattices
theorem quantumFromLweAndLattices : QuantumFromLweAndLattices := quantumUnforgeableWith generator_le Ending.toLattices
section
attribute [local irreducible] Law.Calls Keeps outer outerCca
theorem fromCcaAndLattices : FromCcaAndLattices := fun m E L kem F C ε ρ cap A qH M fits e ok b k =>
  (fromLweAndLattices m E L kem F C ε A qH M fits e ok b).trans (bound_outer (Keys.kemTerm E L kem F C m A ρ cap k))
theorem quantumFromCcaAndLattices : QuantumFromCcaAndLattices := fun m E L kem F C ε ρ cap B q d h M fits e ok caps sends k =>
  (quantumFromLweAndLattices m E L kem F C ε B q d h M fits e ok caps sends).trans
    (quantumBound_outer (Keys.kemTerm E L kem F C m B.shadow ρ cap k))
end

variable {A} {M : ℕ}
theorem counted_forging (sends : Sends Move.isOracle A M) : (∃ n, n + 8 ≤ 2 ^ 23 * (M + 2) ∧
    Counted (forging F C m) Move.isOracle (fun _ => true) A 2 n) ∧
    (forging F C m).Profile Move.isOracle (fun _ => true) (max · 2) := by
  cases m
  · exact ⟨⟨_, by omega, Solver.counted_forger F C sends⟩, Solver.profile_forger F C⟩
  · exact ⟨⟨_, by omega, LastMessage.Solver.counted_forger F C sends⟩, LastMessage.Solver.profile_forger F C⟩
theorem counted_telling (sends : Sends Move.isOracle A M) : ∃ n, n ≤ 2 ^ 23 * (M + 2) ∧
    Counted (telling F C m) Move.isOracle (fun _ => false) A 2 n := by
  obtain ⟨core, -, -, -, first, -⟩ := Sign.profiles caps engine
  have last := Sign.Blind.labelled_shaped caps engine (R := fun _ : Unit => Streams × PlainBlock) _ fun _ => calls_one ()
  cases m
  · have told := Solver.told_central F C sends
    exact ⟨_, by omega, ((Solver.counted_central F C sends).comp told (shaped_profile core.1) rfl core.1.2).comp
      (own_messages (shaped_profile core.1) core.2 told) (shaped_profile first.1) rfl first.1.2⟩
  · have told := LastMessage.Solver.told_central F C sends
    exact ⟨_, by omega, ((LastMessage.Solver.counted_central F C sends).comp told (shaped_profile core.1) rfl core.1.2).comp
      (own_messages (shaped_profile core.1) core.2 told) (shaped_profile last.1) rfl last.1.2⟩
theorem countable_prf {CT : Type} (x : PrfIn CT) : Countable x.Ans := by
  cases x with
  | base x => exact Graupel.Solver.countable_prf x
  | draw _ _ d _ => cases d <;> infer_instance
  | _ => infer_instance
theorem standardSolvers : StandardSolvers := fun m E L kem F C => by
  refine ⟨fun A _ _ b => ?_, fun B q d h M caps' sends => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨u, p⟩ := counted_forging F C m fun x => (b x).2
    exact Standard.few u p (fun x => (b x).1) (telling_asks F C A m)
  · obtain ⟨u, p⟩ := counted_forging F C m sends
    exact Standard.solved caps' u p (counted_telling F C m sends) (telling_asks F C B.shadow m)
  · obtain ⟨-, k, p, -⟩ := Solver.lifted E L kem F C m B q d h M caps' sends
    have one (real) : Graupel.Solver.Hosted (kems L kem real) := Graupel.Solver.hosted fun z => z.elim
    have yes : Graupel.Solver.Hosted (prfs F true) := Graupel.Solver.hosted fun _ => inferInstanceAs (Countable Key)
    have no : Graupel.Solver.Hosted (prfs F false) := Graupel.Solver.hosted fun z => countable_prf z.2
    refine (Solver.named E L kem F C m B.shadow).1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (congrArg₂ (· - ·)
      (one _ _ _ _ _ _ _ _ _ _ _ _ _ (k a)).1.symm (one _ _ _ _ _ _ _ _ _ _ _ _ _ (k a)).1.symm))) (sum_congr rfl fun l _ => ?_))
    exact congrArg abs (congrArg₂ (· - ·) (yes _ _ _ _ _ _ _ _ _ _ _ _ (p l a)).1.symm (no _ _ _ _ _ _ _ _ _ _ _ _ (p l a)).1.symm)
theorem ccaGame : CcaGame := fun kem => by
  refine ⟨fun D => ?_, fun _ => Graupel.Solver.hosted fun z => z.elim⟩
  have opens (s : kem.DK × kem.CT) (p : Prog kem.CT (fun _ => Option Key) Bool) :
      lazy (V := Nothing) (fun e => e.elim) (p.serve (fun c (s : kem.DK × kem.CT) =>
        pure (if c = s.2 then none else some (kem.decaps s.1 c), s)) s >>= fun r => pure r.1) (fun _ => none) =
      fixed (V := Nothing) (fun _ => ()) (p.via fun c => pure (if c = s.2 then none else some (kem.decaps s.1 c))) := by
    induction p with
    | ret b => rfl
    | draw q f ih => exact congrArg (PMF.bind q) (funext ih)
    | ask x f ih => exact ih _
  have same (real : Bool) : (kem.game real).chance D = odds (sample kem.keygen >>= fun k => sample (unif Key) >>= fun c =>
      sample (unif Key) >>= fun u => (D (k.1, (kem.encaps k.1 c).1, if real then (kem.encaps k.1 c).2 else u)).via fun x =>
        pure (if x = (kem.encaps k.1 c).1 then none else some (kem.decaps k.2 x))) := by
    rw [Kem.game, chance_on]
    refine congrArg ENNReal.toReal (congrFun (congrArg DFunLike.coe ?_) true)
    exact congrArg (PMF.bind _) (funext fun k => congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _)
      (funext fun u => opens (k.2, (kem.encaps k.1 c).1) _)))
  exact congrArg₂ (· - ·) (same true).symm (same false).symm
end Graupel.Reshare.Top
