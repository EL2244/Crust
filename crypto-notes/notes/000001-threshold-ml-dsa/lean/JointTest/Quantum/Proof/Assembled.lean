import JointTest.Quantum.Proof.Forges
import JointTest.Quantum.Proof.Lifts
/-! # The bound on forgery at the advantages of the named circuits -/
noncomputable section
namespace JointTest.Quantum.Proof
open Common Common.KeyOnly Function Classical _root_.Quantum

theorem assembled : Assembled := by
  intro T t s good n N deal pass R A q d h m meets s0 near hL hR caps sends v shown all Bounded Counted B₀ B₁ B₂ p
  obtain ⟨circuit, calls, forms⟩ := solvers T N
  obtain ⟨f₀, f₁, f₂, f₃⟩ := forms A.shadow
  have kept {J β : Type} (pre : J → PMF (T.Open × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ)
      (few : ∀ r k, Law.Calls all (last r k) e) : Counted (A.inside (solverCode N pre last)) e ∧
        ∀ j, Prog.Same (solver N pre last A.shadow j) ((A.inside (solverCode N pre last)).shadow j) := by
    obtain ⟨run, -, -, lifts⟩ := circuit J β pre last
    obtain ⟨w, same⟩ := (lifts A q d h e few).2 caps
    exact ⟨w, fun j => run A.shadow j ▸ same j⟩
  obtain ⟨c₀, s₀⟩ := kept .pure lastPair 0 fun r k => (calls r k).1
  obtain ⟨c₁, s₁⟩ := kept .pure lastCheck 4 fun r k => (calls r k).2.1
  obtain ⟨c₂, s₂⟩ := kept (firstKnown (shown.map (·.1))) lastTarget 3 fun r k => (calls r k).2.2
  have up {x : ℝ} (hx : keyOnly shown (T.forger N A.shadow) ≤ x) : Bounded x := by
    refine (forges T t s good n N deal pass R A.shadow v m meets s0 near hL hR ((met T _ m).1 A q d h caps sends)).trans ?_
    obtain ⟨hk, hZ, hα, hM, -⟩ := meets.ranges
    have hf := JointTest.Proof.one_le_loopFactor meets hL
    have R0 : 0 ≤ R := by
      by_contra c
      have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})) (not_le.1 c).le
      linarith
    have e0 : 0 ≤ 1 - 1 / n.α := sub_nonneg.2 ((div_le_one (by linarith)).2 hα.le)
    have x0 : 0 ≤ keyOnly shown (T.forger N A.shadow) := ENNReal.toReal_nonneg
    have c0 : 0 ≤ clash v N m := add_nonneg (le_max_right ..) (by positivity)
    gcongr
  have e₀ : keyOnly shown (T.forger N A.shadow) = keyOnly shown (curry B₀.shadow) :=
    JointTest.Proof.pr_same (.right _ fun a => .right _ fun y => .left (Prog.Same.trans (f₀ _ _) (s₀ _)) _)
  have e₁ : decides shown (accepting (T.forger N A.shadow)) = decides shown fun o a t => B₁.shadow (o, a, t) :=
    congrArg₂ (· - ·) (JointTest.Proof.pr_same (.right _ fun a => .right _ fun y => Prog.Same.trans (f₁ _ _ _) (s₁ _)))
      (JointTest.Proof.pr_same (.right _ fun a => .right _ fun y => .right _ fun t => Prog.Same.trans (f₁ _ _ _) (s₁ _)))
  have e₂ : World.rom.stmsis65 (solving (shown.map (·.1)) (T.forger N A.shadow)) = p :=
    Prog.Same.pr (.right _ fun a => .right _ fun t => .left (Prog.Same.trans (f₂ _ _ _) (s₂ _)) _) _
  obtain ⟨split, named⟩ := JointTest.Proof.ends _ (T.forger N A.shadow)
  refine ⟨⟨c₀, c₁, c₂⟩, up e₀.le, up ((split shown).trans_eq (congrArg₂ (· + ·) e₁ e₂)), fun known χ u e => ?_⟩
  obtain ⟨c₃, s₃⟩ := kept (firstMoved known u) lastCheck 4 fun r k => (calls r k).2.1
  refine ⟨c₃, up ((split shown).trans_eq (congrArg₂ (· + ·) ?_ e₂))⟩
  refine ((congrArg (decides · _) e).trans (named known χ u _)).trans (congrArg₂ (· - ·) (Prog.Same.pr ?_ _) (Prog.Same.pr ?_ _))
  · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ known u _ _) (s₃ _)
  · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ known u _ _) (s₃ _)
end JointTest.Quantum.Proof
