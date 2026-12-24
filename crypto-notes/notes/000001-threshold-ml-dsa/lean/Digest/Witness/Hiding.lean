import Digest.Proof.Hiding
import Digest.Proof.World
import Digest.Proof.Decode

/-!
# Controls for hiding

The claim speaks of all tests, efficient or not. A test that searches for a small secret in one
lower row tells the tables apart, and only the reduction for that row sees it. So the left side of
the claim can be positive, and neither term on the right can be dropped.
-/

namespace Digest.Witness

open Matrix PMF
open scoped Classical

/-- The first entry of lower row r is a Module-LWE sample. -/
def Planted (r : Fin 2) (T : Unit → KeyMatrix) : Prop :=
  ∃ k e, T () (.inr r) 0 = lwe k (fun t => T () (.inl t) 0) e
noncomputable def test (r : Fin 2) (T : Unit → KeyMatrix) : PMF Bool := .pure (decide (Planted r T))

private theorem test_true {r : Fin 2} {T : Unit → KeyMatrix} (h : Planted r T) : test r T = .pure true := by
  rw [test, decide_eq_true h]

private theorem chance_true {α : Type} (μ : PMF α) (f : α → PMF Bool) (h : ∀ a, f a = .pure true) :
    chance (μ.bind f) = 1 := by
  rw [funext h, bind_const]; simp [chance]

theorem world_passes (r : Fin 2) : chance ((world Unit).bind fun w => test r w.2) = 1 := by
  rw [world, bind_map]
  exact chance_true _ _ fun z => test_true ⟨z.1 r, (z.2 () 0).2 r, rfl⟩

theorem uniform_fails (r : Fin 2) :
    chance ((uniformOfFintype (Unit → KeyMatrix)).bind (test r)) < 1 := by
  let T : Unit → KeyMatrix := fun _ => fromRows 0 (.of fun _ _ => .of fun _ => ((100 : ℤ) : ZMod P))
  have hT : ¬ Planted r T := by
    rintro ⟨k, e, h⟩
    have h0 : ((100 : ℤ) : ZMod P) = (small e 0 : ℤ) := by
      simpa only [T, lwe, fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.of_apply, Poly.of_apply, Poly.map_apply, eq_intCast]
        using congrArg (fun f : RP => f 0) h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, P_eq] at h0
    have := small_within e 0
    omega
  set μ := (uniformOfFintype (Unit → KeyMatrix)).bind (test r)
  have hf : false ∈ μ.support :=
    (mem_support_bind_iff _ _ _).2 ⟨T, mem_support_uniformOfFintype _, by simp [test, hT]⟩
  have ne : μ true ≠ 1 := fun h => by simp [(apply_eq_one_iff _ _).1 h] at hf
  have := (ENNReal.toReal_lt_toReal (μ.apply_ne_top _) ENNReal.one_ne_top).2
    (lt_of_le_of_ne (μ.coe_le_one true) ne)
  simpa [chance] using this

/-- The left side of the claim is positive for both tests. -/
theorem gap_pos (r : Fin 2) : 0 < |chance ((world Unit).bind fun w => test r w.2) -
    chance ((uniformOfFintype (Unit → KeyMatrix)).bind (test r))| := by
  have := uniform_fails r
  rw [world_passes, abs_pos]; linarith

/-- The second reduction has no advantage with the test of the first row. -/
theorem first_needed : mlweAdv (mix₁ (test 0)) = 0 := by
  have : ∀ z, mix₁ (test 0) z = .pure true := fun z => by
    rw [mix₁, ← bind_const (uniformOfFintype ((Fin 16 → Coins 1) × (Unit → Fin 2 → Coins 6))) (.pure true)]
    exact congrArg _ (funext fun y => test_true ⟨y.1, y.2 () 0, rfl⟩)
  rw [mlweAdv, chance_true _ _ this, chance_true _ _ this, sub_self, abs_zero]

/-- The first reduction has no advantage with the test of the second row, which reads the uniform
parts of the samples alone. -/
theorem second_needed : mlweAdv (mix₀ (test 1)) = 0 := by
  let f (a : Unit × Fin 2 → Fin 16 → RP) : PMF Bool := mix₀ (test 1) fun i => (a i, 0)
  have reads : mix₀ (test 1) = fun z => f fun i => (z i).1 := by
    funext z
    simp only [f, mix₀, test]
    refine congrArg (PMF.bind _) (funext fun y => congrArg PMF.pure (decide_eq_decide.2 ?_))
    simp only [Planted, stack, fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  have marginal : ∀ {β γ : Type} [Fintype β] [Fintype γ] [Nonempty β] [Nonempty γ]
      (e : γ ≃ (Unit × Fin 2 → Fin 16 → RP) × β),
      ((uniformOfFintype γ).bind fun z => f (e z).1) = (uniformOfFintype _).bind f := fun e => by
    rw [bind_uniform_equiv e fun z => f z.1, ← bind_uniform_pair fun a _ => f a]
    simp only [bind_const]
  have uniform : (uniformOfFintype (Samples (Unit × Fin 2))).bind (mix₀ (test 1)) =
      (uniformOfFintype _).bind f := by
    rw [reads]
    exact marginal (Equiv.arrowProdEquivProdArrow _ _ _)
  have real : (realSamples (Unit × Fin 2)).bind (mix₀ (test 1)) = (uniformOfFintype _).bind f := by
    rw [reads, realSamples, PMF.bind_map]
    exact marginal (β := (Fin 16 → Coins 1) × (Unit × Fin 2 → Coins 6))
      { toFun z := (fun i => (z.2 i).1, z.1, fun i => (z.2 i).2)
        invFun z := (z.2.1, fun i => (z.1 i, z.2.2 i))
        left_inv _ := rfl
        right_inv _ := rfl }
  rw [mlweAdv, uniform, real, sub_self, abs_zero]

end Digest.Witness
