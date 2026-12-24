import Sylvanite.Witness.Quantum.SanityPower
import Sylvanite.Proof.Math.Quantum.Closure
/-! Search on the random oracle itself, and a query after programming. -/
open ENNReal
namespace Sylvanite.Quantum
open Final Final.Model

/-- If the random function on four points marks exactly one, the adversary has to name it. -/
noncomputable def searchGame {M : Model (Fin 4) fun _ => Bool} (A : M.Prog (Fin 4)) : M.Prog Bool := do
  let b ← A
  let H ← hon (readAll Comp.ask Finset.univ.toList)
  pure (decide (∀ m, H = marks m → b = m))

theorem eval_readAll_univ (H : Fin 4 → Bool) :
    (readAll Comp.ask Finset.univ.toList : Comp _ (fun _ => Bool) _).eval H = PMF.pure H := by
  obtain ⟨H', e, h⟩ := eval_readAll_mem (R := fun _ => Bool) H Finset.univ.toList
  rw [e, funext fun x => h x (by simp)]

/-- One quantum query never loses. -/
theorem grover_qrom :
    (qrom _ (kickReg (Fin 4))).run (searchGame (kickThen groverI)) = PMF.pure true := by
  rw [qrom_run_den, Sylvanite.out, lazy_eq_eager_unif,
    ← PMF.bind_const (PMF.uniformOfFintype (Fin 4 → Bool)) (PMF.pure true)]
  congr 1
  funext H
  have e : (den Comp.ask (searchGame (M := qrom _ (kickReg (Fin 4))) (kickThen groverI))).eval H =
      ((den Comp.ask (kickThen groverI)).eval H).map fun b => decide (∀ m, H = marks m → b = m) := by
    simp only [den, searchGame, Comp.eval_map]
    erw [Comp.sim_bind, Comp.eval_bind, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun a => ?_)
    erw [Comp.sim_bind, sim_step_liftR, Comp.eval_bind, Comp.eval_map, eval_readAll_univ,
      PMF.pure_map, PMF.pure_bind]
    exact PMF.pure_map _ _
  rw [e]
  by_cases h : ∃ m, H = marks m
  · obtain ⟨m, rfl⟩ := h
    rw [grover_quantum, PMF.pure_map]
    congr 1
    exact decide_eq_true fun m' e => by simpa [marks] using congrFun e m
  · simp only [not_exists] at h
    simp only [h, false_imp_iff, implies_true, decide_true]
    exact PMF.map_const _ _

/-- One classical query loses with probability at least one eighth. -/
theorem grover_rom {A : (rom (Fin 4) fun _ => Bool).Prog (Fin 4)}
    (h : A.Cost (Sum.elim Empty.elim fun _ => 1) 1) : 1 / 8 ≤ (rom _ _).run (searchGame A) false := by
  let g : ∀ q : Empty ⊕ Fin 4, Comp (Fin 4) (fun _ => Bool) (SumR Empty.elim (fun _ => Bool) q) := fun
    | .inl e => e.elim
    | .inr q => Comp.ask q
  have run : (rom _ _).run (searchGame A) =
      (PMF.uniformOfFintype (Fin 4 → Bool)).bind (Comp.subst g (searchGame A)).eval := by
    rw [← lazy_eq_eager_unif]
    erw [Comp.run_subst]
    refine (PMF.pure_bind _ _).trans (congrArg _ (congrFun (congrFun (congrArg _ ?_) _) []))
    funext q s
    rcases q with e | q
    · exact e.elim
    · exact (Comp.run_ask _ _ _).symm
  have hc := grover_classical (c := Comp.subst g A) (Comp.Cost.subst (fun q => by
    rcases q with e | q
    exacts [e.elim, Comp.Cost.ask _]) h)
  set p := fun H => (Comp.subst g A).eval H with hp
  have ev : ∀ H, (Comp.subst g (searchGame A)).eval H =
      (p H).map fun b => decide (∀ m, H = marks m → b = m) := fun H => by
    simp only [searchGame]
    erw [Comp.subst_bind, Comp.eval_bind]
    refine congrArg _ (funext fun a => ?_)
    erw [Comp.subst_bind, Comp.subst_subst, Comp.subst_ask_id, Comp.eval_bind, eval_readAll_univ,
      PMF.pure_bind]
    rfl
  have inj : Function.Injective marks := fun m m' e => by simpa [marks] using congrFun e m
  have one : ∀ m, (Comp.subst g (searchGame A)).eval (marks m) false + p (marks m) m = 1 := fun m => by
    have := Privacy.Pr_add_not (p (marks m)) (· ≠ m)
    rw [ev, ← this]
    congr 1
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1; ext b; simp [inj.eq_iff]
    · rw [← PMF.toOuterMeasure_apply_singleton]; congr 1; ext b; simp
  have h2 : ∑ m, p (marks m) m ≤ 2 := by
    simp only [Ex, tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum, Fintype.card_fin] at hc
    rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff (by simp) (by simp)] at hc
    refine hc.trans (le_of_eq ?_)
    rw [show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc, one_div,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have h3 : 2 ≤ ∑ m, (Comp.subst g (searchGame A)).eval (marks m) false := by
    refine ENNReal.le_of_add_le_add_right (a := 2) (by simp) ?_
    calc (2 : ℝ≥0∞) + 2 = ∑ m : Fin 4, 1 := by simp; norm_num
      _ = _ := Finset.sum_congr rfl fun m _ => (one m).symm
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add le_rfl h2
  rw [run, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  have h4 := Finset.sum_le_sum_of_subset (f := fun H => (Comp.subst g (searchGame A)).eval H false)
    (Finset.subset_univ (Finset.univ.image marks))
  rw [Finset.sum_image inj.injOn] at h4
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (h3.trans h4) _)
  rw [show Fintype.card (Fin 4 → Bool) = 8 * 2 by simp, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp), mul_assoc, Nat.cast_ofNat, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, one_div]

/-- A superposition query sees programmed values: after the oracle is programmed to mark `m`, one
query finds `m`. -/
theorem query_sees_prog (m : Fin 4) :
    law (inGame (progP 0 (marks m 0)) >>= fun _ => inGame (progP 1 (marks m 1)) >>= fun _ =>
      inGame (progP 2 (marks m 2)) >>= fun _ => inGame (progP 3 (marks m 3)) >>= fun _ =>
      toGame (kickThen groverI)) = PMF.pure m := by
  have e : law (M := kickReg (Fin 4)) (R := fun _ => Bool) (.pure m : Game _ _ (Fin 4)) =
      PMF.pure m := PMF.pure_map _ _
  rw [← e]
  refine law_congr fun H => ?_
  have k := lawAt_toGame (kickThen groverI) (marks m)
  rw [← eval_den, grover_quantum] at k
  have u : Function.update (Function.update (Function.update (Function.update H 0 (marks m 0)) 1
      (marks m 1)) 2 (marks m 2)) 3 (marks m 3) = marks m := by
    funext x; fin_cases x <;> simp
  refine Eq.trans ?_ (k.trans (PMF.pure_map Prod.fst (m, (kickReg (Fin 4)).init, H)).symm)
  rw [← congrArg (lawAt _) u]
  simp [lawAt, inGame, progP, Comp.ask, stepAt, tabP, PMF.pure_map]

end Sylvanite.Quantum
