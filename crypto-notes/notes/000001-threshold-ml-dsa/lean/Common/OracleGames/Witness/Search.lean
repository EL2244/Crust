import Common.OracleGames.Proof.SearchTop
import Common.Prog
import Common.Oracle
/-! # A witness and controls for the bound on Search -/
noncomputable section
namespace Common.Search
open Classical Function
open scoped ENNReal

/-- One point with a uniform bit. The other oracle gives a bit, which is the rare value. -/
def target : Game Unit (fun _ : Unit => Bool) fun _ : Unit => Bool :=
  ⟨.pure (), fun _ => unif Bool, fun _ => unif Bool, fun _ _ => .ask () fun v => .ret {v}⟩
def once : Player Unit (fun _ : Unit => Bool) fun _ : Unit => Bool := fun _ => .ask (.look ()) fun _ => .ret ()
/-- once meets the premises with n = 1 and ε = 1/2, and it wins with chance 1/2, which is the bound. -/
def Witness : Prop := target.Ok (fun _ => 2⁻¹) ∧ (∀ w, Law.Calls (fun c => !c matches .other _) (once w) 1) ∧
  chance target once = 2⁻¹
/-- Two points with uniform values in Fin 5. The rare set is drawn anew at each test: 0 alone or 1 alone. -/
def drawn : Game Unit (fun _ : Empty => Unit) fun _ : Bool => Fin 5 :=
  ⟨.pure (), fun _ => .pure (), fun _ => unif (Fin 5), fun _ _ => .draw (unif Bool) fun b => .ret {if b then 1 else 0}⟩
/-- The value is neither 0 nor 1. -/
def far (y : Fin 5) : Bool := y != 0 && y != 1
/-- It looks at one point, and looks there again if the value is 0 or 1, or else at the other point. -/
def twice : Player Unit (fun _ : Empty => Unit) fun _ : Bool => Fin 5 := fun _ =>
  .ask (.look false) fun y => .ask (.look (far y)) fun _ => .ret ()
/-- With n = 0 or ε = 1/4 a premise and the bound fail for once. A rare set that draws meets the other premises with
n = 2 and ε = 1/5, and the bound fails for twice. -/
def Controls : Prop := ¬ Law.Calls (fun c => !c matches .other _) (once ()) 0 ∧ ¬ target.Ok (fun _ => 4⁻¹) ∧
  (0 : ℕ) * ∑' w, target.ω w * 2⁻¹ < chance target once ∧ (1 : ℕ) * ∑' w, target.ω w * 4⁻¹ < chance target once ∧
  (∀ w x, Leaves (fun A => (drawn.μ x).toOuterMeasure A ≤ 5⁻¹) (drawn.rare w x)) ∧
  (∀ w, Law.Calls (fun c => !c matches .other _) (twice w) 2) ∧
  (2 : ℕ) * ∑' w, drawn.ω w * 5⁻¹ < chance drawn twice

theorem one_value {Y : Type} [Fintype Y] [Nonempty Y] (y : Y) :
    (unif Y).toOuterMeasure {y} = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
theorem chance_once : chance target once = 2⁻¹ := by
  have key (ν : (c : Unit ⊕ Unit) → PMF (Both (fun _ : Unit => Bool) (fun _ : Unit => Bool) c))
      (h1 : ν (.inl ()) = unif Bool) (h2 : ν (.inr ()) = unif Bool) :
      lazy ν (.draw (.pure ()) fun _ => .ask (.inr ()) fun y => .ask (.inl ()) fun v => .ret (y == v)) (fun _ => none)
        true = 2⁻¹ := by
    simp [lazy, tsum_fintype, h1, h2, ← mul_assoc, ENNReal.mul_inv_cancel]
  unfold chance
  refine (congrArg (fun p => lazy _ p (fun _ => none) true) (?_ : _ = .draw (.pure ()) fun _ =>
    .ask (.inr ()) fun y => .ask (.inl ()) fun v => .ret (y == v))).trans (key _ rfl rfl)
  refine congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.ask _) (funext fun y =>
    congrArg (Prog.ask _) (funext fun v => ?_)))
  cases y <;> cases v <;> simp [Prog.bind, Prog.serve, List.anyM, pure]
theorem witness : Witness :=
  ⟨fun _ _ => ⟨fun _ => trivial, fun v => (one_value v).trans_le (by simp)⟩, fun _ => by simp [once, Law.Calls], chance_once⟩
theorem chance_twice : (chance drawn twice).toReal = 21 / 50 := by
  have key (ν : (c : Empty ⊕ Bool) → PMF (Both (fun _ : Empty => Unit) (fun _ : Bool => Fin 5) c))
      (h : ∀ x, ν (.inr x) = unif (Fin 5)) :
      (lazy ν (.draw (.pure ()) fun _ => .ask (.inr false) fun y => .ask (.inr (far y)) fun y' =>
        .draw (unif Bool) fun b => if y' = if b then 1 else 0 then .ret true else .draw (unif Bool) fun b' =>
          .ret (decide (y = if b' then 1 else 0))) (fun _ => none) true).toReal = 21 / 50 := by
    have e : far 0 = false ∧ far 1 = false ∧ far 2 = true ∧ far 3 = true ∧ far 4 = true := by decide
    simp [lazy, tsum_fintype, h, Fin.sum_univ_five, e]
    rw [e.1, e.2.1]
    simp [lazy, tsum_fintype]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  unfold chance
  refine (congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (?_ : _ = .draw (.pure ()) fun _ =>
    .ask (.inr false) fun y => .ask (.inr (far y)) fun y' => .draw (unif Bool) fun b =>
      if y' = if b then 1 else 0 then .ret true else .draw (unif Bool) fun b' =>
        .ret (decide (y = if b' then 1 else 0)))).trans (key _ fun _ => rfl)
  refine congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.ask _) (funext fun y =>
    congrArg (Prog.ask _) (funext fun y' => congrArg (Prog.draw _) (funext fun b => ?_))))
  by_cases e : y' = if b then 1 else 0
  · simp [e, bind, Prog.bind, Prog.serve, pure]
  · simp only [e, Prog.bind, Prog.serve, comp_apply, Set.mem_singleton_iff, decide_false, if_false]
    refine congrArg (Prog.draw _) (funext fun b' => ?_)
    by_cases e' : y = if b' then 1 else 0 <;> simp [e', Prog.bind, Prog.serve, List.anyM, pure]
theorem controls : Controls := by
  refine ⟨by simp [once, Law.Calls], fun h => ?_, by simp [chance_once], ?_,
    fun _ _ b => (one_value _).trans_le (by simp), fun _ => by simp [twice, Law.Calls], ?_⟩
  · have := (one_value true).symm.trans_le ((h () ()).2 true)
    rw [ENNReal.inv_le_inv] at this
    norm_num at this
  · rw [chance_once, ENNReal.tsum_mul_right, PMF.tsum_coe]
    simp only [Nat.cast_one, one_mul, ENNReal.inv_lt_inv]; norm_num
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, ← ENNReal.toReal_lt_toReal (by finiteness)
      (show chance drawn twice ≠ ⊤ from PMF.apply_ne_top _ _), chance_twice]
    norm_num
end Common.Search
