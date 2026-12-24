import Quantum.Lift.Proof.Serve
import Quantum.Lift.Proof.Gains
import Quantum.Witness.GroverTop
/-! # Witnesses and controls for the lift -/
noncomputable section
namespace Quantum.LiftWitness
open Classical Common
open scoped ENNReal

/-- An environment that counts oracle calls (`inl`) and tells the count on request (`inr`). -/
def counting : Env (Unit ⊕ Unit) (Two (fun _ => Unit) fun _ => ℕ) :=
  ⟨ℕ, .pure 0, fun | .inl _, n => .pure ((), n + 1) | .inr _, n => .pure (n, n)⟩
/-- A control: an environment that logs queries is no mixture of tables. -/
def LogsFail : Prop := ¬ Tabled counting Sum.isLeft
/-- No algorithm with one classical query and no layer acts on tables as Deutsch's algorithm does with one query. -/
def OneQuery : Prop := Wit.deutsch.Usual (fun _ => true) (fun _ r => r) 1 1 0 ∧
  ∀ (B : Attacker Unit (Fin 2) (fun _ => ZMod 2) (ZMod 2)) ok, B.Meets (fun _ => true) ok 0 0 1 →
    ¬ SameOnTables (fun _ => true) (Wit.deutsch.shadow ()) (B.shadow ())
/-- A control: a reduction that does not run its adversary does not lift, whatever it computes. -/
def NeedsRun : Prop := ∀ (I J Q G α β : Type) (R : Q → Type) (RG : G → Type) [Nonempty α] (f : J → β) (_ : J)
  (A : Attacker I Q R α) a ok q d n, ¬ Lifts (fun _ j => (pure (f j) : Prog G RG β)) A a ok q d n
/-- A control: a bound with a count of oracle calls among its premises passes `FromGains` and says nothing on Deutsch's
algorithm, which wins each time. -/
def CountsVoid : Prop :=
  let P (A : Unit → Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2)) (_ : Gains) :=
    Law.Calls (fun _ => true) (A ()) 1 → Wit.sums (A ()) = 1 / 2
  FromGains (fun _ => true) P ∧ ForQuantum (fun _ => true) P ∧ Wit.sums (Wit.deutsch.shadow ()) = 1
/-- The host that programs the point 0 to the value `b` and passes the point 1 on. -/
def programs (x : Fin 2) (b : ZMod 2) : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2 × ZMod 2) :=
  if x = 0 then pure (b, b) else (·, b) <$> call x
/-- A reduction that draws `b`, programs it, runs Deutsch's algorithm and subtracts `b`. It makes one query, and it learns the
oracle's value at 1 on each table. -/
def Programmed : Prop :=
  let c : Code Unit (fun _ : Fin 2 => ZMod 2) (ZMod 2) Unit (fun _ : Fin 2 => ZMod 2) (ZMod 2) :=
    ⟨ZMod 2, fun _ => ((), ·) <$> sample (unif (ZMod 2)), programs, fun a b => pure (a - b)⟩
  (Wit.deutsch.inside c).Within (fun _ => true) (Known (fun _ => true) fun _ r => r) 1 1 0 ∧
    Same (c.run Wit.deutsch.shadow ()) ((Wit.deutsch.inside c).shadow ()) ∧ ∀ g, fixed g (c.run Wit.deutsch.shadow ()) = .pure (g 1)

theorem logsFail : LogsFail := fun h => by
  have := Lifting.law_same h (p := .ask (.inl ()) fun _ => .ask (.inr ()) .ret) (p' := .ask (.inr ()) .ret) fun σ g s hs => by
    obtain ⟨r, e⟩ := hs (.inl ()) s rfl
    rw [lawWith, e, PMF.pure_bind]
  have := congrArg (· (0 : ℕ)) this
  simp [Env.law, counting, lawWith, PMF.pure_map] at this
theorem calls_none {S : Regs} {Q α : Type} {R : Q → Type} {t : Tree S Q R α} {o ok q n} (c : t.Caps o ok q 0 n) (ψ) :
    Law.Calls o (t.shadow ψ) n := by
  induction t generalizing n ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) ψ
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r) ψ⟩
  | act m op k ih => exact fun i _ => ih i (c.2 i) _
  | layer l f k ih => exact absurd c.2.2.1 (by simp)
theorem oneQuery : OneQuery := by
  refine ⟨Wit.deutsch_holds.1, fun B _ c same => ?_⟩
  have half := Wit.deutsch_holds.2.2 _ (calls_none (c.2 ()) B.start)
  have one := Wit.deutsch_holds.2.1
  unfold Wit.sums at half one
  rw [← Lifting.law_random] at half one
  rw [Lifting.law_same (Lifting.tabled_random _ _) (Lifting.same_bind same fun _ => Lifting.same_refl _)] at one
  exact absurd (half.symm.trans one) (by simp)
theorem needsRun : NeedsRun := by
  rintro I J Q G α β R RG ⟨a⟩ f j A _ _ _ _ _ ⟨c, e, -⟩
  have := e (fun _ => .draw (.pure ()) fun _ => .ret a) j
  unfold Code.run at this
  cases h : c.first j <;> rw [h] at this <;> cases this
theorem countsVoid : CountsVoid :=
  have all : FromGains (fun _ => true) _ := fun A _ _ => Wit.deutsch_holds.2.2 (A ())
  ⟨all, (Lifting.bothWays _ _ _ _ _ _ all).2, Wit.deutsch_holds.2.1⟩
theorem deutsch_fixed (g : Fin 2 → ZMod 2) : fixed g (Wit.deutsch.shadow ()) = .pure (g 0 + g 1) := by
  have e : fixed g (every (S := Wit.one 2) fun x => .ask x .ret) = .pure g := by
    rw [fixed_eq_law, lawWith_every (v := g) fun x => by simp [lawWith, fixedHost], PMF.pure_map]
  refine (fixed_bind' g _ _).trans ((congrArg (PMF.bind · _) e).trans ((PMF.pure_bind _ _).trans ?_))
  show (born Wit.signs (shift (S := Wit.one 2) {0} g (Wit.first 2))).bind _ = _
  rw [Wit.born_signs, PMF.pure_bind]
  exact congrArg PMF.pure ((by decide : ∀ b : ZMod 2, (if (if b = 1 then (1 : Fin 2) else 0) = 1 then (1 : ZMod 2) else 0) = b) _)
theorem fixed_programs {α : Type} (g : Fin 2 → ZMod 2) (b : ZMod 2) (p : Prog (Fin 2) (fun _ => ZMod 2) α) :
    fixed g (p.serve programs b) = (fixed (fun x => if x = 0 then b else g x) p).map (·, b) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, b) a).symm
  | draw q k ih => simp only [Prog.serve, fixed, ih, PMF.map_bind]
  | ask x k ih =>
    rw [Prog.serve, fixed, ← ih, programs]
    split <;> rfl
theorem programmed : Programmed := by
  unfold Programmed
  intro c
  have own {α : Type} (p : Prog (Fin 2) (fun _ => ZMod 2) α) (b) : Law.Own (fun _ => true) (fun _ => true) programs p b 0 := by
    induction p with
    | ret a => trivial
    | draw q k ih => exact fun c _ => ih c
    | ask x k ih => exact (if_pos rfl).mpr ih
  obtain ⟨w, s⟩ := (Lifting.serve _ Unit _ _ _ _ _ _ Wit.deutsch c _ (fun _ => true) 1 1 0 0 0 0 (fun _ _ _ => own _ _)
    fun _ _ => trivial).2 (fun _ r => r) (fun _ r => r) ⟨Wit.deutsch_holds.1.1, fun i =>
      (Wit.deutsch_holds.1.2 i).mono (fun _ => .inl) le_rfl le_rfl le_rfl⟩ fun x b _ => by
        show (∃ r, programs x b = _) ∨ ∃ y m, _ ∧ programs x b = _ ∧ _
        unfold programs
        split
        · exact .inl ⟨b, rfl⟩
        · exact .inr ⟨x, id, rfl, rfl, fun _ => rfl⟩
  refine ⟨w, s (), fun g => ?_⟩
  · refine Eq.trans (congrArg (unif (ZMod 2)).bind (funext fun b => ?_)) (PMF.bind_const _ _)
    refine (fixed_bind' g ((Wit.deutsch.shadow ()).serve programs b) fun r => pure (r.1 - r.2)).trans ?_
    rw [fixed_programs, deutsch_fixed, PMF.pure_map, PMF.pure_bind]
    simp [fixed, pure]
theorem witnesses : LogsFail ∧ OneQuery ∧ NeedsRun ∧ CountsVoid ∧ Programmed :=
  ⟨logsFail, oneQuery, needsRun, countsVoid, programmed⟩
end Quantum.LiftWitness
