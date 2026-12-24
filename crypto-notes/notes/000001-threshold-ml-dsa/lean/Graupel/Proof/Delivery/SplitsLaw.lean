import Graupel.Proof.Delivery.Plan
import Graupel.Proof.Top.NumCap
/-! # Graupel: the generator's ideal game as a law of draws -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

variable {Q S α β : Type} {R : Q → Type}
/-- The law of a program's result when each call x is answered by a draw from a x. -/
def lawBy (a : (x : Q) → PMF (R x)) : Prog Q R α → PMF α
  | .ret v => .pure v
  | .draw p k => p.bind fun b => lawBy a (k b)
  | .ask x k => (a x).bind fun r => lawBy a (k r)
variable (a : (x : Q) → PMF (R x))
theorem lawBy_pure (v : α) : lawBy a (pure v : Prog Q R α) = .pure v := rfl
theorem lawBy_bind (p : Prog Q R α) (f : α → Prog Q R β) : lawBy a (p >>= f) = (lawBy a p).bind fun v => lawBy a (f v) := by
  induction p with
  | ret v => exact (PMF.pure_bind v fun v => lawBy a (f v)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (a x).bind (funext ih)).trans (PMF.bind_bind ..).symm
theorem lawBy_sample (p : PMF α) : lawBy a (sample p : Prog Q R α) = p := PMF.bind_pure p
theorem lawBy_call (x : Q) : lawBy a (call x : Prog Q R (R x)) = a x := PMF.bind_pure (a x)
theorem lawBy_each (n : ℕ) (f : Fin n → Prog Q R α) : lawBy a (each n f) = each n fun i => lawBy a (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show lawBy a (f 0 >>= fun b => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons b w : Fin (n + 1) → α)) =
      (lawBy a (f 0)).bind fun b => (each n fun i => lawBy a (f i.succ)).bind fun w => PMF.pure (Fin.cons b w : Fin (n + 1) → α)
    rw [lawBy_bind]
    congr 1; funext b
    rw [lawBy_bind, ih]; rfl

/-- A run with no oracles of its own, whose calls are answered by fresh draws, has the law lawBy. -/
theorem lazy_served {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (answer : S → (x : Q) → PMF (R x)) (D : Prog Q R α)
    (s : S) (T : (z : Z) → Option (V z)) :
    lazy ν ((D.serve (fun x s => (·, s) <$> sample (answer s x)) s) >>= fun r => pure r.1) T = lawBy (answer s) D := by
  induction D with
  | ret v => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact congrArg (answer s x).bind (funext ih)
theorem calls_sample_bind {o : Q → Bool} {n : ℕ} (p : PMF β) (k : β → Prog Q R α) (h : ∀ b, Law.Calls o (k b) n) :
    Law.Calls o (sample p >>= k) n := fun b _ => h b
/-- The reduction to the generator asks eight times. -/
theorem asks_toGenerator {E : Evaluator} (t : Task) (a : Attempt) : Asks (toGenerator (E := E) t a) (2 ^ 64) := by
  refine Law.calls_mono (n := 8 * 1 + 0) ?_ (by norm_num)
  unfold toGenerator
  refine Quantum.calls_bind_add (Quantum.calls_each fun _ => ⟨by simp, fun _ => trivial⟩) fun blocks => ?_
  refine calls_sample_bind _ _ fun s => calls_sample_bind _ _ fun Γ => calls_sample_bind _ _ fun A => ?_
  refine calls_sample_bind _ _ fun pick => calls_sample_bind _ _ fun u => calls_sample_bind _ _ fun u' => ?_
  exact calls_sample_bind _ _ fun P => trivial
/-- The answer of the generator's ideal game. -/
def idealAnswer : PMF (Streams × PlainBlock) :=
  (unif Streams).bind fun α => ((unif Residues).map fun φ j t π => stepMaps π (φ j t π)).map (α, ·)
/-- The chance of the reduction in the ideal game is the chance of true under its law, with each call drawn afresh. -/
theorem genIdeal_eq (E : Evaluator) (t : Task) (a : Attempt) :
    genIdeal E t a = (lawBy (fun _ => idealAnswer) (toGenerator (E := E) t a) true).toReal := by
  unfold genIdeal generator
  rw [Graupel.capped_chance _ _ (asks_toGenerator t a), Proof.Sign.asked, Hop.chance_on]
  simp only [Bool.false_eq_true, if_false]
  congr 1
  calc _ = ((unif GeneratorSeed).bind fun K => lawBy (fun _ : Unit => idealAnswer) (toGenerator (E := E) t a)) true :=
        congrArg (· true) (congrArg (unif GeneratorSeed).bind
          (funext fun K => lazy_served (fun e : Empty => e.elim) (fun _ _ => idealAnswer) (toGenerator (E := E) t a) K _))
    _ = _ := by rw [PMF.bind_const]
end Graupel.Luck.Ideal
