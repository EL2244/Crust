import Potluck.Spec.QuantumQubit
/-! The two gates of the one-qubit test do not lengthen a state. -/
namespace Faest.Quantum
open Prog (sumFin)
variable {d : Nat}

@[simp] theorem qubit_join (b) (v : Fin d) : qubit (join b v) = b := by
  cases b <;> simp [qubit, join]
@[simp] theorem rest_join (b) (v : Fin d) : rest (join b v) = v := by
  apply Fin.ext; have := v.isLt; cases b <;> simp [rest, join] <;> omega
@[simp] theorem join_rest (w : Fin (d + d)) : join (qubit w) (rest w) = w := by
  apply Fin.ext; simp only [rest, join, qubit]; grind

theorem sumFin_mono : ∀ {n} {f g : Fin n → Rat}, (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Rat.le_refl
  | n + 1, f, g, h => by
    have := sumFin_mono (f := fun i => f i.castSucc) (g := fun i => g i.castSucc) fun _ => h _
    have := h (Fin.last n)
    simp only [sumFin]; grind

theorem sumFin_add : ∀ {n} (f g : Fin n → Rat), sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp only [sumFin]; grind
  | n + 1, f, g => by simp only [sumFin, sumFin_add]; grind

theorem sumFin_zero : ∀ n, sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumFin, sumFin_zero]; grind

theorem sumFin_single : ∀ {n} (v : Fin n) (f : Fin n → Rat), sumFin n (fun u => if v = u then f u else 0) = f v
  | n + 1, v, f => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp only [sumFin, Fin.ne_of_gt (Fin.castSucc_lt_last _), ite_false, ite_true, sumFin_zero]; grind
    · simp only [sumFin, Fin.castSucc_inj, Fin.ne_of_lt (Fin.castSucc_lt_last _), ite_false,
        sumFin_single v fun u => f u.castSucc]; grind

theorem sumFin_append (a : Nat) : ∀ (b : Nat) (f : Fin (a + b) → Rat),
    sumFin (a + b) f = sumFin a (fun i => f (i.castAdd b)) + sumFin b fun i => f (i.natAdd a)
  | 0, f => by simp only [sumFin]; exact (Rat.add_zero _).symm
  | b + 1, f => by
    show sumFin (a + b) (fun i => f i.castSucc) + f (Fin.last _) = _
    rw [sumFin_append a b, Rat.add_assoc]; rfl

theorem sumFin_join (f : Fin (d + d) → Rat) :
    sumFin (d + d) f = sumFin d fun v => f (join false v) + f (join true v) := by
  rw [sumFin_append, sumFin_add]; rfl

theorem onRest_join (b U) (ψ : QState (d + d)) (v) :
    applyGate (onRest U) ψ (join b v) = applyGate U (fun u => ψ (join b u)) v := by
  simp only [applyGate]; rw [sumFin_join]
  congr 1; funext u
  cases b <;> simp [onRest] <;> grind

theorem reflect_join (b) (v : Fin d) (ψ : QState (d + d)) : applyGate reflect ψ (join b v) =
    if b then 4 / 5 * ψ (join false v) - 3 / 5 * ψ (join true v) else 3 / 5 * ψ (join false v) + 4 / 5 * ψ (join true v) := by
  rw [← sumFin_single v fun v =>
    if b then 4 / 5 * ψ (join false v) - 3 / 5 * ψ (join true v) else 3 / 5 * ψ (join false v) + 4 / 5 * ψ (join true v)]
  simp only [applyGate]; rw [sumFin_join]
  congr 1; funext u
  by_cases h : v = u <;> cases b <;> simp [reflect, h] <;> grind

theorem onRest_short {U : Fin d → Fin d → Rat} (h : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) (ψ) :
    qnorm (applyGate (onRest U) ψ) ≤ qnorm ψ := by
  have h0 := h fun u => ψ (join false u)
  have h1 := h fun u => ψ (join true u)
  simp only [qnorm] at *
  rw [sumFin_join, sumFin_join, sumFin_add, sumFin_add]
  simp only [onRest_join]; grind

theorem reflect_short (ψ : QState (d + d)) : qnorm (applyGate reflect ψ) ≤ qnorm ψ := by
  simp only [qnorm]; rw [sumFin_join, sumFin_join]
  refine sumFin_mono fun v => ?_
  simp only [reflect_join, Bool.false_eq_true, ite_false, ite_true]; grind

end Faest.Quantum
