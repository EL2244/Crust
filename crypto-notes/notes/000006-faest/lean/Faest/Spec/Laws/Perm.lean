import Faest.Spec.QProb
/-! A gate that swaps basis states in pairs does not increase the length. -/
namespace Faest.Laws
open Prog

theorem sumFin_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  rw [funext h]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih, Rat.add_zero]

theorem sumFin_add (n : Nat) (f g : Fin n → Rat) : sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp only [sumFin, Rat.add_zero]
  | succ n ih => simp only [sumFin, ih]; grind

theorem sumFin_comm (n m : Nat) (f : Fin n → Fin m → Rat) :
    sumFin n (fun i => sumFin m (f i)) = sumFin m fun j => sumFin n fun i => f i j := by
  induction n with
  | zero => simp only [sumFin, sumFin_zero]
  | succ n ih => simp only [sumFin, ih, sumFin_add]

theorem sumFin_single (n : Nat) (a : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    simp only [sumFin]
    cases a using Fin.lastCases with
    | last =>
      have : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => Fin.ne_of_lt i.castSucc_lt_last
      simp only [this, ite_false, ite_true, sumFin_zero, Rat.zero_add]
    | cast a =>
      have : Fin.last n ≠ a.castSucc := (Fin.ne_of_lt a.castSucc_lt_last).symm
      simp only [Fin.castSucc_inj, this, ite_false, Rat.add_zero]
      exact ih a fun i => f i.castSucc

theorem apply_perm {d : Nat} (π : Fin d → Fin d) (ψ : QState d) :
    applyGate (fun i w => if w = π i then 1 else 0) ψ = fun i => ψ (π i) := by
  funext i
  rw [← sumFin_single d (π i) ψ]
  exact sumFin_congr fun w => by split <;> simp only [*, ite_true, ite_false, Rat.one_mul, Rat.zero_mul]

theorem perm_short {d : Nat} {π : Fin d → Fin d} (h : ∀ w, π (π w) = w) (ψ : QState d) :
    qnorm (applyGate (fun i w => if w = π i then 1 else 0) ψ) ≤ qnorm ψ := by
  rw [apply_perm]
  refine Std.le_of_eq ?_
  unfold qnorm
  calc sumFin d (fun i => ψ (π i) * ψ (π i))
      = sumFin d fun i => sumFin d fun w => if w = π i then ψ w * ψ w else 0 :=
        sumFin_congr fun i => (sumFin_single d (π i) fun w => ψ w * ψ w).symm
    _ = sumFin d fun w => sumFin d fun i => if i = π w then ψ w * ψ w else 0 := by
        rw [sumFin_comm]
        refine sumFin_congr fun w => sumFin_congr fun i => ?_
        have : w = π i ↔ i = π w := ⟨fun e => by rw [e, h], fun e => by rw [e, h]⟩
        simp only [this]
    _ = _ := sumFin_congr fun w => sumFin_single d (π w) fun _ => ψ w * ψ w

end Faest.Laws
