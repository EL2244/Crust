import Aggregate.Decoder.Statement.Count

/-! # Routines whose field products are counted: values and costs of composed routines -/

namespace Aggregate.Counted

variable {K α β : Type} [Mul K]

@[simp] theorem val_pure (a : α) : (pure a : Run K α).val = a := rfl
@[simp] theorem cost_pure (a : α) : (pure a : Run K α).cost = 0 := rfl
@[simp] theorem val_mul (a b : K) : (mul a b).val = a * b := rfl
@[simp] theorem cost_mul (a b : K) : (mul a b).cost = 1 := rfl

@[simp] theorem val_bind (x : Run K α) (f : α → Run K β) : (x >>= f).val = (f x.val).val := by
  show (x.bind f).val = _
  induction x with
  | done a => rfl
  | ask a b k ih => exact ih (a * b)

@[simp] theorem cost_bind (x : Run K α) (f : α → Run K β) :
    (x >>= f).cost = x.cost + (f x.val).cost := by
  show (x.bind f).cost = _
  induction x with
  | done a => exact (Nat.zero_add _).symm
  | ask a b k ih =>
    show ((k (a * b)).bind f).cost + 1 = (k (a * b)).cost + 1 + (f (k (a * b)).val).cost
    rw [ih]; omega

@[simp] theorem val_each (f : α → Run K β) (l : List α) :
    (each f l).val = l.map fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [each, ih]

@[simp] theorem cost_each (f : α → Run K β) (l : List α) :
    (each f l).cost = (l.map fun a => (f a).cost).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [each, ih]

end Aggregate.Counted
