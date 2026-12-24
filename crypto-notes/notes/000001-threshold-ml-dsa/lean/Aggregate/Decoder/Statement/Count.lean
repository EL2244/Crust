import Mathlib

/-!
# Routines whose field products are counted

A routine of type Run K α asks for each field product by the step mul. Its cost is the number of
these steps when each is answered by the true product. Only products are counted. Sums, tests of
equality and moves of list entries are free, and the type does not bound them. So a reader checks
three things in each routine: that its variables give K no product, that no loop runs over the
elements of K, and that no heavy work is done on other types. Run records the steps. The algorithm is the do text read with a counter, as
Run.cost defines it.
-/

namespace Aggregate.Counted

/-- A routine that ends with a value in α, or asks for the product a b and goes on with it. -/
inductive Run (K α : Type) : Type
  | done : α → Run K α
  | ask : K → K → (K → Run K α) → Run K α

namespace Run

variable {K α β : Type}

/-- Run x, then f on its value. -/
def bind : Run K α → (α → Run K β) → Run K β
  | done a, f => f a
  | ask a b k, f => ask a b fun c => (k c).bind f

instance : Monad (Run K) where
  pure := done
  bind := bind

/-- The value of the routine when each product is answered truly. -/
def val [Mul K] : Run K α → α
  | done a => a
  | ask a b k => (k (a * b)).val

/-- The number of products that this run asks for. -/
def cost [Mul K] : Run K α → ℕ
  | done _ => 0
  | ask a b k => (k (a * b)).cost + 1

end Run

variable {K α β : Type}

/-- One field product. -/
def mul (a b : K) : Run K K := .ask a b .done

/-- Run f on each item of a list, in order. -/
def each (f : α → Run K β) : List α → Run K (List β)
  | [] => pure []
  | a :: l => do
      let b ← f a
      let r ← each f l
      pure (b :: r)

end Aggregate.Counted
