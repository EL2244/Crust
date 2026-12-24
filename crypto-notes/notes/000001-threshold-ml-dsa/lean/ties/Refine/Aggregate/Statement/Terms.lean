import Aggregate.Outer.Statement.Constraints

/-! # Lists of terms, and the points at which parts of a list are read -/

namespace Refine.Aggregate.Terms
open Aggregate.Iop
/-- A run: the pairs (r0 + sr i, c0 + sc i) for i below len. -/
structure Run where
  (r0 sr c0 sc len : ℕ)
deriving DecidableEq
/-- A term: a type code, a template, a run and a coefficient. -/
structure Term (E : Type) where
  (ty tpl : ℕ)
  run : Run
  coef : E
/-- A template: its row bits rb and its entries (sel, r, c, e). -/
structure Template (E : Type) where
  rb : ℕ
  entries : List (ℕ × ℕ × ℕ × E)
/-- A list: the stack's MU, M and lty, the types (mu, m, rb), the templates and the terms. -/
structure TermList (E : Type) where
  (MU M lty : ℕ)
  types : List (ℕ × ℕ × ℕ)
  tpls : List (Template E)
  terms : List (Term E)
variable {E : Type} [Field E]
/-- The template of a term, or the empty one of rb 0 if the index is out of range. -/
def TermList.tplOf (L : TermList E) (t : Term E) : Template E := L.tpls.getD t.tpl ⟨0, []⟩
/-- An entry (sel, r, c, e) of a template weighs eq(P_sel, sel) eq(P_row low, r)
eq(P_col low, c) e. -/
def TermList.tplValue (L : TermList E) (p : Template E) (P : ℕ → E) : E :=
  (p.entries.map fun x => eqv 2 (drop (L.MU + L.M) P) x.1 * eqv p.rb (drop L.MU P) x.2.1 *
    eqv 6 P x.2.2.1 * x.2.2.2).sum
/-- The high weights of a run: eq(P_row high, r0 + sr i) eq(P_col high, c0 + sc i), summed. -/
def TermList.runValue (L : TermList E) (rb : ℕ) (r : Run) (P : ℕ → E) : E :=
  ((List.range r.len).map fun i => eqv (L.M - rb) (drop (L.MU + rb) P) (r.r0 + r.sr * i) *
    eqv (L.MU - 6) (drop 6 P) (r.c0 + r.sc * i)).sum
/-- One term's value: eq(P_ty, ty) coef, times its template's value and its run's value. -/
def TermList.termValue (L : TermList E) (t : Term E) (P : ℕ → E) : E :=
  eqv L.lty (drop (L.MU + L.M + 2) P) t.ty * t.coef * L.tplValue (L.tplOf t) P *
    L.runValue (L.tplOf t).rb t.run P
/-- The list's value at P, the sum over its terms. -/
def TermList.value (L : TermList E) (P : ℕ → E) : E := (L.terms.map fun t => L.termValue t P).sum
/-- The last row and the last column of a run, which must lie in the high tables. -/
def Run.lastRow (r : Run) : ℕ := r.r0 + r.sr * (r.len - 1)
def Run.lastCol (r : Run) : ℕ := r.c0 + r.sc * (r.len - 1)
/-- The tests on a list's form: the stack's bounds, each template's row bits and entries, and each term's type,
template and run. -/
def TermList.Formed (L : TermList E) : Prop :=
  6 ≤ L.MU ∧ L.MU ≤ 29 ∧ 6 ≤ L.M ∧ L.M ≤ 30 ∧ L.lty ≤ 16 ∧
  (∀ p ∈ L.tpls, (p.rb = 5 ∨ p.rb = 6) ∧
    ∀ x ∈ p.entries, x.1 < 4 ∧ x.2.1 < 2 ^ p.rb ∧ x.2.2.1 < 64) ∧
  ∀ t ∈ L.terms, t.ty < L.types.length ∧ t.tpl < L.tpls.length ∧ 1 ≤ t.run.len ∧
    t.run.lastRow < 2 ^ (L.M - (L.tplOf t).rb) ∧ t.run.lastCol < 2 ^ (L.MU - 6) ∧
    t.run.len ≤ 2 ^ 30
end Refine.Aggregate.Terms

namespace Refine.Aggregate.Terms
variable {α β : Type}
/-- The coordinate of the stack that coordinate k of the regrouped point reads. -/
def laneIx (mu m b k : ℕ) : ℕ :=
  if k < 6 then k else if k < mu - b + 5 then k + b
  else if k < mu - b + (m - b) + 2 then k + 2 * b
  else if k < mu - b + (m - b) + 2 + b then mu + 5 + (k - (mu - b + (m - b) + 2))
  else 6 + (k - (mu - b + (m - b) + 2) - b)
/-- The point of the list that is regrouped by b bits. -/
def lanePt (mu m b : ℕ) (P : ℕ → α) : ℕ → α := fun k => P (laneIx mu m b k)
/-- The coordinate of the stack that free coordinate k reads. -/
def freeIx (MU M cols k : ℕ) : ℕ :=
  if k < cols then k else if k < cols + 18 then MU + (k - cols) else MU + M + (k - cols - 18)
/-- The free coordinates of a point, from the lowest up. -/
def freePt (MU M cols : ℕ) (P : ℕ → α) : ℕ → α := fun k => P (freeIx MU M cols k)
end Refine.Aggregate.Terms
