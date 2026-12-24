import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Proof.Math.Oracle.Bets
import Sylvanite.Proof.Math.Sampler.Basic
import Sylvanite.Spec.Lemmas.Math.Oracle.Bridge
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Oracle.Bridge
/-!
Lemmas for the typed view of one random oracle on strings: the simulator keeps costs and query bounds, and on a fixed
function a typed query reads its strings.
-/
open PMF
namespace Sylvanite
open Privacy

namespace Bridge
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)
variable [DecidableEq Bq] [DecidableEq Q] [Fintype A] [Nonempty A]

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- The simulator keeps cost bounds: it asks at most one typed query for a typed query or an encoded string, and
none otherwise. -/
theorem raise_cost {α} {w : Bq ⊕ Q → ℕ} {w' : Q → ℕ} (h : ∀ q, w' q ≤ w (.inr q))
    (h' : ∀ q i, w' q ≤ w (.inl (β.enc ⟨q, i⟩))) {c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α} {n : ℕ}
    (hc : c.Cost w n) (t : β.Tab) : (c.sim β.raise t).Cost w' n := by
  refine Comp.Cost.sim (fun x s => ?_) hc t
  rcases x with b | q
  · cases hd : β.dec b with
    | none =>
      simp only [raise, hd]
      exact .sample _ _ _ fun _ => .pure _ _
    | some x =>
      obtain ⟨q, i⟩ := x
      obtain rfl := β.dec_eq_some hd
      simp only [raise, hd]
      exact (Comp.Cost.query q _ 0 fun _ => .sample _ _ _ fun _ => .pure _ _).mono (h' q i)
  · exact (Comp.Cost.query q _ 0 fun _ => .pure _ _).mono (h q)

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem raise_qbound {α} {c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α} {n : ℕ} (hc : c.QBound n)
    (t : β.Tab) : (c.sim β.raise t).QBound n :=
  β.raise_cost (fun _ => le_rfl) (fun _ _ => le_rfl) hc t

omit [DecidableEq Bq] [DecidableEq Q] [Fintype A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- On a fixed function, a typed query reads its strings. -/
theorem eval_read (O : Bq → A) (q : Q) :
    (β.read q).eval O = PMF.pure (β.split q fun i => O (β.enc ⟨q, i⟩)).1 := by
  have : ∀ is, (β.readList q is).eval O =
      PMF.pure fun j => if j ∈ is then O (β.enc ⟨q, j⟩) else Classical.arbitrary A := by
    intro is
    induction is with
    | nil => simp [readList]
    | cons i is ih =>
      simp only [readList, Comp.eval_query, Comp.eval_map, ih, PMF.pure_map]
      congr 1; funext j
      by_cases e : j = i
      · subst e; simp
      · simp [Function.update, e]
  simp [read, this, PMF.pure_map]

end Bridge

end Sylvanite
