import Quantum.Weak.Statement
/-! # A run with weak tests that reads one query -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Textbook
variable {Q G α σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs} (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The run under the host h with weak tests on the set test, which a classical call in halt ends, up to query i. If
quantum holds, queries are the slots of layers, counted along the run, and slot i is measured before the test. Else
they are the classical calls that c marks. A call is read before
the test on halt, and a slot is read by a measurement of all registers. It outputs the point with the host's state. -/
def pick (quantum : Bool) (c : Q → Bool) (test halt : σ → Q → Prop) (w : ℝ) :
    Tree S Q R α → σ → ℕ → Tree S G RG (Option (Set Q × σ))
  | .ret _, _, _ => .ret none
  | .draw p k, s, i => .draw p fun b => pick quantum c test halt w (k b) s i
  | .ask x k, s, i => if ¬ quantum ∧ c x ∧ i = 0 then .ret (some ({x}, s)) else if halt s x then .ret none
      else after (h x s) fun r => pick quantum c test halt w (k r.1) r.2 (if ¬ quantum ∧ c x then i - 1 else i)
  | .act m op k, s, i => .act m op fun o => pick quantum c test halt w (k o) s i
  | .layer l f k, s, i => if hi : quantum ∧ i < l.card then .act _ (measure S) fun o => .ret (some
        ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) {l.orderEmbOfFin rfl ⟨i, hi.2⟩} f z}, s))
      else .act 1 (Weak.trial w (Meets (test s) l f)) fun
      | 0 => .layer l (fun x => Prod.fst <$> (f x).serve h s) (pick quantum c test halt w k s (if quantum then i - l.card else i))
      | 1 => .ret none
end Adaptive.Tables
