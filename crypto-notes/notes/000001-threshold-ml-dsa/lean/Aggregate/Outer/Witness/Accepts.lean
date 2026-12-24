import Aggregate.Outer.Proof.Built
import Aggregate.Outer.Proof.Reader.ModWit
open Aggregate.Outer.Proof

/-! # The check accepts some input, at zero matrices and a constant hash function -/

namespace Aggregate.Outer
open Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Reader.Mod.Wit

theorem ends_const {O C β : Type} (φ : Cell Srt → C) (f : O → β) (u : Val) : ∀ p : Calls O,
    Ends (fun _ => some u) ((f <$> prog p).via fun c => Common.call (R := fun _ => Val) (φ c)) (f (p.on fun _ => u))
  | .ret _ => rfl
  | .call _ n => ⟨u, rfl, ends_const φ f u (n u)⟩

theorem accepts : Accepts := by
  obtain ⟨sol, hs⟩ := closed.1
  refine ⟨closedForm F0 sol, fun _ => some Wit.u0, ⟨com0, com0, .one [], object0⟩, (closed.2 F0 sol hs).1,
    (closed.2 F0 sol hs).2, Wit.u0, rfl, Wit.u0, rfl, ?_⟩
  have h := Option.isSome_iff_ne_none.1
    (Mod.Wit.accepts (F := closedForm F0 sol) (M := []) (fun _ _ _ _ _ => rfl) (Nat.zero_le _))
  rw [← eq_true h]
  exact ends_const _ (· ≠ none) _ _

end Aggregate.Outer
