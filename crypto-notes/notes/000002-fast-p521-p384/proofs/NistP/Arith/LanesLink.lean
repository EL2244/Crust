import NistP.Arith.LanesSound
import NistP.Arith.CertSound
/-! # Routines whose limbs are halves of words -/
namespace NistP.Arith.Lanes
open Isa Isa.Core Isa.X86

/-- `Arith.Refines` for the parts `ins` of the inputs and the parts `outs` of the results. -/
def Refines (m : Nat) (ins outs : List (Nat × Part)) (i o : Side) (f : List W → List W) (g : List (ZMod m) → List (ZMod m)) : Prop :=
  ∀ x, i.InRange (pick ins x) → o.InRange (pick outs (f x)) ∧ o.res m (pick outs (f x)) = g (i.res m (pick ins x))

theorem Refines.of {c : Cert} {m ins outs i o f t}
    (h : ((lift f ins outs).isSome && c.check m i o [] ((lift f ins outs).getD default) t) = true) (F : Calls) :
    Refines m ins outs i o (f.eval F) t.eval := by
  rw [Bool.and_eq_true] at h
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 h.1
  rw [e] at h
  intro x hx
  rw [← lift_eval e F F x]
  exact (Cert.refines h.2 F calls_nil _ hx).2

/-- The routine at the label `name` meets the contract `c` (termination, memory safety, constant time) for all inputs; if the
parts `ins` of its inputs lie in the ranges of `i`, the parts `outs` of its outputs lie in the ranges of `o` and are, modulo `m`,
the function `g` of the former. -/
def Routine (env : Isa.Core.Env) (p : Program) (name : String) (c : Contract) (m : Nat) (ins outs : List (Nat × Part)) (i o : Side)
    (g : List (ZMod m) → List (ZMod m)) : Prop :=
  p.labels.lookup name = some c.entry ∧ ∃ f, Valid env p c f (fun _ => True) ∧ Refines m ins outs i o f g

theorem Routine.of {env p name c f P m ins outs i o g} (hn : p.labels.lookup name = some c.entry) (hv : Valid env p c f P)
    (hP : ∀ x, P x) (hr : Refines m ins outs i o f g) : Routine env p name c m ins outs i o g :=
  ⟨hn, f, hv.strengthen fun x _ => hP x, hr⟩

end NistP.Arith.Lanes
