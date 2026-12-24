import Model.Pre
/-! The rounds of a key generation as the run of its circuit. -/
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields

theorem rounds_of {α : Type} (P : Circ FP α) {f : Par → List Common → List (List (Ent FP))}
    (e : f = fun R cs => (P.run (R.zp cs) 0 (cnt3 0 0 0)).1) (R : Par) (cs : List Common) :
    f R cs = (P.run (R.zp cs) 0 (cnt3 0 0 0)).1 ∧ (f R cs).flatten = P.log (R.zp cs) := by
  rw [e]; exact ⟨rfl, rfl⟩
theorem rounds_eq (R : Par) (cs : List Common) : R.rounds cs = ((keygen realC).run (R.zp cs) 0 (cnt3 0 0 0)).1 :=
  (rounds_of (keygen realC) (f := Par.rounds) rfl R cs).1
theorem rounds_log (R : Par) (cs : List Common) : (R.rounds cs).flatten = (keygen realC).log (R.zp cs) :=
  (rounds_of (keygen realC) (f := Par.rounds) rfl R cs).2

end E2E.PE
