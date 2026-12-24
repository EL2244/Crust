import Sylvanite.Spec.Traced.Pair
import Sylvanite.Spec.Lemmas.Traced.DeclRules
import Sylvanite.Spec.Leak.Sim
/-!
`Simulates` implies `LeaksOnly`, `SimulatesTo` implies `Simulates`, and `Div t t'` is impossible when `pubs t = []`;
equalities for `lens`, `mapV`, vectors and arrays.
-/
open Aeneas Aeneas.Std Result sylvanite_core
set_option linter.dupNamespace false

namespace Sylvanite.Leak

section
variable {α β : Type} {R : Rel α}
theorem Simulates.leaksOnly {X V : Type} {view : X → V} {f : X → Result α} {t : X → Trace} {s : X → Sim α}
    (h : Simulates view f t s) : LeaksOnly view f t := LeaksOnly.of fun x y e a a' ha ha' hp => by
  obtain ⟨b, hb⟩ := h x y a e ha
  obtain ⟨b', hb'⟩ := h y y a' rfl ha'
  rw [hp, hb'] at hb
  exact (congrArg (·.2.1) (Result.ok_injective hb)).symm
theorem Div.loud {t t'} (q : pubs t = []) : ¬ Div t t' := by
  rintro ⟨p, v, v', s, s', -, rfl, -⟩
  simp [pubs] at q
theorem word_val {t} (x : UScalar t) : Sim.word x.val = x := by
  cases x; simp [Sim.word, UScalar.val]
theorem SimulatesTo.simulates {X V W : Type} {view : X → V} {out : α → W} {f : X → Result α} {t : X → Trace}
    {s : X → Sim α} (h : SimulatesTo view out f t s) : Simulates view f t s :=
  fun x y a e ha => (h x y a e ha).imp fun _ => And.left
theorem lens.eq {a b : alloc.vec.Vec (alloc.vec.Vec α)} (h : RVec (RVec Top) a b) : lens a = lens b := by
  rw [lens, lens, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ r => r.length_eq
theorem lens₃.eq {a b : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec α))} (h : RVec (RVec (RVec Top)) a b) :
    lens₃ a = lens₃ b := by
  rw [lens₃, lens₃, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ => lens.eq
theorem mapV.eq {β : Type} {f : α → β} {a b} (k : ∀ x y, R x y → f x = f y) (h : RVec R a b) : mapV f a = mapV f b := by
  rw [mapV, mapV, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact h.imp k
theorem vec_eq (v : alloc.vec.Vec α) : v = ⟨v.deref⟩ := alloc.vec.Vec.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])
theorem array_eq {n} (a b : Array α n) : a = b.from_slice a.to_slice := by
  apply Std.Array.ext
  simp [Array.from_slice, Array.to_slice]
end

end Sylvanite.Leak
