import Sylvanite.Spec.Math.Quantum.PrfExp
import Sylvanite.Spec.Math.Quantum.TableDefs
/-!
The tag hashes, input hashes and outputs of the keys as one table for the search experiments, and the entries on which
each answer depends.
-/
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {α : Type}
variable (S u) in
/-- Tag hashes, input hashes and outputs. -/
abbrev Ent := Grp S u ⊕ Tri S u ⊕ Tri S u
variable (S u) in
abbrev EntR : Ent S u → Type := SumR (fun _ => S.H.RT) (SumR (fun _ => S.H.R1) fun _ => S.H.Out)
instance (x : Ent S u) : Fintype (EntR S u x) := by rcases x with _ | _ | _ <;> infer_instance
instance (x : Ent S u) : Nonempty (EntR S u x) := by rcases x with _ | _ | _ <;> infer_instance

def etaOf (τ : ∀ x, EntR S u x) : Eta S u := (fun g => τ (.inl g), fun p => τ (.inr (.inl p)))
def outsOf (τ : ∀ x, EntR S u x) : Outs S u := fun p => τ (.inr (.inr p))

variable (K : Keys S u)

/-- The entries on which the answer to an input depends. -/
def needs : Q S QR → Fin 3 → Option (Ent S u)
  | .inl (.ht kid t), _ => (K.idx kid).map fun i => .inl (i, t)
  | .inl (.h1 kid t x), _ => (K.idx kid).map fun i => .inr (.inl (i, t, x))
  | .inl (.h2 kid t x _), j => (K.idx kid).map fun i =>
    ![.inl (i, t), .inr (.inl (i, t, x)), .inr (.inr (i, t, x))] j
  | _, _ => none

theorem fixd_needs {τ τ' : ∀ x, EntR S u x} (sh) {c : Q S QR}
    (h : ∀ j x, needs K c j = some x → τ x = τ' x) :
    fixd (RR := RR) K (outsOf τ) (etaOf τ) sh c = fixd K (outsOf τ') (etaOf τ') sh c := by
  rcases c with (_ | _ | ⟨kid, t, x⟩ | ⟨kid, t⟩ | _ | ⟨kid, t, x, v⟩) | _ <;> try rfl
  all_goals
    simp only [fixd, needs, etaOf, outsOf] at h ⊢
    cases e : K.idx kid
    · rfl
    simp only [e, Option.map_some, Option.some.injEq, Option.bind_some] at h ⊢
  · exact h 0 _ rfl
  · exact h 0 _ rfl
  · have a := h 0 (.inl _) rfl
    have b := h 1 (.inr (.inl _)) rfl
    have c := h 2 (.inr (.inr _)) rfl
    exact @if_ctx_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
      (by rw [a, b]) (fun _ => congrArg some c) fun _ => rfl

end Sylvanite.Suite.QPrf
