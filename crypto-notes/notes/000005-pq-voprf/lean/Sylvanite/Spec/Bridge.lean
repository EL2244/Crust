import Sylvanite.Spec.Oracle
/-!
Typed oracle queries as groups of queries to one oracle on strings.
-/
namespace Sylvanite

/-- A typed query `q` stands for the strings `enc ⟨q, i⟩`, `i : I q`. Their answers in `A`
determine the typed answer and a remainder. -/
structure Bridge (Bq A Q : Type) (R : Q → Type) where
  I : Q → Type
  Rest : Q → Type
  [finI : ∀ q, Fintype (I q)] [neI : ∀ q, Nonempty (I q)] [decI : ∀ q, DecidableEq (I q)]
  [finRest : ∀ q, Fintype (Rest q)] [neRest : ∀ q, Nonempty (Rest q)]
  enc : (Σ q, I q) → Bq
  enc_inj : Function.Injective enc
  split : ∀ q, (I q → A) ≃ R q × Rest q

namespace Bridge
attribute [instance] finI neI decI finRest neRest
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)

/-- Answers of the oracle on strings. -/
abbrev RB (Bq A : Type) : Bq → Type := fun _ => A

/-- The typed query and index that a string encodes. -/
noncomputable def dec (b : Bq) : Option (Σ q, β.I q) := Function.partialInv β.enc b

/-- Reads the listed strings of `q`. -/
noncomputable def readList [Nonempty A] (q : Q) : List (β.I q) → Comp Bq (RB Bq A) (β.I q → A)
  | [] => .pure fun _ => Classical.arbitrary A
  | i :: is => .query (β.enc ⟨q, i⟩) fun a => (Function.update · i a) <$> readList q is

/-- Answers a typed query from the oracle on strings. -/
noncomputable def read [Nonempty A] (q : Q) : Comp Bq (RB Bq A) (R q) :=
  (fun w => (β.split q w).1) <$> β.readList q Finset.univ.toList

/-- The real world: string queries pass through, typed queries are read from strings. -/
noncomputable def lower [Nonempty A] :
    (x : Bq ⊕ Q) → Comp Bq (RB Bq A) (SumR (RB Bq A) R x)
  | .inl b => Comp.ask (R := RB Bq A) b
  | .inr q => β.read q

/-- The simulator's tables: remainders, and answers to strings that encode nothing. -/
abbrev Tab := Log Q β.Rest × Log Bq (RB Bq A)

/-- The typed world: typed queries pass through, a string query costs at most one typed query. -/
noncomputable def raise [DecidableEq Bq] [DecidableEq Q] [Fintype A] [Nonempty A] :
    (x : Bq ⊕ Q) → β.Tab → Comp Q R (SumR (RB Bq A) R x × β.Tab)
  | .inl b, t =>
    match β.dec b with
    | some ⟨q, i⟩ => .query q fun r => .sample (ro (unif β.Rest) q t.1) fun o =>
        .pure ((β.split q).symm (r, o.1) i, (o.2, t.2))
    | none => .sample (ro (unif (RB Bq A)) b t.2) fun o => .pure (o.1, (t.1, o.2))
  | .inr q, t => .query q fun r => .pure (r, t)

/-- The typed table `T` agrees with the string table `L`: it holds every query whose strings are
all in `L`, and only queries with some string in `L`. -/
structure Link [DecidableEq Bq] [DecidableEq Q] (L : Log Bq (RB Bq A)) (T : Log Q R) : Prop where
  full : ∀ q w, (∀ i, L.get (β.enc ⟨q, i⟩) = some (w i)) → T.get q = some (β.split q w).1
  touched : ∀ q, T.get q ≠ none → ∃ i, L.get (β.enc ⟨q, i⟩) ≠ none

end Bridge

/-- Two bridges whose strings are disjoint. -/
def Bridge.sum {Bq A Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (β : Bridge Bq A Q R)
    (β' : Bridge Bq A Q' R') (h : ∀ x y, β.enc x ≠ β'.enc y) :
    Bridge Bq A (Q ⊕ Q') (SumR R R') where
  I := SumR β.I β'.I
  Rest := SumR β.Rest β'.Rest
  finI q := by cases q <;> infer_instance
  neI q := by cases q <;> infer_instance
  decI q := by cases q <;> infer_instance
  finRest q := by cases q <;> infer_instance
  neRest q := by cases q <;> infer_instance
  enc
    | ⟨.inl q, i⟩ => β.enc ⟨q, i⟩
    | ⟨.inr q, i⟩ => β'.enc ⟨q, i⟩
  enc_inj := by
    rintro ⟨q | q, i⟩ ⟨q' | q', i'⟩ e
    · cases β.enc_inj e; rfl
    · exact absurd e (h _ _)
    · exact absurd e.symm (h _ _)
    · cases β'.enc_inj e; rfl
  split
    | .inl q => β.split q
    | .inr q => β'.split q

end Sylvanite
