import QuorumLock.Statement.Hiding
/-! # The quorum lock: hiding for polynomials drawn when a slot is dealt

The game of `Statement.Hiding` writes the polynomials as a known part plus `Z(a) Z(b) φ(a, b)`. The game here draws them as
an ideal dealer would. The adversary gives polynomials `Ψ` of the right degrees for a slot, at a time of its choice, and
only then are the slot's polynomials drawn, uniformly among those with the rows and columns of `Ψ` at the corrupt
parties. The same simulator serves, with the same loss. The model leaves out what `Statement.Hiding` lists. -/
open Finset
open scoped BigOperators Classical
namespace QuorumLock
open Common
variable {P : Params}

/-- The value at `a` of a polynomial given by its coefficients. -/
def evalAt {n : ℕ} (p : Fin n → P.F) (a : P.F) : P.F := ∑ l, p l * a ^ (l : ℕ)
/-- The polynomials of a slot: `K + 1` arrays of coefficients, of degree `N - f - 1` in the first variable and `f` in the second. -/
abbrev Polys (P : Params) := Fin (P.K + 1) → Fin (P.N - P.f) → Fin (P.f + 1) → P.F
/-- The polynomials as functions. -/
def asFunctions (Φ : Polys P) : P.Known := fun k a b => ∑ l, ∑ τ, Φ k l τ * a ^ (l : ℕ) * b ^ (τ : ℕ)
/-- `Φ` and `Ψ` have the same row and the same column, coefficient by coefficient, at each corrupt party. -/
def Same (Ψ Φ : Polys P) : Prop := ∀ k, ∀ c ∈ P.Corrupt,
  (∀ τ, evalAt (fun l => Φ k l τ) (P.x c) = evalAt (fun l => Ψ k l τ) (P.x c)) ∧
    ∀ l, evalAt (Φ k l) (P.x c) = evalAt (Ψ k l) (P.x c)
instance (Ψ : Polys P) : Nonempty {Φ : Polys P // Same Ψ Φ} := ⟨⟨Ψ, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- The queries: those of the first game, whose `deal` is ignored here, and polynomials for a slot. -/
abbrev DealtQuery (P : Params) := Query P ⊕ P.Slot × Polys P

/-- **The real game with a dealer.** The state keeps the drawn polynomials of each slot, and the free part is 0, so the
steps of the first game run on the drawn polynomials themselves. -/
noncomputable def realDealt (P : Params) : Env (DealtQuery P) fun _ => Answer P where
  σ := World P × State P
  start := do pure (⟨0, ← unif _, ← unif _, ← unif _⟩, {})
  answer
    | .inr (s, Ψ), (w, st) =>
      if st.ψ s = none then (unif {Φ : Polys P // Same Ψ Φ}).map fun Φ =>
        ({}, w, { st with ψ := Function.update st.ψ s (some (asFunctions Φ.1)) })
      else .pure ({}, w, st)
    | .inl (.deal _ _), (w, st) => .pure ({}, w, st)
    | .inl x, (w, st) => .pure ((w.step st x).1, w, (w.step st x).2)

/-- One step of the ideal game with a dealer. The simulator gets the adversary's polynomials as the known part. -/
noncomputable def idealDealtStep (c : Coins P) (st : Payloads P × SimState P) :
    DealtQuery P → Answer P × (Payloads P × SimState P)
  | .inr (s, Ψ) => idealStep c st (.deal s (asFunctions Ψ))
  | .inl (.deal _ _) => ({}, st)
  | .inl x => idealStep c st x

/-- **The ideal game with a dealer.** -/
noncomputable def idealDealt (P : Params) : Env (DealtQuery P) fun _ => Answer P :=
  drawThen (Coins.draw P) (fun _ _ => none, {}) idealDealtStep

/-- **Hiding with a dealer.** -/
def HidingDealt : Prop :=
  ∀ (P : Params) (A : Prog (DealtQuery P) (fun _ => Answer P) Prop) (Qh Qm : ℕ), P.Valid →
    A.Calls (Sum.elim Query.isHash fun _ => false) Qh → A.Calls (Sum.elim Query.isMult fun _ => false) Qm →
    |(realDealt P).Pr A - (idealDealt P).Pr A| ≤ loss P Qh Qm

/-- **Any `f + 1` columns give all the polynomials of a slot**, and so every key. This is the limit of the lock: whoever
reads the stored columns of `f + 1` parties opens each lock of the slot with no quorum. The claim states that the
polynomials are unique, and interpolation finds them. -/
def ColumnsOpen : Prop :=
  ∀ (P : Params) (S : Finset P.Party) (Φ Φ' : Polys P), P.f + 1 ≤ S.card →
    (∀ k, ∀ c ∈ S, ∀ l, evalAt (Φ k l) (P.x c) = evalAt (Φ' k l) (P.x c)) → Φ = Φ'

end QuorumLock
