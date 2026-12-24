import Graupel.Adaptive.Keygen.Proof.Back.Floor
import Graupel.Adaptive.Keys.Proof.Staged
/-! # The way back: the three layers above the ideal signer, after the change -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Adaptive.After (picked named)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The three layers over a floor for the calls of the ideal signer, where falls show the shares x. -/
abbrev stack (x : Party → RQ) (G : Floor (After.Signing After.ideal) Proof.Sign.Output) : Floor (After.Reply After.ideal F T N) (Forgery types) :=
  ((G.bear (toSign E T x)).bear (After.imitate After.ideal F T N)).bear (After.front After.ideal F T N)
/-- The states of the three layers when the parties of C have fallen and no step has run. -/
def store (f : Party → RQ) : Wide.Store E := ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, f, fun _ => none, 0⟩
def tries (C : Finset Party) : Sums.Tries (Option (Fin P4) × Vec 5 Fq) := { Sums.Tries.start with fallen := C }
def held (C : Finset Party) (x : Party → RQ) : Sums.Held := ⟨fun j => if j ∈ C then some (x j) else none, [], fun _ => none, fun _ => none⟩
/-- The states just after the change d to the table t and the handle g. -/
def frontAt (t : Table) (g : Digest) (l : List (Event (scheme F T N))) : (After.front After.ideal F T N).σ :=
  .inr (true, ⟨⟨t, l⟩, fun i => ⟨⟨i, T, N, t, g, 0, 0⟩, fun _ => .idle, fun _ => none⟩, ⟨fun _ _ => none, fun _ => [], [], []⟩⟩)
def imitateAt (t : Table) (g : Digest) (d : Tamper.Change) (C : Finset Party) (f : Party → RQ) : (After.imitate After.ideal F T N).σ :=
  .inr (true, (⟨named F g, T, N, t⟩, picked d C), After.fresh C (picked d C), store f)
def signAt (x : Party → RQ) (t : Table) (v : Party → RQ) (C : Finset Party) : Shown.Stand := .inr (true, (t, v), tries C, held C x)
/-- The value ok at each party. -/
def flat (ok : Coefficients) : Party → RQ := fun _ => ringElement ok
variable (E) in
/-- The host of toSign, with its types written out. -/
def summing (x : Party → RQ) : (z : (Sums.Call ⊕ Tamper.Change) ⊕ IdealKeygen.Choice) → Shown.Stand →
    Prog (_ ⊕ Sums.Place) (Two (After.Signing After.ideal) Sums.Place.Ans)
      (After.Staged Sums.Call.Reply Tamper.Change IdealKeygen.Choice z × Shown.Stand) := (toSign E T x).host
/-- A state after a change that passed. -/
def Passed {τ σ : Type} (s : Bool × τ ⊕ Bool × σ) : Prop := ∃ u, s = .inr (true, u)

/-- The layer imitate does not read the share of a party that has not fallen. -/
def Imitates : Prop := ∀ (E : Evaluator) (F : Primitives E) T N, ∃ S : (After.imitate After.ideal F T N).σ → (After.imitate After.ideal F T N).σ → Prop,
  (∀ y s s', S s s' → Twin (fun r r' => r.1 = r'.1 ∧ S r.2 r'.2) ((After.imitate After.ideal F T N).host y s)
    ((After.imitate After.ideal F T N).host y s')) ∧ (∀ s s', S s s' → Passed s ∧ Passed s') ∧
  ∀ t g d C f f', #C < T → (∀ j ∈ C, f j = f' j) → S (imitateAt F T N t g d C f) (imitateAt F T N t g d C f')
/-- The layer toSign reads the sums of shown and named shares, and the value that the shown shares share. -/
def Resplits : Prop := ∀ (E : Evaluator) T ok, 1 ≤ T → T ≤ 128 → ∀ x ∈ (sharing T ok).support,
  ∃ S : Shown.Stand → Shown.Stand → Prop,
  (∀ z s s', S s s' → Twin (fun r r' => r.1 = r'.1 ∧ S r.2 r'.2) (summing E T x z s) (summing E T (flat ok) z s')) ∧
  (∀ s s', S s s' → Passed s ∧ Passed s') ∧ ∀ t v C, S (signAt x t v C) (signAt (flat ok) t (fun j => x j + v j - ringElement ok) C)
/-- After the change, a fall that is served shows the given share plus the named one. -/
def Calms : Prop := ∀ (E : Evaluator) (F : Primitives E) T N x v G, ∃ Calm : (stack F T N x G).σ → Prop,
  (∀ y u, Calm u → ∀ r ∈ ((stack F T N x G).law y u).support, Calm r.2) ∧
  (∀ i u, Calm u → ∀ r ∈ ((stack F T N x G).law (.inl (.inl (.corrupt i))) u).support, ∀ w ∈ r.1, w.1.secrets.share = x i + v i) ∧
  ∀ t t' t'' g d l C f a b c u, #C < T → (∀ j, j ∈ C ↔ Event.corrupt j ∈ l) →
    Calm (frontAt F T N t g l, a, imitateAt F T N t' g d C f, b, signAt x t'' v C, c, u)
end Graupel.Adaptive.Keygen.Back
