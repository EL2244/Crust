import SeedEngine.Statement.Secrecy
import SeedEngine.Statement.Figures

/-! # The engine on seeds: what the engine hides

The claims of `Statement.Secrecy` on hidden values, carried to the engine with honest parties. The environment may offer two
sharings for a lasting wire and two private values for a start. Both runs lie within `ε_run` of the ideal world, where the choice
does not show, so the bound is `2 ε_run`. The limits of `Statement.Secrecy` hold here too. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen]

variable (G) in
/-- The answers to an offer and to a choice. -/
abbrev Pick.Ans : G.Offer ⊕ G.Choice → Type := Two (fun _ => Unit) fun _ => Option (G.Dg × (G.H → G.Mac))

variable (G) in
/-- Environments that may also make offers and choices. -/
abbrev Testing := Prog (G.Call ⊕ (G.Offer ⊕ G.Choice)) (Two (Call.Ans G) (Pick.Ans G))

/-- Sharing `b` of each fair offer is stored, a party starts with value `b` of each fair choice, and all other calls go on. -/
def taking (X : G.Profile) (b : Bool) :
    (c : G.Call ⊕ (G.Offer ⊕ G.Choice)) → Prog G.Call (Call.Ans G) (Two (Call.Ans G) (Pick.Ans G) c)
  | .inl c => call c
  | .inr (.inl o) => if o.Fair then call (R := Call.Ans G) (.store o.s o.l (o.v b) (o.y b)) else pure ()
  | .inr (.inr c) => if c.Fair X then call (R := Call.Ans G) (.start c.i c.x (c.a b)) else pure none

/-- The environment gives no reply to Verdict, or it reads no result and all programs of the profile shield lasting values. In the
second case all of them also guard private values, unless the environment makes no choice. So one sealed program that gives a
private input an address removes this case for all choices. -/
def Testing.Careful {α : Type} (A : G.Testing α) (X : G.Profile) (M : G.Program → G.Matching) : Prop :=
  A.Calls (fun | .inl (.verdict ..) => true | _ => false) 0 ∨
  A.Calls (fun | .inl (.result ..) => true | _ => false) 0 ∧ (∀ x y, X.parse x = some y → y.prog.Shields (M y.prog)) ∧
    (A.Calls (fun | .inr (.inr _) => true | _ => false) 0 ∨ ∀ x y, X.parse x = some y → y.prog.Guards (M y.prog))

end Setting
open Setting

/-- **The engine hides lasting and private values.** Under the premises of `Realizes`, such an environment tells the two runs apart
with advantage at most `2 ε_run`. -/
def HidesReal : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : G.Testing α) (N : Counts), (∀ b, N.Bound (A.via (taking X b))) → A.Careful X M →
    statDist ((real X).law (A.via (taking X false))) ((real X).law (A.via (taking X true))) ≤ 2 * bound X N k link

/-- **At the sizes** and the capped counts of `Statement.Figures`, with one modulus or two and one further ring at most, the advantage is under
`2⁻¹¹⁹`. -/
def HidesAtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ l, (G.Sized l ∨ G.Paired l) → G.Rings l X.used →
  ∀ (α : Type) (A : G.Testing α) (N : Counts), (∀ b, N.Bound (A.via (taking X b))) → N.Capped X → A.Careful X M →
    statDist ((real X).law (A.via (taking X false))) ((real X).law (A.via (taking X true))) < 1 / 2 ^ 119

end SeedEngine
