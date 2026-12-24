import SeedEngine.Setup.Statement.Kem

/-! # The set-up of keys: `F` as an oracle

The PRF terms of `FromKem` number the runs times the parties. If `F` is read as a random oracle on key and label, with classical
calls, they give way to one term in the number of calls, since a label names the set-up and the pair of its key. The terms of the KEM
stay, in the same number, so the loss for many runs stays too (`Figures` prices it).

**Terms.** A call costs two over the number of values of a key, as in Theorem 1 of `proofs/seed-engine.md`, since the ends of a pair may hold different keys
until the echo, and equal keys of two ends cost a term for each run and party. The terms for seeds are in
`Keyed.RealizesOracle`, and no claim joins the two. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open GyreHelped.Links.Kem (opener)

namespace Setting
variable {G : Setting} (W : G.Wiring) {α : Type}

/-- The same KEM and keys under another function. -/
abbrev Wiring.under (F : G.K → G.Known) : G.Wiring := ⟨W.κ, W.ek, F⟩

/-- An environment that also calls `F` on any key and label. -/
abbrev Asker := Prog ((Wire W ⊕ G.Look) ⊕ G.K × G.Label) (Two (Two Wire.Ans Look.Ans) fun y => Label.Ans G y.2)

variable {W}

/-- The environment, with its calls of `F` answered. -/
def Asker.at (A : Asker W α) (F : G.K → G.Known) : Network (W.under F) α := A.via fun
  | .inl (.inl .keys) => .ask (.inl .keys) .ret
  | .inl (.inl (.hash z)) => .ask (.inl (.hash z)) .ret
  | .inl (.inl (.start m i τ)) => .ask (.inl (.start m i τ)) .ret
  | .inl (.inl (.name m x)) => .ask (.inl (.name m x)) .ret
  | .inl (.inl (.deal m x)) => .ask (.inl (.deal m x)) .ret
  | .inl (.inl (.echo m x)) => .ask (.inl (.echo m x)) .ret
  | .inl (.inl (.finish m x)) => .ask (.inl (.finish m x)) .ret
  | .inl (.inr c) => .ask (.inr c) .ret
  | .inr y => pure (F y.1 y.2)

instance : Fintype G.Known := inferInstance

variable (G) in
/-- The mean over a uniform function. -/
def overF (f : (G.K → G.Known) → ℝ) : ℝ := (∑ F, f F) / Fintype.card (G.K → G.Known)

end Setting
open Setting

/-- **The set-up on a KEM, with `F` as an oracle,** for `q` calls of the hash for pair keys and `q'` calls of `F` by the environment. The
simulator reads `F` under keys with a corrupt end. The
terms of the solvers against the KEM and of the finders are means over `F`. Each mean is the term of one solver that draws `F` first,
and can draw it value by value as the game reads it. This last step is a remark, and no claim counts these reads. -/
def FromKemOracle : Prop := ∀ (G : Setting), G.Ok → ∀ (W : G.Wiring) (A : Asker W Prop) (q q' : ℕ),
  A.Calls (Sum.elim Wire.isHash fun _ => false) q → A.Calls Sum.isRight q' →
  let n := Fintype.card G.Id * Fintype.card G.H
  G.overF (fun F => wired (A.at F)) ≤ G.overF (fun F => (wiredIdeal (W.under F)).Pr (A.at F) +
      ∑ x, W.κ.kem.cca Env.closed (opener Slot.host (client (W := W.under F) (A.at F)) x) + bound (inner (A.at F))) +
    Fintype.card G.Slot * W.κ.failure + 2 * (q + n) / 2 ^ 256 + 2 * (q' + n) / Fintype.card G.K

end SeedEngine.Setup
