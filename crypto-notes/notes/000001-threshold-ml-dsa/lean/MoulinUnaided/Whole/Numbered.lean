import Moulin.Engine.Reductions
/-! # Tasks that carry a second number

A batch or a resharing names its stored share by a number. In this module that number is a pair: the share's own
number and a second number `n`, which names the CRS seed of the share. `Task.at` writes the pair, and `Task.back`
drops `n`. With the numbered interface, the ideal preprocessing F_prep sees tasks without `n`, and so does the
numbered game after the final check. The statement `Numbers` is stated here and not proved here. It says four things
about `Task.at`. First, `Task.back` undoes `Task.at`. Second, `Task.at` does not change `old`. Third, `Task.at` does
not change `to`. Fourth, a task with the pair is `Ok` exactly when the task without it is `Ok`. `Numbers` also says
that if the rules are `Ok`, then the numbered rules are `Ok`. Finally, it says that if a game after the final check meets
`IdealRules` for `ρ.lay`, then the numbered game meets `IdealRules` for the `lay` of the numbered rules. -/
noncomputable section
namespace Moulin.Engine
variable {G : Setup} {F : Face G} {α : Type}

/-- Replaces the number of the stored share in a batch or a resharing with the pair of that number and `n`. A key
generation stays unchanged and ignores `n`. -/
def Task.at (t : Task G) (n : ℕ) : Task G := match t.kind with
  | .make ρ => ⟨.make ρ⟩ | .batch P home no K => ⟨.batch P home (no.pair n) K⟩ | .hand P home no ρ => ⟨.hand P home (no.pair n) ρ⟩
/-- Drops the second number from a batch or a resharing by keeping only the first component of its paired number. A key
generation stays unchanged. -/
def Task.back (t : Task G) : Task G := match t.kind with
  | .make ρ => ⟨.make ρ⟩ | .batch P home no K => ⟨.batch P home no.unpair.1 K⟩ | .hand P home no ρ => ⟨.hand P home no.unpair.1 ρ⟩
/-- The second number of a batch or a resharing, which names the CRS seed of its stored share. A key generation has no
second number, so the result is `none` for it. -/
def Task.moment (t : Task G) : Option ℕ := match t.kind with
  | .make _ => none | .batch _ _ no _ | .hand _ _ no _ => some no.unpair.2
/-- Drops the second number from the task of a digest. The second component of the digest stays unchanged. -/
def Digest.back (d : Digest G) : Digest G := (d.1.back, d.2)
/-- The rules whose `lay` applies `ρ.lay` to the task without its second number. All other fields of `ρ` stay unchanged. -/
def Rules.numbered (ρ : Rules G) : Rules G := { ρ with lay := fun t => ρ.lay t.back }
/-- The interface whose ideal preprocessing F_prep drops the second number from the task of every call to the final check.
Calls for a toss and all other components of `F` stay unchanged. -/
abbrev Face.numbered (F : Face G) : Face G := ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, fun v x => match x with
  | .toss ρ y => F.box v (.toss ρ y) | .final a u out => F.box v (.final { a with t := a.t.back } u out)⟩
abbrev After.numbered (K : After F α) : After F.numbered α :=
  ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, fun v e => K.enter v { e with t := e.t.back }, K.last⟩
def Numbers : Prop := (∀ (G : Setup) (t : Task G) n, (t.at n).back = t ∧ (t.at n).old = t.old ∧ (t.at n).to = t.to ∧
    ((t.at n).Ok ↔ t.Ok)) ∧ (∀ (G : Setup) (ρ : Rules G), ρ.Ok → ρ.numbered.Ok) ∧
  ∀ (G : Setup) (F : Face G) (α : Type) (K : After F α) (ρ : Rules G), K.IdealRules ρ.lay → K.numbered.IdealRules ρ.numbered.lay
end Moulin.Engine
