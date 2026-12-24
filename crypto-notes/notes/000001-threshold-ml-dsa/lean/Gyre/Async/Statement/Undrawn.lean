import Gyre.Async.Statement.Solvers
/-! # The simulator draws nothing of its own

`Solvers.Lazily` has no count of draws, so it leaves room for code that draws whole the three tables that no call of the
adversary reads. This claim speaks of the one part of each solver that names the sets `S`, the simulator. On
the ideal's calls, the simulator has the distribution of code that makes no draw at all and reads a bounded number of
entries of its five tables for each action. The rest of each solver is written out and does not depend on `S`.

The two claims are on two codes. This one takes the hash on `ω` as given, and that one has no count of draws. No claim gives one
code with both properties; the code in the proof of `Lazily` has both. -/
open Common Quantum
noncomputable section
namespace Gyre.Async.Solvers
open Gyre.Async.Arith Gyre.Async.Game Gyre.Async.Digests Gyre.Async.Quantum
/-- The program makes no draw. -/
def Undrawn {Q α : Type} {R : Q → Type} : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, Undrawn (k r)
variable (L : Type) [Field L] [Algebra Fq L] [Fintype L]
/-- Both simulators, with the public functions `u` fixed, are code with no draw and at most 2^53 + 4 ℓ reads an action. -/
def DrawsNothing : Prop := ∀ (p : Game.Setup L) H S u a ℓ, p.Ok → ∀ sim ∈ [p.sim H S, Strong.marker p H S],
  ∃ w : Wrap (Ideal.keeps (RG := Ask.Reply) p S a fun x => call (Ask.hash x)) Public Forgery Forgery,
    w.Ok Rule.oracle (· matches .hash _) 1 ∧ Undrawn w.first ∧ (∀ x s, Undrawn (w.host x s)) ∧ (∀ y s, Undrawn (w.last y s)) ∧
    ∀ 𝒜 : Adv L, Same (ofCoins (sim (wrap p 𝒜) u)) (w.run fun v => ofCoins (𝒜 v)) ∧
      (Lazy.Brief L Rule.oracle (Lazy.oldAct L) a ℓ 𝒜 → w.Reads Rule.oracle (fun v => ofCoins (𝒜 v)) ((2 ^ 53 + 4 * ℓ) * a))
end Gyre.Async.Solvers
