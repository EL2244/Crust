import Graupel.Keygen.Joins.Statement.Later
import Graupel.Statement.IdealKeygen.Written
/-! # The ideal key generation, followed by any later game

This is the ideal key generation of Graupel.Statement.IdealKeygen.Game, with the differences from proofs/graupel-keygen.md that are
listed there, but for three points. The seed of the table has a named law given ρ. The adversary names the time of each party's store,
after its one change. And a win also asks that the shares of each T honest parties give the opening key, which asks nothing of fewer than
T. The later game runs from the start, and it learns of the keys through the stores alone. The adversary is shown no share and no key,
since it names those of corrupt parties itself. It names the handle and the origin apart. It names honest shares whole up to a multiple of
the opening key, so one shown honest share gives this key. No party runs the test on errors or the test on shares. -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Whole
open Checks (P')
open Tamper (Change Near Short away)
open IdealKeygen (Choice fill tiedKeys)
open IdealKeygen.Written (bytes number)

/-- The seed of the table for ρ and a string u of 32 bytes: ρ + P ^ 10 r, as on the first coin, with r = u mod P ^ 2. -/
def spread (ρ u : Key) : Key := bytes (number ρ + P' ^ 10 * (number u % P' ^ 2))
/-- Its law for a uniform u. -/
def seeds (ρ : Key) : PMF Key := (unif Key).map (spread ρ)
/-- The change of Graupel.Statement.Tamper.Game, with whole shares, a handle and its origin. -/
structure Naming (D : Type) where
  (sk : rowsSk.R) (ok : rowsOk.R) (seed : Fin 3 → Parts) (gamma : Near) (shares : Party → RQ) (keys : Party × Party → Key)
  (handle : Digest) (origin : D)
variable {O D α : Type} {RO : O → Type} (T N : ℕ) (C : Finset Party)
namespace Naming
variable (d : Naming D) (κ : Keys)
def change : Change := ⟨d.sk, d.ok, d.seed, d.gamma, true, d.shares, d.keys, some d.handle⟩
def share (i : Party) : RQ := away C i • ringElement κ.ok + d.shares i
def formed : Formed := fun j => if j ∈ honest N C then some (d.share C κ j) else none
/-- What the store of party i hands on, for the keys κ before the change and uniform keys K. -/
def stored (K : Party × Party → Key) (i : Party) : Stored D :=
  ⟨inside N ⟨i, T, N, d.change.table κ.table, d.handle, d.share C κ i,
    fun j => if j ∈ C then d.keys (min i j, max i j) else K (min i j, max i j)⟩, d.formed N C κ, d.origin⟩
end Naming

namespace Ideal
variable (F : Later O RO D α) (up : (z : Oracle) → Prog O RO z.Ans)
/-- A move of the later game, a call of an oracle, the choice, the change, and the store of a party. -/
inductive Call | later (x : F.Q) | oracle (z : Oracle) | choose (c : Choice) | name (d : Naming D) | store (i : Party)
abbrev Call.Ans : Call F → Type | later x => F.R x | oracle z => z.Ans | choose _ => Option IdealKeygen.Bodies | name _ | store _ => Unit
/-- The adversary starts from the table with no half c0. -/
abbrev Adversary := Table → Prog (Call F) (Call.Ans F) α
/-- Before the choice, before the change, and after it with the parties that have stored. -/
inductive Stage (D : Type) | choosing (κ : Keys) | naming (κ : Keys) | storing (κ : Keys) (d : Naming D) (S : Finset Party)
/-- The answers, where up names the oracles of signing among O. The first choice counts, then the first change, and then one store of
each honest party. -/
def answer (K : Party × Party → Key) : (x : Call F) → Stage D × F.S → Prog O RO (x.Ans × Stage D × F.S)
  | .later x, (s, g) => (fun r => (r.1, s, r.2)) <$> F.answer x g
  | .oracle z, u => (·, u) <$> up z
  | .choose c, (.choosing κ, g) => (fun κ => (some (κ.table.bodiesSk, κ.table.bodiesOk), .naming κ, g)) <$> sample (c.draw κ)
  | .choose _, u => pure (none, u)
  | .name d, (.naming κ, g) => pure ((), .storing κ d ∅, g)
  | .name _, u => pure ((), u)
  | .store i, (.storing κ d S, g) => pure ((), if i ∈ honest N C ∧ i ∉ S then
      (.storing κ d (insert i S), F.store (d.stored T N C κ K i) g) else (.storing κ d S, g))
  | .store _, u => pure ((), u)
/-- A party has stored, all errors are short, and the shares of each T honest parties give the opening key. -/
def Stage.Passes : Stage D → Prop
  | .storing κ d S => S.Nonempty ∧ Short (d.change.moved κ) ∧
      ∀ U ⊆ honest N C, #U = T → ∑ j ∈ U, lagrange U j • d.share C κ j = ringElement κ.ok
  | _ => False
variable (law : Key → PMF Key)
/-- The run, with the seed of the table drawn from law ρ. -/
def play (B : Adversary F) : Prog O RO (α × Stage D × F.S) := do
  let κ ← (tiedKeys law).via up; let K ← sample (unif (Party × Party → Key))
  (B (fill 0 κ.table)).serve (answer T N C F up K) (.choosing κ, F.init)
def game (B : Adversary F) : Prog O RO Prop := do
  let r ← play T N C F up law B
  (r.2.1.Passes T N C ∧ ·) <$> F.last r.1 r.2.2
/-- **The chance of a win after the ideal key generation**, with the seed of seeds. -/
def chance (F : After D α) (B : Adversary F) : ℝ := (Env.random Oracle.dist).Pr (game T N C F call seeds B)
/-- The calls of oracles, and the messages. The choice and the change count as messages, and a store counts as neither. -/
def isOracle : Call F → Bool | .later x => F.isOracle x | .oracle _ => true | _ => false
def isMessage : Call F → Bool | .later x => !F.isOracle x | .choose _ | .name _ => true | _ => false
variable {F} in
def Counted (B : Adversary F) (qH M : ℕ) : Prop := ∀ t, Law.Calls (isOracle F) (B t) qH ∧ Law.Calls (isMessage F) (B t) M
end Ideal
end Graupel.Keygen.Joins
