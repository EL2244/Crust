import Aggregate.Outer.Statement.Cells
import Aggregate.Statement.Quantum

/-!
# Compilation: round-by-round knowledge error gives straight-line extraction

A proof is compiled from an interactive oracle proof by Merkle trees and chained challenges. Let each round have
knowledge error `κ`, and let a uniform value meet a given digest with chance `r2`. Then the extractor fails with chance
at most `h κ + h^2 r2 / 2` after `h` classical calls of the hash, and at most `yFR^2` after calls in superposition.
-/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop.Compile Aggregate.Iop.Chains
open Compressed (DB)

/-- The program can end with the value `a` on the values that `R` holds. -/
def Ends {C V α : Type} (R : DB C V) : Common.Prog C (fun _ => V) α → α → Prop
  | .ret b, a => b = a
  | .draw _ k, a => ∃ x, Ends R (k x) a
  | .ask c k, a => ∃ v, R c = some v ∧ Ends R (k v) a

/-- A verifier with its relation and an extractor that reads a log of classical calls and a database. -/
structure Compiled (C V Stmt : Type) where
  (Wit Pf : Type)
  rel : Stmt → Wit → Prop
  verify : Stmt → Pf → Common.Prog C (fun _ => V) Prop
  extract : DB C V → DB C V → Stmt → Pf → Wit

namespace Compiled
variable {C V Stmt : Type} [Fintype C] [Fintype V] [Nonempty V] (X : Compiled C V Stmt)
/-- The proof system. For a classical prover the database is the log. -/
abbrev system : ProofSystem Stmt := ⟨C, V, X.Wit, X.Pf, X.rel, X.verify, fun R => X.extract R R⟩
/-- The verifier makes at most `c` calls. If it accepts on the log `R` and the extractor fails on `R` and a database
`D` that holds `R`, then `bad R D`. -/
def Fails (c : ℕ) (bad : DB C V → DB C V → Prop) : Prop :=
  (∀ x π, (X.verify x π).Calls (fun _ => true) c) ∧ ∀ x π R D, Ends R (X.verify x π) True → R.Within D →
    ¬ X.rel x (X.extract R D x π) → bad R D
/-- Both bounds, where `n` counts the prover's classical calls, and `q` its calls in superposition in `d` layers. -/
def Bounds (N : NumsFR) (c : ℕ) : Prop :=
  (X.system.Extracts fun n => (n + c) * N.κ + (n + c) ^ 2 * N.r2 / 2) ∧
    ∀ [AddCommGroup V] (a e : ℝ), 0 < a → 0 < e →
      Quantum.QExtracts X.system X.extract fun q d n => yFR N q d (n + c) ((n + c) * N.κ) a e ^ 2
end Compiled

/-- A check whose first call hashes a key list to its identifier. `rest` gets the value of that call, and `name` is the
input whose hash gives the key of the later calls on rounds and trees. -/
structure Check (T : Sorts) (Stmt : Type) where
  (Wit Pf : Type)
  rel : Stmt → Wit → Prop
  list : Stmt → T.Keys
  name : Stmt → Pf → T.Val → Cell T
  rest : Stmt → Pf → T.Val → Common.Prog (Cell T) (fun _ => T.Val) Prop
  extract : DB (Cell T) T.Val → DB (Cell T) T.Val → Stmt → Pf → Wit

/-- Calls on key lists carry no key, and all other calls carry the key `k`. -/
def keyCell {T : Sorts} {I : Type} (k : I) : Cell T → Option I × Cell T
  | .keys l => (none, .keys l)
  | c => (some k, c)

namespace Check
variable {T : Sorts} {Stmt I : Type} (X : Check T Stmt)
/-- The check on one copy of the hash. -/
abbrev plain : Compiled (Cell T) T.Val Stmt :=
  ⟨X.Wit, X.Pf, X.rel, fun x π => .ask (.keys (X.list x)) (X.rest x π), X.extract⟩
/-- The check with one more call, on `name`, whose value `w` keys the later calls on rounds and trees by `key w`. The extractor reads that
copy of the hash. -/
abbrev keyed (key : T.Val → I) : Compiled (Option I × Cell T) T.Val Stmt where
  Wit := X.Wit
  Pf := X.Pf
  rel := X.rel
  verify x π := .ask (none, .keys (X.list x)) fun u => .ask (none, X.name x π u) fun w =>
    (X.rest x π u).via fun c => Common.call (keyCell (key w) c)
  extract R D x π := ((R (none, .keys (X.list x))).bind fun u => R (none, X.name x π u)).elim
    (X.extract (fun _ => none) (fun _ => none) x π) fun w => X.extract (R ∘ keyCell (key w)) (D ∘ keyCell (key w)) x π
end Check

/-- **Compilation.** The cells are those of chained rounds and Merkle trees, and each class of proofs has
round-by-round knowledge error `κ` (`Rules`). On one copy of the hash, let a failure show a run that the game accepts
while its extractor fails, or two cells of one label with one digest. Then the keyed check has both bounds. -/
def Compile : Prop :=
  ∀ (T : Sorts) (I : Type) [Fintype (Cell T)] [Fintype I] [Fintype T.Val] [Nonempty T.Val] [Fintype T.Y] (G : Game T)
    (N : NumsFR) (Stmt : Type) (X : Check T Stmt) (key : T.Val → I) (c : ℕ), Rules G N → N.Ok →
    X.plain.Fails c (fun R D => G.Err R D ∨ G.system.sys.ST D) → (X.keyed key).Bounds N (c + 1)

/-- The bounds for any family of chains over a database that meets the counts of `MeetsFR`. -/
def CompileChains : Prop :=
  ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty V] (S : SysFR C V) (N : NumsFR) (Stmt : Type)
    (X : Compiled C V Stmt) (c : ℕ), MeetsFR S N → N.Ok → X.Fails c (fun _ D => S.sys.PP D) → X.Bounds N c

end Aggregate.Outer
