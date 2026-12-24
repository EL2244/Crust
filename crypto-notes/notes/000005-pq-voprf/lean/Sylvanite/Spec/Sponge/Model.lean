import Sylvanite.Spec.Final.Model
/-!
The sponge with one block of output over a public permutation, and the simulator that shows it
indifferentiable from a random oracle.
-/
namespace Sylvanite
open Final

/-- Messages `M`, blocks `R` (the rate part of the state) and the capacity part `C`. -/
structure Sponge (M R C : Type) where
  xor : R → R → R
  xor_xor : ∀ a b, xor a (xor a b) = b
  iv : R × C
  pad : M → List R
  pad_ne : ∀ m, pad m ≠ []
  unpad : List R → Option M
  unpad_iff : ∀ p m, unpad p = some m ↔ pad m = p

/-- A call of the permutation or of its inverse. -/
inductive PermQ (B : Type)
  | fwd (x : B)
  | inv (y : B)

def PermQ.ans {B : Type} (π : Equiv.Perm B) : PermQ B → B
  | .fwd x => π x
  | .inv y => π.symm y

namespace Sponge
variable {M R C : Type} (S : Sponge M R C)

def absorb (f : R × C → R × C) (p : List R) : R × C :=
  p.foldl (fun s b => f (S.xor s.1 b, s.2)) S.iv

/-- The rate part of the state after the last block. -/
def hash (f : R × C → R × C) (m : M) : R := (S.absorb f (S.pad m)).1

/-- The permutation is drawn from `D`. Hash queries are answered by the sponge over it, and the
adversary may also call it in both directions. -/
noncomputable def model (D : PMF (Equiv.Perm (R × C))) : Model M fun _ => R where
  E := PermQ (R × C)
  RE _ := R × C
  σ := Equiv.Perm (R × C)
  init := D
  step
    | .inl q, π => PMF.pure (q.ans π, π)
    | .inr m, π => PMF.pure (S.hash π m, π)
  cost _ := 1

/-- The calls of the permutation that a query stands for. -/
def calls : PermQ (R × C) ⊕ M → ℕ := Sum.elim (fun _ => 1) fun m => (S.pad m).length

/-- Counts the messages of more than `l` blocks. -/
def long (l : ℕ) : PermQ (R × C) ⊕ M → ℕ :=
  Sum.elim (fun _ => 0) fun m => if l < (S.pad m).length then 1 else 0

variable [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C]
  [DecidableEq M]

/-- The random-permutation model. -/
noncomputable def rpm : Model M fun _ => R := S.model (PMF.uniformOfFintype _)

/-- The state `(out, cap)` that the answers so far give to the blocks `path`. -/
structure Node (R C : Type) where
  cap : C
  path : List R
  out : R

/-- The simulator's tables: the pairs of input and output, and the states reached from `iv`. -/
structure Tab (R C : Type) where
  pairs : List ((R × C) × (R × C))
  nodes : List (Node R C)

def start : Tab R C := ⟨[], [⟨S.iv.2, [], S.iv.1⟩]⟩

/-- The simulator for messages of at most `l` blocks. A new input whose capacity part was reached
from `iv` in fewer than `l` blocks extends that path by one block; if the path is a padded message,
the rate part of the answer is the oracle's value. All else is uniform. It asks the oracle at most
once per call. -/
noncomputable def sim (l : ℕ) : PermQ (R × C) → Tab R C → Comp M (fun _ => R) ((R × C) × Tab R C)
  | .fwd x, t =>
    match t.pairs.lookup x, t.nodes.find? fun n => n.cap = x.2 ∧ n.path.length < l with
    | some y, _ => pure (y, t)
    | none, none => (fun y => (y, { t with pairs := (x, y) :: t.pairs })) <$>
        Comp.coin (PMF.uniformOfFintype _)
    | none, some n => do
      let p := n.path ++ [S.xor n.out x.1]
      let a ← (S.unpad p).elim (Comp.coin (PMF.uniformOfFintype R)) Comp.ask
      let c ← Comp.coin (PMF.uniformOfFintype C)
      pure ((a, c), ⟨(x, (a, c)) :: t.pairs, ⟨c, p, a⟩ :: t.nodes⟩)
  | .inv y, t =>
    match t.pairs.find? (·.2 = y) with
    | some e => pure (e.1, t)
    | none => (fun x => (x, { t with pairs := (x, y) :: t.pairs })) <$>
        Comp.coin (PMF.uniformOfFintype _)

/-- A random oracle, with the simulator in place of the permutation. -/
noncomputable def ideal (l : ℕ) : Model M fun _ => R :=
  (rom M fun _ => R).extend (S.sim l) S.start fun _ => 1

/-- Programs that ask the permutation, its inverse and the hash function. -/
abbrev Prog (M R C : Type) := Comp (PermQ (R × C) ⊕ M) (SumR (fun _ => R × C) fun _ => R)

/-- Indifferentiability: no program that stands for at most `N` calls of the permutation and hashes
no message of more than `l` blocks tells the two models apart with advantage above `ε N`. -/
def Indiff (l : ℕ) (ε : ℕ → ENNReal) : Prop :=
  ∀ (α : Type) (c : Prog M R C α) (N : ℕ), c.Cost S.calls N → c.Cost (S.long l) 0 →
    Close (ε N) (S.rpm.run c) ((S.ideal l).run c)

end Sponge
end Sylvanite
