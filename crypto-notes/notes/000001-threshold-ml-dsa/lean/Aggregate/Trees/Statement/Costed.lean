import Aggregate.Costed.Statement
import Aggregate.Trees.Statement.Form
open Aggregate.Iop.KeyLists

/-!
# The tree's descent, for programs with counted steps

`Descends` and `Whole` leave the cost of players free, and a cost that counts no work meets their premises. Here players
are programs of the step machine (`Aggregate.Costed`), with salts on request. A move is written in the machine's own
codes: the list with weights of 64 bits, the salt, the message, the kind of node, at most 2^22 words of a witness and
the number of a child.

The step down is written out. It reads one stream for each key, tests at most four tuples by a division
(`Costed.passes`) and a signature check, and is lent at 2^50 steps beside the bits of its input. That fee is counted by
hand (16,384 keys at three products of degree 4,096 each), with the term lists as a part of the routine. Validity is read
with no bound on the loops of ML-DSA, so the fee holds for keys and signatures on which these loops are short.

Two premises for each level speak of bounded work: folds are sound, and each program has an extractor of cost `grow g`.
They are one assumed inequality between games, and the hardness of each level meets them (`Costed.Format.Circle`). The
growth caps the depth. Errors, growth and the value at depth 0 are put in by hand (security/recursion-tree.md), with no rate
from gates to steps. Under the proved terms for advice such counts give 2 levels. A third premise joins the forger to
programs: its player wins no more often than the programs of cost `g`. It speaks of a chance and not of work, so the bound
is no reduction from the forger. The forger's cost is not counted, `g` meets it in this premise alone, and no claim here codes that player, which runs the
forger, the honest parties and the list decoder. `Planted.WholeCounted` does, for a format with lent routines. Players, testers and forgers at the top hold the whole table.

The game at depth 0 stays an assumption on the fixed inner hash, for programs that hold advice on it and get their salts
afterwards. Roots and keys are free, and the games have content where the root comes from the inner hash
(`Fixed.hashed`). No win is shown. The game differs from that of the note as `Descends` says, and also caps weights, which
`Taken` does not. Nothing here is quantum.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family Aggregate.Tree.Rec Aggregate.Descent Cost
open Cost.Data (code)
open Aggregate.Iop.KeyLists (Lst Addr Salt addr)
open Aggregate.Iop.Fields (K)
open Common (Bytes)
open Fips204 (real)

variable (F : Fixed) (J : ℕ) (f : Files) (b : Fips204.Bound)
/-- The scheme with salts on request. -/
def Fixed.asked : Fixed := { F with salting := onRequest }
instance : Data Name := ⟨fun s => code s.1⟩
instance : Data (scheme F.asked J f b).List' := inferInstanceAs (Data (Lst ⊕ Name))
instance : Data (scheme F.asked J f b).Salt := inferInstanceAs (Data KeyLists.Salt)
instance : Data digest.Entry := inferInstanceAs (Data (Fin 8600 → Fin (2 ^ 48)))
instance : Data digest.Trapdoor := ⟨fun k => code fun u : Fin 4096 => (k : Digest.Family.Trapdoor treeRing) 0 0 u⟩
instance : Nonempty digest.Trapdoor := ⟨(0 : Digest.Family.Trapdoor treeRing)⟩

/-- List, salt and message; an outer system's byte, or whether a middle node is a wrap; the words; the child. -/
abbrev Said : Type := (Lst × KeyLists.Salt × Bytes) × (Cls ⊕ Bool) × List Word × Fin 8
/-- Words as a table, and the named values as a submission with the bytes `y`. -/
def tableOf (w : List Word) (i : ℕ) : K := Fields.word (w.getD i 0).val
@[inherit_doc tableOf] def Said.sub (s : Said) (y : Bytes := []) : Sub := ⟨s.1.1, s.1.2.1, ⟨[], Nat.zero_le _⟩, s.1.2.2, y⟩
variable (lose : Play f)
/-- The list, its keys and weights, the message and the words keep their lengths. -/
def Said.Small (s : Said) : Prop := s.1.1.length ≤ 16384 ∧ (∀ e ∈ s.1.1, e.1.length = 1952 ∧ e.2 < 2 ^ 64) ∧
  s.1.2.2.length ≤ 207 ∧ s.2.2.1.length ≤ 2 ^ 22
/-- The move that is read from what a program writes. -/
def Said.move (s : Said) : Play f :=
  let n := s.2.1.elim (fun c => (outerOf f (s.sub [c]) (tableOf s.2.2.1)).getD lose.2.1)
    fun w => f.node (sizeOf s.1.1.length) w.toNat (tableOf s.2.2.1)
  if s.Small then (s.sub, n, ((shape f).kids n).getD s.2.2.2 lose.2.2) else lose
/-- The test refuses the tuple of a child. -/
def refuses (r : (shape f).Run) (y : (parts f.entries).Obj) : Prop :=
  let t := match y with | .inner u z => (parts f.entries).tuple u z | .middle x _ i => x.tuple i
  ¬ Costed.passes r.trapdoor ⟨t.set, t.cs, t.ci, r.phase t.digest⟩
/-- The step down: move to the node of the words, and to its first child of lower level that the test refuses. -/
def next (j : ℕ) (a : Addr) (k : digest.Trapdoor) (T : Table) (y : Said × List Word) : Said :=
  match (y.1.move f lose).2.2 with
  | .middle x π _ => if y.1.Small ∧ x.level = j + 1 then
      let w := decide (π.1.run.code = 1)
      let r := run F.asked J f b ⟨a, k, T, (0 : KeyLists.Salt), []⟩ y.1.sub
      (y.1.1, .inr w, y.2, .ofNat 8 (((shape f).kids (f.node (sizeOf y.1.1.1.length) w.toNat (tableOf y.2))).findIdx
        fun c => refuses f r c ∧ (shape f).level c ≤ j)) else y.1
  | .inner .. => y.1
/-- The format of the tree game. An extractor adds the words of a witness of the middle system. -/
def format : Costed.Format (scheme F.asked J f b) (shape f) Sub where
  Said := Said
  Words := List Word
  move s := s.move f lose
  lose := lose
  serves y w := w.length ≤ 2 ^ 22 ∧ Satisfies f y (tableOf w)
  reads s := if s.Small then addr [] :: (keys s.1.1).map addr else []
  next := next F J f b lose
  fee := 2 ^ 50
  room := 2 ^ 15
  long := 2 ^ 30

/-- **The format is lawful,** so the descent and the counts of `Aggregate.Costed` hold for it. -/
def Lends : Prop := ∀ F J f b lose, f.Tested → ¬ (shape f).rel lose.2.1 → (format F J f b lose).Lawful (run F.asked J f b)
/-- **The format holds the top's moves.** If a witness is zero from place `N` on, as the list decoder's tables are, a winning
move from it can be written with `N` words, for weights of 64 bits. -/
def Writes : Prop := ∀ F J f b lose h (y : (scheme F J f b).Candidate) N, ¬ (shape f).rel lose.2.1 → (∀ i ≥ N, y.wit i = 0) →
  N ≤ 2 ^ 22 → (∀ e ∈ y.sub.list, e.2 < 2 ^ 64) →
  Win _ J (out (run F J f b) h (moveOf F J f b lose y)) →
  ∃ s : Said, s.1 = (y.sub.list, y.sub.salt, y.sub.msg) ∧ s.2.2.1.length = N ∧ Win _ J (out (run F J f b) h (s.move f lose))
/-- **Printed wins are rare for programs.** One of cost `g` wins under a salt whose seven words lie in a fixed set `Y` with chance
at most `g |Y| / 2^443`. -/
def PrintedCosted : Prop := ∀ F J f b lose (Y : Finset (Fin 7 → ℕ)) (g j : ℕ) (P : Costed.Program), f.Tested →
  ¬ (shape f).rel lose.2.1 → P.cost ≤ g → pr (((format F J f b lose).programs (run F.asked J f b)).law P)
    (fun o => Win (shape f) j o ∧ (fun i : Fin 7 => o.node.head.1.2.getD (14 + i) 0) ∈ Y) ≤ g * (Y.card / 2 ^ 443)
/-- **The joined bound, with programs below the top.** Let the lists pass their tests, let the premises hold for each level, and let the
player for each honest key win no more often than the programs of cost `g`. -/
def WholeCosted : Prop := ∀ F J f b lose U n (A : (scheme F.asked J f b).Adversary U) grow εF εK a g,
  let M := format F J f b lose; let run := run F.asked J f b
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  f.Tested → ¬ (shape f).rel lose.2.1 → Hashes A n → M.Premises run grow εF εK a J →
  (∀ u, (player A.machine (aim u) (· = u)).wins (fun h y => Win _ J (out run h (moveOf F.asked J f b lose y))) ≤
    M.value run J g) →
  advantage A.machine ≤ error n + ∑ u, (Streams.lweOf source (tester A.machine (aim u) (· = u) (Relation (fixed F.asked f) J)) +
    (mldsa65 real b).euf .closed (forger A.machine (aim u) (· = u) u) + (1 / 2 ^ 276 + M.bound run grow εF εK a J g))

end Aggregate.Tree
