import Aggregate.Counted.Statement.Tree
import Aggregate.Counted.Statement.Whole
import Aggregate.Trees.Statement.Costed
/-! # Tree Moraine, from a forger that is a program

`Tree.WholeCosted` assumes that the player for each honest key wins no more often than the programs of cost `g`. Here the forger
is a program, and the player is one named program that runs it. So the bound is a reduction from the forger to ring-LWE, EUF-CMA
and the tree game at depth `J`. The program's text is the forger's and under 2^14 symbols more. Its steps are the forger's, above
2^96 for the end, and the prices of `MoverSteps` for each move. At 2^17.2 gates a call, the unit in which
security/recursion-inner-game.md takes a factor of 11 on the forger's cost, a call of either hash on 2^11 bits adds a factor under 4.
A read adds one near 64 if the attacker pays for one block of the stream's 807. A long call adds more if the attacker keeps the
state after a prefix. Requests lie outside the factor: 2^64 under each of 16,384 keys add over 2^117 steps.

**Below depth J.** The two premises for each level (sound folds, and an extractor of cost `grow g` for each program) and the game
at depth 0 are assumed, as in `Tree.WholeCosted`. Together they assume as much as a hard game at depth `J`
(`Costed.Format.Circle`), so this part is no reduction. The descent counts text and steps as one number `G`, above 2^96, so these
games are read for programs with some 5 `G` bits of advice on the fixed inner hash. Growth caps the depth: hand counts under the
proved terms for advice give 2 levels at the factor 11 (security/recursion-tree.md) and 1 or 2 at 64, against a default cap of 7.
Lean proves no depth at real parameters.

**Lent routines.** All programs of these games, the forger too, may call key generation, signing, the check and the extractor of
the outer proof at their prices, on inputs of their own making. The extractor is the model's on logs with no clash and gives 0
on the others, so it makes no choice. Prices, the fee of the step down, the free fields and the limits on memory and units are
those of `Statement.TwoLayer` and `Tree.format`. The tests on the term lists are run by a program, and checked by the kernel on modules that run/aggregate-kernel-tree.sh generates. The forger calls
no private oracle. No win of the joined program is shown, and nothing here is quantum. -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Form Digest.Family
open Aggregate.Iop.Fields (K)
open Cost.Data (code)
open Forgers (Signs)
variable (i : Grown)

instance : Nonempty (treeSetting i).Place := inferInstanceAs (Nonempty Iop.KeyLists.Addr)
instance : Data (treeSetting i).D.Trapdoor := inferInstanceAs (Data Tree.digest.Trapdoor)
instance : Nonempty (treeSetting i).D.Trapdoor := inferInstanceAs (Nonempty Tree.digest.Trapdoor)
/-- The move that is written for a pair: list, salt and message, the outer system's byte, the words of the witness, and the number
of the first child whose tuple holds the pair's index. It reads no trapdoor. -/
def written (y : (treeSetting i).Y) (w : ℕ → K) (e : Bytes × Bytes) : Tree.Said := let o : Tree.Sub := ((treeSetting i).said y).1
  ((o.list, o.salt, o.msg), .inl o.seen.cls, wordsOfTable w, .ofNat 8 (((Tree.outerOf i.f o w).bind fun n =>
    (Tree.child i.f o w ((Tree.keys o.list).idxOf e.1)).map fun k => ((Tree.shape i.f).kids n).findIdx (· = k)).getD 0))
/-- The prices of the two-layer form, but for entries, which this player only passes on. -/
def moverPrices : Prices := { layerPrices 0 with entry := 2 ^ 21 }
/-- The routines of the player that writes this move, or an empty one if no pair is forged. -/
def lent : Library := library (mover (X := treeSetting i) (written i) (([], 0, []), .inr false, [], 0)) moverPrices
/-- The tree's format, which lends these routines. -/
def lending (lose : Tree.Play i.f) (fair : ∀ j v, ((lent i).box j v).Calls (fun _ => true) ((lent i).fee j v)) :
    Costed.Format (treeSetting i).F (Tree.shape i.f) Tree.Sub := let M := Tree.format i.F i.J i.f i.b lose
  { Said := Tree.Said, Words := List Iop.Word, move := M.move, lose := lose, serves := M.serves, reads := M.reads, next := M.next
    fee := M.fee, room := M.room, long := M.long, top := 13, lent := lent i, lentFair := fair }
/-- What the tree game fixes, from the challenger's view. -/
def fixes (h : (treeSetting i).F.Held) : Tree.Sub → (Tree.shape i.f).Run :=
  Tree.run i.asked i.J i.f i.b ⟨h.place, h.trapdoor, h.table, h.salt, h.lists⟩

/-- The extractor gives 0 on a log with a clash, and the bounds on loops are those at which the prices are set. -/
def Grown.Plain : Prop := (i.e = fun R D x π => if Flat.plain.game.system.sys.ST D then 0 else i.check.extract R D x π) ∧
  i.b = Forgers.priced ∧ i.v = 1024
/-- The steps of the reduction around the forger. -/
def moverSteps (U : ℕ) (x : Caps) : ℕ := steps moverPrices U (2 ^ 20) 1703 (2 ^ 25) (2 ^ 13) (2 ^ 29) 1 16385 0 x
/-- For up to 16,384 honest keys and an output of 2^32 bits they are at most 2^97, 2^40 for each request or corruption, 2^24 for each
read, 2^18 for each call of either hash or registration, 2^7 for each bit sent and 2^12 more for each bit of a request. -/
def MoverSteps : Prop := ∀ U ≤ 16384, ∀ x : Caps, x.o ≤ 2 ^ 32 →
  moverSteps U x ≤ 2 ^ 97 + x.q * 2 ^ 40 + x.r * 2 ^ 24 + (x.n + x.g) * 2 ^ 18 + x.t * 2 ^ 7 + x.m * 2 ^ 12

/-- **The joined bound, from a program.** Let the lists pass their tests, and let the forger be the code `a` with `g` steps and the
caps `x`. Testers `T` and forgers `M` are short programs around it, with the advantages of the reductions that `Aggregate.Lazy` writes
out. The player is the program `P u`, made of `N u`, `Z u` and `a`. The format is lawful, and under the premises for the levels,
with the term `adv` for advice, the descent bounds the player's chance. -/
def WholeCounted : Prop := ∀ U, ∃ (M T Z : Fin U → Reduction) (N : Fin U → Code),
  (∀ u, (M u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧ (T u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧ (N u).size + (Z u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size) ∧
  ∀ (i : Grown) lose, i.Plain → i.f.Tested → ¬ (Tree.shape i.f).rel lose.2.1 → ∃ fair, let D := lending i lose fair
    i.Good ∧ D.Lawful (fixes i) ∧ ∀ p a y g x,
    let X := treeSetting i; let B := ran X U D.library a (2 ^ 20) y
    let test r := tester (X := X) Tree.source.write X.F.proof.rel r
    let cost m k := steps p U (2 ^ 20) 1703 (2 ^ 25) (2 ^ 13) (2 ^ 29) m 16385 k x
    let aim (u : Fin U) (pk : Fin U → Bytes) := X.addr (pk u)
    let uf u := X.Γ.euf .closed (around (forger X) p (Signs X.Γ) (M u) B)
    let lwe u r := Lazy.lwe treeRing (around (test r) p (Sampled X treeRing) (T u) B ())
    let P u := joined (N u) (Z u) a (g + moverSteps U x)
    let won u := Descent.pr ((D.programs (fixes i)).law (P u)) (Descent.Win _ i.J)
    Within X U D.library a (2 ^ 20) g → Capped B x →
    (∀ u, (Runs (forger X) p X.Γ.PK (Signs X.Γ) (M u) B (2 ^ 20) (2 ^ 20) (cost 0 x.k) ∧
        uf u = X.Γ.euf .closed (Lazy.forger X.P X.names (reader B) (aim u) (· = u) u)) ∧
      ∀ r, Runs (test r) p Unit (Sampled X treeRing) (T u) B 1 (2 ^ 20) (cost 1 0) ∧ lwe u r = Lazy.lwe treeRing (Lazy.mix treeRing r
        (rewritten Tree.source.write (Lazy.tester X.P X.names (reader B) (aim u) (· = u) X.F.proof.rel)))) ∧
    advantage (reader B).whole.machine ≤ Tree.error x.n + ∑ u, (∑ r, lwe u r + uf u + (1 / 2 ^ 276 + won u)) ∧
    ∀ grow εF εK adv u, D.Premises (fixes i) grow εF εK adv i.J → won u ≤ D.bound (fixes i) grow εF εK adv i.J (P u).cost
end Aggregate.Planted
