import Aggregate.Statement.LazyShown
import Aggregate.Trees.Statement.Bounds
import Fips204.Witness.Vectors
/-! # Tree Moraine: the sum at the tree game, with counts -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Form Aggregate.Descent Aggregate.Tree.Rec Digest.Family
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes)
open Fips204 (real)

/-- **The classical bound at the tree game.** If the lists pass their tests, a forger with `n` calls of the outer hash is
bounded by the extraction error and, for each honest key, ring-LWE, EUF-CMA, 2^-276 and the player's chance in the tree
game at depth `J`, which is an assumption on the fixed inner hash. With `t` reads and lists of under `L` keys, each reduction
reads or makes at most `t + L` entries. The forger asks for no more signatures than the adversary, and the player for no more salts
than it registers lists. The bound has content at `onRequest`, since a salt function in the set-up is drawn whole.

Limits. Roots and keys are free, and the game is an assumption on the inner hash only where the root comes from that hash
(`Fixed.hashed`). Its challenger draws 2^64 streams and tests the trapdoor on all of them. The game differs from the note's in both
directions, as `Aggregate.Trees.Statement.Form` says. No theorem gives lists that pass the tests. Signers are hedged. -/
def AtTreeGame : Prop := ∀ F J f b U n (B : Lazy.Reader (scheme F J f b) U) lose, f.Tested → Hashes B.whole n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let solver (u : Fin U) :=
    Lazy.mix treeRing 0 (Streams.written source (Lazy.tester pointwise named B (aim u) (· = u) (Relation (fixed F f) J)))
  (advantage B.whole.machine ≤ error n + ∑ u, (Lazy.lwe _ (solver u) +
    (mldsa65 real b).euf .closed (Lazy.forger pointwise named B (aim u) (· = u) u) + (1 / 2 ^ 276 +
      (Lazy.player named B (aim u) (· = u)).wins fun h y => Win (shape f) J (out (run F J f b) h (moveOf F J f b lose y))))) ∧
  ∀ u, (∀ t L, B.Reads named t L → (solver u).Calls (fun _ => true) (t + L) ∧
      (∀ pk k, (Lazy.forging pointwise named B (aim u) (· = u) u pk k).Calls (·.isRight) (t + L)) ∧
      ∀ keys s, (Lazy.playing named B (aim u) (· = u) keys s).Calls (·.isRight) (t + L)) ∧
    (∀ m, B.Signs m → ∀ pk, (Lazy.forger pointwise named B (aim u) (· = u) u pk).Calls (fun _ => true) m) ∧
    ∀ c, B.Registers c → ∀ keys s, (Lazy.playing named B (aim u) (· = u) keys s).Calls (·.isLeft) c

/-- A control on registration, with salts on request: on some table, a submission on the list of one published key is admitted
once that list is registered, and nothing is admitted before a registration. It shows no witness of the relation, and no
drawn key on a uniform table. -/
def Admits : Prop := ∀ (F₀ : Fixed) J f b, let F : Fixed := { F₀ with salting := onRequest }
  (∃ T, ∃ o : Sub, o.list = [(Fips204.Witness.verify65.pk, 1)] ∧ (scheme F J f b).admitted T [(.inl o.list, o.salt)] o) ∧
  ∀ T o, ¬ (scheme F J f b).admitted T [] o

end Aggregate.Tree
