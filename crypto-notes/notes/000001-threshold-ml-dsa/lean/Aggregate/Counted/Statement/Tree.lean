import Aggregate.Counted.Statement.TwoLayer
import Aggregate.Trees.Statement.Bounds
/-! # Tree Moraine, with counted reductions at the top

The bound of `Aggregate.Tree.OnDemand`, with salts on request and with programs of the step machine for its forgers, testers
and players. Models, extractors, lent routines, prices, the lists that are admitted and what is not counted are as in `Statement.TwoLayer`, with ring-LWE of degree
4,096 and one sample for an entry. The root, the keys of the systems and the term lists are free, so the prices and the inner game
have content only at the built ones. The bound ends at the inner game of the whole tree. The player here is a program with lent routines around an
adversary whose work is not counted. `Statement.WholeTree` joins it to the descent for an adversary that is a program. -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Form Digest.Family
open Fips204 (real Bound)
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cell)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr)
open Cost.Data (code)

instance : Data (RP treeRing) := inferInstanceAs (Data (Fin 4096 → ZMod Digest.P))
/-- The free fields, the depth, the term lists, the extractor, the signers' bounds on loops and registration's bound on draws. -/
structure Grown where (F : Tree.Fixed) (J : ℕ) (f : Tree.Files) (e : Reading Tree.Claim) (b : Bound) (v : ℕ)
/-- The fields with salts on request, and the model's check. -/
abbrev Grown.asked (i : Grown) : Tree.Fixed := { i.F with salting := Tree.onRequest }
@[inherit_doc Grown.asked] abbrev Grown.check (i : Grown) := Tree.check (Tree.fixed i.asked i.f) i.J
/-- The tree up to depth `J` with the extractor `e`. The check and the relation stay the same. -/
def Grown.form (i : Grown) : Form (mldsa65 real i.b) Tree.digest := { Tree.scheme i.asked i.J i.f i.b with
  proof := (Outer.Check.keyed { i.check with extract := i.e } Reader.cv).system
  digest := (Tree.scheme i.asked i.J i.f i.b).digest }
/-- The scheme on the wire. The adversary's output is the list with weights, its salt, the shown commitment, the message and the
bytes. A refused list leaves an empty list and no bytes. -/
def treeSetting (i : Grown) : Setting where
  Γ := mldsa65 real i.b
  Place := Addr
  Y := Lst × Iop.KeyLists.Salt × Words Reader.Nw × Bytes × Bytes
  D := Tree.digest
  F := i.form
  P := Tree.pointwise
  names := Tree.named
  most := 16385
  addr := Iop.KeyLists.addr
  said y := ((⟨if Expands i.v 16384 y.1 then y.1 else [], y.2.1, y.2.2.1, y.2.2.2.1,
    if Expands i.v 16384 y.1 then y.2.2.2.2 else []⟩ : Tree.Sub), ())
  cell := inferInstanceAs (Data (Option (Fin 8 → Word) × Cell Reader.Srt))
  value := inferInstanceAs (Data (Fin 110 → Word))
  entry := inferInstanceAs (Data (Draws 8600))
  list := letI : Data Tree.Name := ⟨fun s => code s.1⟩; inferInstanceAs (Data (Lst ⊕ Tree.Name))
  salt := inferInstanceAs (Data Iop.KeyLists.Salt)
  someOut := ⟨([], 0, Reader.cut [], [], [])⟩
instance (i) : Data (treeSetting i).P.Secret := inferInstanceAs (Data (Fin 1 → Secret treeRing))
instance (i) : Data (treeSetting i).P.Coins :=
  inferInstanceAs (Data ((Fin 1 → (Fin 1 → RP treeRing) × (Fin 1 → Coins treeRing 6)) × Draws 8600))
/-- The extractor follows the model's. -/
def Grown.Good (i : Grown) : Prop := Follows i.check.extract i.e
/-- **The bound for the tree.** For each key there are one tester against ring-LWE, one forger and one player. The model's own
extractor is one of those that follow it, and gives the form of `Aggregate.Tree`. -/
def TreeBound : Prop := (∀ i : Grown, i.e = i.check.extract → i.Good ∧ i.form = Tree.scheme i.asked i.J i.f i.b) ∧
  ThreePrograms treeSetting Grown.Good treeRing (fun _ => Tree.source.write) (fun _ => wordsOfTable) (fun _ => tableOfWords) 1703 Tree.error
/-- **The bound at the prices.** -/
def TreePriced : Prop := ThreePriced treeSetting (fun i => i.Good ∧ i.b = Forgers.priced ∧ i.v = 1024) treeRing
  (fun _ => Tree.source.write) (fun _ => wordsOfTable) (fun _ => tableOfWords) 1703 Tree.error
end Aggregate.Planted
