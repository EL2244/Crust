import Aggregate.Circuit.Statement.Fidelity.Lists
import Aggregate.Circuit.Statement.Fidelity.Small
import Aggregate.Circuit.Statement.Fidelity.Whole
import Aggregate.Trees.Statement.CoreRecorder
import Aggregate.Trees.Statement.Gadgets

/-!
# The whole circuits of the tree, and the test that they stand in the term lists

This file imports no library, so that a driver can run it on machine words.
-/

namespace Aggregate.Tree.Rec
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Pins

/-- The two classes of inner proof, with the keys of this form. -/
def inner8 : Cls := { c8 with vk := [0x16bbb0e1c05cfaf4, 0x7aaaffb0527bd956, 0x770d26b4bfe9f1a4, 0x6013e2a3474dc926,
  0x6fa119f1558cca73, 0x9324f295fd0913db, 0x0c6ee7dd5eaa9dd3] }
@[inherit_doc inner8]
def inner10 : Cls := { c10 with vk := [0x077b807cce26cd47, 0x68bc5bea9a039d93, 0x23a77c6fb6805c93, 0xa431d858b6dddbe9,
  0x0208880c8c15b334, 0x56a88c656c5d9afa, 0xdcf31b8d533a5f90] }

/-- The three sizes, and for each one the class of its inner proofs and its middle system. -/
def sizes : List Size := [⟨8, 8⟩, ⟨10, 10⟩, ⟨14, 10⟩]
@[inherit_doc sizes] def Size.inner (c : Size) : Cls := if c.ln = 8 then inner8 else inner10
@[inherit_doc sizes] def Size.kind (c : Size) : Core.Kind :=
  let small := c.lc = 8
  { mu := 20, lu := 6, nb := if small then 128 else 149, na := 29, lf := 8, mi := 14, sl := if small then 13 else 14
    cut := if small then 344064 else 229376, MU := 20, M := 19, len := c.sum true + 3960
    a := ⟨6, 7, 22, 7, 60⟩, b := ⟨5, 10, 20, 7, 41⟩, basis := Paths.cantor.take 64, unfrob := unfrob }
/-- The stack of the middle systems. -/
def stack : Stack := ⟨20, 19, 4⟩

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R)

/-- The verifier of one child. -/
def child (c : Size) (_ : Nat) : M R (Child R (Core.Out R)) := do
  let o ← Core.core O (salt O) c.kind
  pure ⟨o.stmt, o.fresh, o⟩

/-- The three circuits. -/
def wholeWrap (c : Size) := wrapCircuit O c c.inner.descPre c.inner.coms
  (All.verifyRing O lb ⟨c.inner, 0, 1, 0, stack⟩ 0) (·.rest.1.clear) (·.rest.2.1) (Core.foldAll O stack)
@[inherit_doc wholeWrap] def wholeJoin (c : Size) := joinCircuit O c (child O c) (Core.foldAll O stack)
@[inherit_doc wholeWrap] def wholeOuter (c : Size) (k : Nat) := outerCircuit O c k (child O c) (Core.foldAll O stack)

/-- The layout of a middle system. -/
def Size.lay (c : Size) : Tie.Lay :=
  let y := c.kind; ⟨y.mu, y.lu, 0, y.nb, y.na, y.mi, y.sl, y.cut, y.MU, y.M, 4⟩
/-- The small system byte of each outer circuit, with its size, its count of children and its layout. The byte plus 2
names the fast system on the same circuit. -/
def outers : List (Nat × Size × Nat × Tie.Lay) := [
  (157, ⟨8, 8⟩, 1, ⟨18, 6, 0, 46, 1, 12, 8, 36864, 18, 17, 1⟩), (161, ⟨8, 8⟩, 2, ⟨19, 6, 0, 91, 1, 13, 8, 73728, 19, 18, 1⟩),
  (165, ⟨8, 8⟩, 4, ⟨20, 6, 0, 181, 1, 14, 8, 147456, 20, 19, 1⟩),
  (173, ⟨10, 10⟩, 1, ⟨18, 5, 0, 94, 1, 12, 9, 32768, 18, 17, 1⟩), (177, ⟨10, 10⟩, 2, ⟨19, 5, 0, 185, 1, 13, 9, 65536, 19, 18, 1⟩),
  (181, ⟨10, 10⟩, 4, ⟨20, 6, 0, 185, 1, 14, 9, 131072, 20, 19, 1⟩),
  (205, ⟨14, 10⟩, 1, ⟨18, 5, 0, 95, 2, 12, 9, 28672, 18, 17, 1⟩), (209, ⟨14, 10⟩, 2, ⟨19, 6, 0, 94, 2, 13, 9, 57344, 19, 18, 1⟩),
  (213, ⟨14, 10⟩, 4, ⟨20, 6, 0, 186, 4, 14, 9, 114688, 20, 19, 1⟩)]

/-- The list with table `ty` in the place of table 0. -/
def pick (L : Tie.Terms) (ty : Nat) : Tie.Terms :=
  { L with dims := L.dims.set! 0 (L.dims.getD ty (0, 0, 0))
           terms := (L.terms.filter (·.ty = ty)).map fun t => { t with ty := 0 } }
/-- The test that the recording `s` stands in table `ty` of a list. -/
def tie (ly : Tie.Lay) (ty : Nat) (bytes : List UInt8) (P : Tie.Cert) (s : Sh Q) : Bool :=
  match Tie.read bytes with
  | some L => Tie.check Tie.valQ (pick L ty) ly P s
  | none => false

open Aggregate.Iop.Fidelity.Built (shortLog shortPath) in
/-- The test that the inner verifier in a wrap hashes short inputs. -/
def small (c : Size) : Bool :=
  let r := (wholeWrap ops Q.limb c {}).1.1.left.rest
  shortLog r.2.2.2 && (r.1.opened ++ r.1.rest.opened).all fun o => shortPath o.row o.kids

end Aggregate.Tree.Rec
