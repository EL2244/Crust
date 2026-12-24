import Aggregate.Built.Statement
import Aggregate.High.Statement.Circuit
import Aggregate.Kernel.Statement.Dump
import Aggregate.RingForm.Statement.Circuit
import Aggregate.Trees.Statement.Node
import Aggregate.Unregistered.Statement.Circuit
/-! # The premises on lists, at the files of a dump

The theorems about the built circuits have tests on term lists and placements as premises. Each claim here states that the premises of one form
hold at the files of a dump, under the premises about keys and registration, which mention no files. The scripts run/aggregate-kernel*.sh prove
these claims at the dump of the files written by the prover's code. -/

namespace Aggregate.Kernel.Dump

open Aggregate.Iop Aggregate.Iop.Fidelity

variable (d : Dump)

/-- The list and the placement of the system byte `b`. A fast system shares both files with the small system two bytes below it. -/
def listOf (b : ℕ) : List UInt8 := d.list (if b % 4 < 2 then b else b - 2)
@[inherit_doc listOf] def placementOf (b : ℕ) : Tie.Cert := d.placement (if b % 4 < 2 then b else b - 2)

/-- The module digest: the three tests, which the tie to the code takes, and the premises of `Aggregate.Built`. -/
def PassesModule : Prop := Mod.Fidelity.End.Passed d.listOf d.placementOf ∧
  ∀ F₀, Set.InjOn (Mod.Fidelity.End.names F₀) {b | b ∈ Mod.Fidelity.End.bytes} → F₀.eA = Aggregate.Built.expand →
    Aggregate.Built.Premises F₀ d.listOf d.placementOf

/-- The ring digest: the three tests, the premises of `Aggregate.RingForm`, and those of `Aggregate.High` near category 3. -/
def PassesRing : Prop := RingForm.Pinned.Passed d.listOf d.placementOf ∧
  (∀ F₀, Set.InjOn (Pinned.names F₀) {b | b ∈ RingForm.Rec.bytes} → RingForm.Tabled F₀ d.listOf ∧
    (F₀.eA = Aggregate.Built.expand → RingForm.Premises F₀ d.listOf d.placementOf)) ∧
  ∀ F₀, Set.InjOn (High.names F₀) {b | b ∈ High.bytes} → High.Premises F₀ d.listOf d.placementOf

/-- Unregistered keys: the premises of `Aggregate.Unregistered`, at the salt of the pair table that the build fixes. -/
def PassesUnregistered : Prop := ∀ key, Set.InjOn (Unregistered.names key) {b | b ∈ Pinned.Any.bytes} →
  Unregistered.Premises [7048132957655204542, 17474300588860352656, 13633248509176334265, 14498002123531039607,
    12002783651135655682, 14763913741280315808, 18269248724196326650] key d.listOf d.placementOf

/-- Trees: the tests of `Aggregate.Tree`. For the size class N, the number 300 + N names the middle list and the placement of the join, and 400 + N
the placement of the wrap. -/
def PassesTree : Prop := Tree.Files.Tested
  { middle c := d.list (300 + c.lc)
    middlePlace c k := d.placement (300 + 100 * k + c.lc)
    outer := d.list
    outerPlace := d.placement }

end Aggregate.Kernel.Dump
