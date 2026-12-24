import Aggregate.Circuit.Statement.Fidelity.Pinned
import Aggregate.Circuit.Statement.Fidelity.StackMeaning
import Aggregate.RingForm.Statement.Recorder
open Aggregate.Iop.Fidelity.Tie

/-!
# The inner proofs of the ring form at its pinned circuits: systems and tests

The twelve systems of the version byte 0x77, each with the fold on the entries of its list and its class of inner proof,
and three tests on each list's bytes, which run/aggregate-kernel-ring.sh proves in the kernel on the files of the build, in modules that it generates.
-/

open Classical Finset

namespace Aggregate.RingForm.Pinned
open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Fidelity.Tie Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fidelity.Pinned (Rest opened kind)
open Aggregate.Iop.Fields (K E4)

variable (name : ℕ → Shown.sorts.Dig) (file : ℕ → List UInt8) (P : ℕ → Cert)

/-- The class of inner proof of a circuit: that of its size, with the circuit's keys. -/
def classOf (y : All.Circuit) : Option Row := (classes.find? fun x => x.c.n = y.c.n).map fun x => { x with c := y.c }

/-- The system of a byte, with the entries of its list as its key. -/
noncomputable def system (b : ℕ) : Option (System Rest) :=
  (Rec.circuitOf b).bind fun y => (classOf y).bind fun x => (Rec.lays.lookup b).bind fun ly =>
  (Tie.read (file b)).map fun L =>
    { pinned := ⟨name b, y.S.mu, y.S.m, y.cz, y.c.n, y.k, ly.mu, ly.sl, ly.cut,
        Stack.keyOf L, univ.filter fun k => ClaimFold.zOf y.S.mu y.S.m y.cz k = none⟩
      kind := kind x, levels := y.height, verify := All.verify77 ops Q.limb y 0
      ran := fun X σ o => Top.runOf X embAlg σ (y.c.top true y.S) (opened σ) o.rest }

/-- The twelve systems. -/
noncomputable def systems : List (System Rest) := Rec.bytes.filterMap (system name file)

/-- The three tests say true on each list: the circuit's rows stand in the matrices of table 0; tables 8 to 13 are those of
the inner proof, and table 14 has entries in one column alone, above those of the messages; and the circuit hashes short
inputs. -/
def Passed : Prop :=
  ∀ b ∈ Rec.bytes, Rec.tie b (file b) (P b) (Rec.recording ops Q.limb b) = true ∧
    (∃ c ∈ Inner.pinnedClasses, Rec.stackTest (Stack.wants c.2) c.1.n b (file b) = true) ∧ Rec.small b = true

variable {Nw : ℕ} (F : Fixed Nw)

/-- The form's fixed parts, with the matrices read from the files and the places of the digest words read from the
placement. -/
noncomputable def atFiles : Fixed Nw :=
  { F with
    Ms := fun b => (Tie.read (file b.val)).elim (F.Ms b) mats
    clear := fun b c k x => ((system (Pinned.names F) file b.val).bind fun y => y.whole.1.1[c]?.bind fun l =>
      (Top.clearAt k x).map fun a => (pinOf b).ly.phys (addrOf (layOf (sysOf F b [])) (P b.val)
        (((l.left.rest.1.clear.getD a []).head?.map Prod.fst).getD 0))).getD 0 }

end Aggregate.RingForm.Pinned
