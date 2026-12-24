import Aggregate.Circuit.Statement.Fidelity.Pinned
import Aggregate.More.Statement.Outer
import Aggregate.Unregistered.Statement.Fidelity.Bool
import Aggregate.Unregistered.Statement.Fidelity.Pins
import Aggregate.Unregistered.Statement.Fidelity.Shown
import Aggregate.Unregistered.Statement.Fidelity.Stack
/-! # The ten systems for unregistered keys

This module builds the ten systems of the form for unregistered keys (sections 1 and 6 of specs/unregistered-keys.md). Each
system comes from the recorded outer circuit, the steps of the inner verifier and the bytes of a term list. The
predicate `Passed` says that two tests return true on the bytes of each list, and the statements take it as a
hypothesis. `OkStmt` states that the systems meet `Ok` if `Passed` holds and the ten keys differ. `HostsStmt` states
that under `Passed` a witness of the matrices meets the recorded circuit, for a statement whose word 0 is 1. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned.Any

open Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown.Any (sorts System Doms Ok)
open Aggregate.Iop.Fidelity.PinsTie.Any (Row classes regLeaf regNode)
open Aggregate.Iop.Fidelity.Tie (Cert read mats layOf addrOf recorded placement)
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.Mod.Compiled (pinOf)
open Aggregate.Iop.Fields (K E4)

/-- The tag and the domains of the inner hash in this form. The tag is 1, rows and nodes of an inner proof's trees take 1
and 2, the digest `md` of a list takes 0x2a, and the digest `kd` of a key's words takes 0x2b. `regLeaf` and `regNode`
give the domains of rows and nodes of the pair table's tree. -/
def doms : Doms := ⟨1, 1, 2, 0x2a, 0x2b, regLeaf, regNode⟩

/-- The steps of the inner verifier of size class `x` after its first message. They combine the top-level steps with those
of the arithmetic table, the Boolean half and the opening. No step reads the shape of the stack of tables or the count
s of used slots, so fixed values stand in for both. -/
noncomputable def steps (x : Row) : List (Step K) :=
  Top.Any.innerSteps limbs embAlg (x.c.top ⟨0, 0, 4⟩) (Rows.Any.machineSteps limbs embAlg (x.tabs.rm β 0))
    (BoolHalf.Any.steps limbs embAlg x.c.n) (Opening.steps limbs embAlg x.c.sched)

/-- The description of the inner verifier of size class `x`. It collects the size class `x.cls`, `Top.clearAt`, the list
`steps x`, and the words `x.c.descPre` that precede `com` in the hash that gives `top`. -/
noncomputable def kind (x : Row) : Shown.Any.Kind := ⟨x.cls, Top.clearAt, steps x, x.c.descPre⟩

/-- What the recorded inner verifier hands on beside its claims. It is a triple: the values that the verifier leaves, with
the digest words and the output of the opening among them, a list of linear combinations of circuit variables, and the
state of the transcript. -/
abbrev Rest : Type := Top.Any.Leaves Q (Out Q) × List (Lc Q) × Transcript.Tr Q

variable (ts : List ℕ) (name : ℕ → sorts.Dig) (file : ℕ → List UInt8) (P : ℕ → Cert)

/-- The system of byte `b`, or `none` if `b` has no circuit, no size class of the same nu or no pinned layout, or if `file
b` does not parse as a term list. It takes the key `name b`, the numbers of the circuit and of the layout, the entries
`Stack.keyOf L` of the parsed list, and the coordinates that the fold leaves free. It also holds the recorded inner
verifier and the run of that verifier under an assignment of the variables. -/
noncomputable def system (b : ℕ) : Option (System Rest) :=
  (All.Any.circuitOf b).bind fun y => (classes.find? fun x => x.c.n = y.c.n).bind fun x =>
  (Circuit.Unregistered.KPin.pins.find? fun p => p.byte = b).bind fun p => (Tie.read (file b)).map fun L =>
    { pinned := ⟨name b, y.S.mu, y.S.m, y.cz, y.c.n, y.k, p.ly.mu, p.ly.sl, p.ly.cut,
        Stack.keyOf L, univ.filter fun k => zOf y.S.mu y.S.m y.cz k = none⟩
      kind := kind x, verify := fun ts => All.Any.verify ops Q.limb ts y 0
      ran := fun X σ o => Top.Any.runOf X embAlg σ (y.c.top y.S) (opened σ) o.rest }

/-- The ten system bytes of the form for unregistered keys, two for each pair in `All.Any.bytes`. -/
def bytes : List ℕ := All.Any.bytes.flatMap fun b => [b.1, b.2]
/-- The systems of those bytes in `bytes` for which `system` returns a value. -/
noncomputable def systems : List (System Rest) := bytes.filterMap (system name file)

/-- Both tests return true on the term list `file b` of each system byte `b`. The first test finds the whole recorded
circuit, at the salt `ts` of the pair table, in the matrices of table 0, with the placement data `P b`. The second
test checks tables 8 to 13, the inner proof's fixed tables, against `Stack.Any.wants` for some size class in
`Inner.Any.pinnedClasses`. -/
def Passed : Prop :=
  ∀ b ∈ bytes, Tie.Any.tie b (file b) (P b) (All.Any.recording ops Q.limb ts b) = true ∧
    ∃ c ∈ Inner.Any.pinnedClasses, Stack.Any.test (Stack.Any.wants c.2) c.1.n b (file b) = true

/-- Assume that the tests pass and that `name` gives distinct keys to the ten system bytes. Then the list `systems name
file` meets `Ok` with the domains `doms`. Each byte also has a system in this list. The recording of that system at
the salt `ts` equals the recording that the first test reads. -/
def OkStmt : Prop :=
  ∀ ts name file P, Passed ts file P → Set.InjOn name {b | b ∈ bytes} →
    Ok (systems name file) doms ∧ ∀ b ∈ bytes, ∃ y ∈ system name file b,
      y ∈ systems name file ∧ (y.whole ts).2 = All.Any.recording ops Q.limb ts b

/-- The matrices over `E4` that the term list of system `b` holds, four for each table. All entries are zero if the file
does not parse. -/
noncomputable def matrices (b : Cls) : ℕ → Fin 4 → ℕ → ℕ → E4 := (Tie.read (file b.val)).elim 0 mats

/-- The physical address in the outer witness of the word that circuit variable `v` names. It uses the pinned layout of
system `b` and the placement data `P b.val`. -/
def address (b : Cls) (v : ℕ) : ℕ :=
  let p := pinOf Aggregate.More.pinned b
  p.ly.phys (addrOf ⟨p.ly.mu, p.ly.lu, p.ly.nn, p.ly.nb, p.ly.na, p.ly.mi, p.ly.sl, p.ly.cut, p.MU, p.M, p.lty⟩ (P b.val) v)

/-- The address in the outer witness of digest word `i` of inner proof `c`. It is the `address` of the first variable in
the recorded expression for that word, or of variable 0 if there is none. It is 0 if `b` has no circuit or the circuit
has no inner proof `c`. -/
def clearAddr (b : Cls) (c i : ℕ) : ℕ :=
  ((All.Any.circuitOf b.val).bind fun y => (All.Any.whole ops Q.limb ts y {}).1.1[c]?.map fun l =>
    address P b (((l.left.rest.1.clear.getD i []).head?.map Prod.fst).getD 0)).getD 0

/-- Assume that the tests pass and that `b` is one of the ten system bytes. Then `b` has a system and a circuit that agree
on k, nu and CZ, the system has the key `name b.val` and the pinned `MU` and `M`, and the statement's length 36 + 4
(MU + M + 6) + 23 k is at most 2^sl. For each claim `x` on system `b` and each `kd`, the extension Tab of the tables
from `matrices file` equals the sum over the entries `s.key` at every point. Let word 0 of the claim's statement be 1,
let `W` be a witness of the constraint system, and read each circuit variable from `W` at its `address`. This
assignment meets the recording, gives the 2^sl statement variables the statement's words filled with zeros, and gives
each inner verifier the 2,928 digest words that `W` holds at `clearAddr`. -/
def HostsStmt : Prop :=
  ∀ ts name file P (b : Cls), Passed ts file P → b.val ∈ bytes → ∃ y ∈ system name file b.val, ∃ z ∈ All.Any.circuitOf b.val,
    let s := y.pinned
    let p := pinOf Aggregate.More.pinned b
    (s.name = name b.val ∧ s.MU = p.MU ∧ s.M = p.M ∧ s.k = z.k ∧ s.ln = z.c.n ∧ s.Cz = z.cz ∧
      36 + 4 * (s.MU + s.M + 6) + 23 * s.k ≤ 2 ^ p.ly.sl) ∧
    ∀ (x : Aggregate.More.Claim) (kd : Kind), x.cls = b → let S := x.sys (matrices file) kd
      (∀ z : ℕ → E4, S.tab z = entrySum s.MU s.M s.key fun i => z i) ∧
      ∀ W, x.stmt.head? = some 1 → S.Witness W → let σ := fun v => W (address P b v)
        Good limbs σ (y.whole ts).2 ∧ (∀ i < 2 ^ p.ly.sl, σ (stmt i) = word (x.stmt.getD i 0).val) ∧
        ∀ c, ∀ l ∈ (y.whole ts).1.1[c]?, ∀ i < 2928, (y.ran limbs σ l.left).clear.getD i 0 = W (clearAddr ts P b c i)

end Aggregate.Iop.Fidelity.Pinned.Any
