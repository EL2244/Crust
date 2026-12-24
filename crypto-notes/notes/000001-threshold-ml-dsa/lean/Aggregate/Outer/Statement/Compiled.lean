import Aggregate.Outer.Statement.PinnedReading
import Aggregate.Outer.Statement.Systems
/-! # The outer proof's extraction game over a chosen list of systems

This module fixes, for any list `cs` of systems, the lookup of a system by its byte, its constraint system and its
outer check (sections 5 and 7 of specs/aggregate-proof-system.md). It defines the game in which each listed system
runs this check at five points, with an error of 2^-142 for each front round, as in section 9 there. `Lost` is the
event that some check accepts while the candidate witnesses decoded from tree 1 hold no witness.
The theorems `pinned_rules` and `word_ok` of `Proof/Compiled/Top.lean` hold
for each list drawn from `all`: the first gives `Rules` for any `Uniform` game and any `Fair` reading,
and the second gives `Fair` for the verifier's reading on words when each listed system has `len b` at most 2^sl. `LookupStmt` says
that each system of `own` (12 systems)
and of `all` (36 systems)
is found by its byte. -/
open Aggregate.Iop.Fields

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Mod.Compiled

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Compile Aggregate.Iop.Chains
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild wordGame

/-- `own` lists the twelve systems of the two-layer scheme, each as a pair of its fixed data (byte and layout) and its
parameters. `all` appends to `own` the entries of `pins`, paired in order with the parameters in `Levels.classes`.
`LookupStmt` states that the two lists have 12 and 36 entries. -/
def own : List (Pin × Kind) := Systems.systems.map fun c => (c.pin, c.kind)
@[inherit_doc own]
def all : List (Pin × Kind) := own ++ pins.zip (Levels.classes.map Prod.snd)

variable (cs : List (Pin × Kind))

/-- Both lookups take the first entry of `cs` whose byte is `b`. `kindOf` returns its parameters, or `none` if `cs` has no
such entry. `pinOf` returns its fixed data (byte and layout), or the all-zero value if `cs` has no such entry. -/
def kindOf (b : Cls) : Option Kind := (cs.find? fun x => x.1.byte = b.val).map Prod.snd
@[inherit_doc kindOf]
def pinOf (b : Cls) : Pin :=
  ((cs.find? fun x => x.1.byte = b.val).map Prod.fst).getD ⟨0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩

variable {T : Sorts} {U : Type}

/-- `sysOf` is the constraint system of byte `b` on key list `l` and first transcript message `m`, with the matrices `B.Ms
b` and the statement `B.stmt b l m`. It takes the layout from `pinOf cs b` and the grinding value `gm` from `kindOf cs
b`, or 0 if `cs` lacks `b`. `checkOf` is `B.check b` with the front rounds, columns and witness relation of this
system, and an error of 2^-142 for each front round. -/
noncomputable def sysOf (B : Build T U) (b : Cls) (l : T.Keys) (m : T.Msg) :
    Sys K E2 E4 :=
  (pinOf cs b).sys ((kindOf cs b).elim 0 Kind.gm) (B.Ms b) (B.stmt b l m)
@[inherit_doc sysOf]
noncomputable def checkOf (B : Build T U) (b : Cls) : OuterCheck T U K E2 :=
  { B.check b with
    front := fun l m => (sysOf cs B b l m).front (Keccak.step3 (pinOf cs b).ly)
    fl := List.replicate (frontRounds (pinOf cs b).ly) (1 / 2 ^ 142)
    cols := (pinOf cs b).cols
    wit := fun l m => (sysOf cs B b l m).Witness }

/-- For each system byte `b` that `cs` lists with parameters `kd`, and for each key list `l` and message `m`, this holds
three conditions. The statement `B.stmt b l m` has at most 2^`kd.sl` words. The verifier's reading `B.q b l m` is
fair, and its protocol `iop` is the outer verifier with five points per sample and the Cantor map `cm` embedded in
E_2, run on the front of the system's check. -/
def Fair [Fintype T.Y] [Nonempty T.Y] (B : Build T U) : Prop :=
  ∀ b, ∀ kd ∈ kindOf cs b, ∀ l m, (B.stmt b l m).length ≤ 2 ^ kd.sl ∧ (B.q b l m).Fair ∧
    (B.q b l m).iop = outerCheckQ 5 (fun x => algebraMap K E2 (cm x)) kd
      ((checkOf cs B b).front l m)

variable (G : Game (sorts T K)) (B : Build T U)

/-- `game` is `G` with only its verifiers `V` replaced. If `kindOf cs b` is `kd`, byte `b` gets the verifier of `checkOf
cs B b`, read at five points with the Cantor map `Fields.cm` and the parameters `kd`, and applied to `G.fill`. Any
byte that `cs` lacks gets `idle (G.V b)`. -/
noncomputable def game : Game (sorts T K) :=
  { G with V := fun b => (kindOf cs b).elim (idle (G.V b)) fun kd =>
      ((checkOf cs B b).reading 5 cm kd).V G.fill }

/-- The event that the game accepts some run `r` on the recorded calls `R`, while the words of tree 1 in the measured
database `D` hold no witness. Precisely, for the parameters `kd` of the run's system in `cs`, no `W` makes that
system's check hold on the run's key list, its message and those tree 1 words. -/
def Lost (R D : DB (Cell (sorts T K)) T.Val) : Prop :=
  ∃ r, (game cs G B).Accepted R r ∧ ∀ kd ∈ kindOf cs r.chain.cls, ∀ W,
    ¬ (checkOf cs B r.chain.cls).Holds cm kd r.list r.chain.start.msg
      (((game cs G B).flat D r.chain.start).words 1) W

variable [Fintype (Cell (sorts T K))] [Fintype T.Val] [AddCommGroup T.Val]

section Words
variable (N : ℕ) (e : Word × Word ≃ E2) (e4 : (Fin 4 → Word) ≃ E4)
  (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4) (len : Cls → ℕ)

/-- The build in which the outer verifier reads the proof as words, for the systems of `cs`. For a byte in `cs`, the query
is the word-level outer verifier at five points on the statement `stmtOf N (len b) m`, with the system's constraint
system, its parameters and the Cantor basis map `Fields.cm`. For any other byte the query ends at once with no output,
and every other field keeps its general word-level definition. -/
noncomputable def wordBuild : Build (wordSorts N) (Fin 1280 → Word) :=
  { CompileOuter.wordBuild N e e4 Ms len with
    q := fun b _ m => (kindOf cs b).elim (.done none) fun kd => WordReading.codeQ e e4 5 1280 102
      ((pinOf cs b).sys kd.gm (Ms b) (stmtOf N (len b) m))
      (fun x => algebraMap K E2 (cm x)) kd }

end Words

/-- Claims that `own` has 12 entries and `all` has 36. For each of these two lists and each entry in it, some system byte
`b` equals the entry's byte, and `kindOf` and `pinOf` return that entry's kind and pin for `b`. So each byte names its
own system in both lists. -/
def LookupStmt : Prop :=
  own.length = 12 ∧ all.length = 36 ∧ ∀ cs ∈ [own, all], ∀ x ∈ cs, ∃ b : Cls, b.val = x.1.byte ∧
    kindOf cs b = some x.2 ∧ pinOf cs b = x.1

end Aggregate.Iop.Mod.Compiled
