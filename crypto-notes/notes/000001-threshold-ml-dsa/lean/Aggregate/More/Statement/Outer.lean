import Aggregate.Decoder.Statement.Routine
import Aggregate.More.Statement
import Aggregate.Outer.Statement.Built
open Aggregate.Iop.CompileOuter Aggregate.Iop.Fields

/-!
# The outer verifier of the other forms, as a proof system in the random oracle model

The two-layer form with the ring digest, the form for unregistered keys and the outer proof of trees each build a
statement of words and an identifier, and then run the same verifier on the proof. This file states extraction for that
verifier at their 40 systems. The middle proofs of trees and the outer proof near category 3 are not among them.

The matrices are any that are fixed before the hash is drawn and that call no outer hash. The identifier is a free label
of eight words, so two key lists with one identifier are no event here. One call of the hash stands for all SHA-512
blocks of a round. A check has at most 241 rounds and 201,326,590 positions in trees. The errors give a level of 128 bits,
below category 3, and the quantum bound is void from q min(d, q) = 2^141,
and earlier for d below 2^28 or from about 2^126 classical calls. One decoding is the routine of
`Decode.Written`, with under 2^95 gates and fewer than 4,096 tests of the relation, which are not priced. How a form
parses an aggregate into its statement, its test of the accumulated claim, what a witness of its matrices means, and a tie
to the Rust verifier are outside. `Complete` states that some prover is accepted on a witness.
-/

noncomputable section
namespace Aggregate.More
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader
open Aggregate.Iop.CompileOuter (Words wordGame)
open Aggregate.Iop.Mod.Compiled (kindOf pinOf wordBuild checkOf)

/-- A statement: the identifier, the system's byte, and the circuit's statement. -/
structure Claim where
  id : Fin 8 → Word
  cls : Cls
  stmt : List Word

/-- The systems by byte. -/
def pinned : List (Pin × Kind) := systems.map fun c => (c.pin, c.kind)

variable (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4) (len : Cls → ℕ)
/-- The constraint system of a statement. -/
def Claim.sys (x : Claim) (kd : Kind) : Sys K E2 E4 :=
  (Mod.Compiled.pinOf pinned x.cls).sys kd.gm (Ms x.cls) (x.stmt.map fun w => word w.val)

/-- The check on the proof `π`, on one copy of the hash. A statement has its system's length and opens with 1. -/
def check (x : Claim) (π : List Word) : Calls (Option (Chain Srt)) :=
  if x.stmt.length = len x.cls ∧ x.stmt.head? = some 1 then (Mod.Compiled.kindOf pinned x.cls).elim (.ret none) fun kd =>
    (Reader.outerCheck x.cls (x.sys Ms kd) kd (Mod.Compiled.pinOf pinned x.cls).cols (List.ofFn x.id) x.stmt π).bind fun r =>
      .ret (r.bind fun t => t.link.past)
  else .ret none

/-- The listed parameters of the decoder for a level. -/
def countsAt (l : Lv) : ℕ × ℕ × ℕ := (choices.lookup l.A).elim (0, 0, 0) fun c => (c.1, c.2.1, c.2.2.1)

/-- The extractor replays the check on the log of classical calls, and list-decodes the word under the first Merkle
root, which it reads from `record`. -/
def extract (log record : Cell Srt → Option Val) (x : Claim) (π : List Word) : ℕ → K :=
  ((check Ms len x π).on fun c => (log c).getD 0).elim 0 fun ch =>
    let B := Mod.Compiled.wordBuild pinned Nw e2 e4 Ms len
    let rows := ((Mod.Compiled.game pinned (wordGame Nw e2 e4 Ms len) B).flat record ch.start).words 1
    ((Mod.Compiled.kindOf pinned x.cls).bind fun kd => kd.levels.head?.map fun lv => Decode.listDecode kd.mu lv (countsAt lv) 95
      (x.sys Ms kd).Witness fun y => (checkOf pinned B x.cls).first (rows (leaf y))).getD 0

/-- The call that gives the key: it hashes the system's byte and the words that open the transcript. -/
def Claim.name (x : Claim) : Option (Fin 8 → Word) × Cell Srt :=
  (none, .round x.cls 0 0 (cut (List.ofFn x.id ++ 0 :: x.stmt.tail)))

/-- The check with its relation and its extractor. All calls after the first carry the key. -/
abbrev keyed : Outer.Compiled (Option (Fin 8 → Word) × Cell Srt) Val Claim where
  Wit := ℕ → K
  Pf := List Word
  rel x w := ∃ kd ∈ Mod.Compiled.kindOf pinned x.cls, (x.sys Ms kd).Witness w
  verify x π := .ask x.name fun w =>
    ((· ≠ none) <$> Outer.prog (check Ms len x π)).via fun c => Common.call (some (cv w), c)
  extract R D x π := (R x.name).elim 0 fun w =>
    extract Ms len (fun c => R (some (cv w), c)) (fun c => D (some (cv w), c)) x π
@[inherit_doc keyed]
def system : ProofSystem Claim := (keyed Ms len).system

/-- Each statement fits its layout. -/
def Fits : Prop := ∀ b, ∀ kd ∈ Mod.Compiled.kindOf pinned b, len b ≤ 2 ^ kd.sl

/-- **Extraction for classical provers** with `n` calls. The check makes at most 1,701 calls. The error is 2^-78 at n = 2^64 and
2^-1 at n = 2^128. -/
def Extracts : Prop := ∀ Ms len, Fits len →
  (system Ms len).Extracts fun n => (n + 1701) / 2 ^ 142 + (n + 1701) ^ 2 / 2 ^ 257

/-- **Extraction for quantum provers** with `q` calls in superposition in `d` layers and `n` classical calls. The error
is about 2^-13 at q = d = 2^64 and 2^-37 at q = 2^64 and d = 2^40, at the best a and e, for n up to 2^64. -/
def ExtractsQuantum : Prop := ∀ Ms len, Fits len → ∀ [Fintype (system Ms len).In] [AddCommGroup (system Ms len).Out]
  (a e : ℝ), 0 < a → 0 < e → Quantum.QExtracts (system Ms len) (keyed Ms len).extract fun q d n =>
    Chains.yFR { nums 241 with nb := 201326590 } q d (n + 1701) ((n + 1701) / 2 ^ 142) a e ^ 2

/-- **The check can accept.** Lengths that fit exist, and at each of the 40 systems, for all matrices and each statement of
the system's length that opens with 1, some values of the hash and some proof make the check accept. This holds for false
statements too, and excludes only a check that refuses all. -/
def Accepts : Prop := Fits (fun _ => 1) ∧ ∀ Ms len, Fits len → ∀ (x : Claim), ∀ kd ∈ Mod.Compiled.kindOf pinned x.cls,
  x.stmt.length = len x.cls → x.stmt.head? = some 1 → ∃ R π, Outer.Ends R ((system Ms len).verify x π) True

end Aggregate.More
