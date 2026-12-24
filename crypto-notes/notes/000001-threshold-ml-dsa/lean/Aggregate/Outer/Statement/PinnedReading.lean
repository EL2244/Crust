import Aggregate.Outer.Statement.Reading
import Aggregate.Outer.Statement.WordReading
/-! # The soundness game of the outer proof at the fixed parameters of each system: definitions

This module fixes the parts of the outer proof's soundness game that depend on the system: steps 3 to 6 of the outer
verifier, the fields of section 1 and the constraint system of section 5 of specs/aggregate-proof-system.md, at the
fixed parameters of each pinned system byte. It defines the data left free for each system, the round count of steps 3
to 6, and the check of each system, which gives each round of steps 3 to 6 the error bound 2^-142. It also defines the conditions `Build.Ok` on a reading of the
verifier and `Uniform` on the values of the hash, and the verifier's own reading on words. In that reading, messages, rows and key lists are lists of at most
`N` words,
and a value of the outer hash is 110 words: a chaining value of 8 words, then the stream. The module states no claim. -/
open Aggregate.Iop.Fields Compressed

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Compile Aggregate.Iop.Chains

/-- The data that stay free for each system. `Ms` gives the stack of matrices over E_4, `stmt` the statement built from
the key list and message 0, and `q` the way the check reads messages, streams and rows. `items` reads the items of a
message, `rowK` and `rowE` read a row as elements of K and of E_2, `root` reads a tree's Merkle root from the message
of a given round, and `kd` reads the key list's identifier, of sort `T.CV`, from message 0. -/
structure Build (T : Sorts) (U : Type) where
  Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4
  stmt : Cls → T.Keys → T.Msg → List K
  q : Cls → T.Keys → T.Msg → FlatQ U T.Y (ℕ → E2) Unit
  items : Cls → T.Msg → ℕ → U
  rowK : T.Row → ℕ → K
  rowE : T.Row → ℕ → E2
  root : Cls → RoundNumber → T.Msg → Compile.Tree → T.Dig
  kd : Cls → T.Msg → T.CV

/-- The fixed parameters of the system with byte `b`, looked up in `pins`. A byte that is not listed gets an all-zero
record, which the game never reads. -/
def pinOf (b : Cls) : Pin :=
  (pins.find? fun p => p.byte = b.val).getD ⟨0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩

/-- The number of rounds in steps 3 to 6 of the outer verifier. Step 3 has the top point, six layers of 9 + fv rounds each
with one `Close`, and 6 + lf rounds of the linear check. Step 4 has one round, step 5 has m rounds and step 6 has one. -/
def frontRounds (ly : Layout) : ℕ := 1 + 6 * (9 + ly.fv + 1) + (6 + ly.lf) + 1 + ly.m + 1

variable {T : Sorts} {U : Type}

namespace Build
variable (B : Build T U)

/-- The constraint system that the check of system `b` uses on key list `l` and message 0 `m`. It is built from the
parameters `pinOf b`, the grinding value `gm` of step 6, the matrices `B.Ms b` and the statement `B.stmt b l m`. The
grinding value is 0 when `kindOf b` is `none`. -/
noncomputable def sys (b : Cls) (l : T.Keys) (m : T.Msg) : Sys K E2 E4 :=
  (pinOf b).sys ((kindOf b).elim 0 Kind.gm) (B.Ms b) (B.stmt b l m)

/-- The check of system `b`: its `front` is steps 3 to 6 of the outer verifier on `B.sys b l m`, with step 3 at the
system's layout, and each of the `frontRounds` rounds has the error bound 2^-142. A witness is a table that meets the
constraint system of section 5 of specs/aggregate-proof-system.md. `cols` comes from `pinOf b`, and the remaining
fields come from `B`. -/
noncomputable def check (b : Cls) : OuterCheck T U K E2 where
  front l m := (B.sys b l m).front (Keccak.step3 (pinOf b).ly)
  fl := List.replicate (frontRounds (pinOf b).ly) (1 / 2 ^ 142)
  cols := (pinOf b).cols
  wit l m := (B.sys b l m).Witness
  q := B.q b
  items := B.items b
  rowK := B.rowK
  rowE := B.rowE
  root := B.root b
  kd := B.kd b

/-- This condition ranges over each system byte `b` with parameters `kd`, each list `l` and each message `m` of round 0.
It requires that the statement has at most 2^sl words, as item 4 of the constraint system needs, and that the reading
`B.q b l m` is `Fair`. It also requires that the protocol of this reading equals `outerCheckQ` at 5, the code points
`Fields.cm`, the parameters `kd` and steps 3 to 6 of the system's check. -/
def Ok [Fintype T.Y] [Nonempty T.Y] : Prop :=
  ∀ b, ∀ kd ∈ kindOf b, ∀ l m, (B.stmt b l m).length ≤ 2 ^ kd.sl ∧ (B.q b l m).Fair ∧
    (B.q b l m).iop = outerCheckQ 5 (fun x => algebraMap K E2 (cm x)) kd
      ((B.check b).front l m)

end Build

/-- A condition on how the game `G` reads a uniform value `u` of the outer hash. The digest `G.dig u` equals any given
digest with chance at most 2^-256, and the chaining value `G.cv u` equals any given one with chance at most 2^-512.
The stream `G.stream u` is exactly uniform over `T.Y`. -/
def Uniform [Fintype T.Val] [Fintype T.Y] (G : Game (sorts T K)) : Prop :=
  (∀ x, chance {u | G.dig u = x} ≤ 1 / 2 ^ 256) ∧ (∀ x, chance {u | G.cv u = x} ≤ 1 / 2 ^ 512) ∧
    ∀ y, chance {u | G.stream u = y} = 1 / Fintype.card T.Y

/-- Lists of at most `N` words. -/
abbrev Words (N : ℕ) : Type := {w : List Word // w.length ≤ N}

/-- Word `i` of a list, or zero past its end. -/
def Words.at {N : ℕ} (w : Words N) (i : ℕ) : Word := w.1.getD i 0

/-- The sorts of the game on words. Rows, messages and the bytes of the key list are lists of at most `N` words, a digest
has 4 words and a chaining value 8. A value of a call of the outer hash has 110 words, a round's stream has 102 words,
and the witness is trivial. -/
abbrev wordSorts (N : ℕ) : Sorts :=
  { Row := Words N, Msg := Words N, Keys := Words N, Dig := Fin 4 → Word, CV := Fin 8 → Word
    Val := Fin 110 → Word, Y := Fin 102 → Word, Wit := Unit, zero := 0 }

variable (N : ℕ) (e : Word × Word ≃ E2) (e4 : (Fin 4 → Word) ≃ E4)
  (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4) (len : Cls → ℕ)

/-- The statement read from message 0 `m`, as elements of K. Word 0 is 1, and word i, for 1 <= i < `len`, is word 8 + i of
`m`, or zero past the end of `m`, so the definition skips the 8 words of the identifier and word 8 with no test. The
list has `len` words, or one word if `len` is 0. -/
noncomputable def stmtOf (len : ℕ) (m : Words N) : List K :=
  1 :: (List.range (len - 1)).map fun i => word (m.at (9 + i))

/-- The verifier's own reading on words, for namings `e` and `e4` of E_2 and E_4 elements by their limbs. The statement
comes from `stmtOf`, and `q` is the verifier's code on the system's constraint system, or `.done none` when `kindOf b`
is `none`. The root in message 0 starts at word 9 + `len b`, just after the prover's counter word, each other root
opens its message, and `kd` reads the identifier as the first 8 words of the message. -/
noncomputable def wordBuild : Build (wordSorts N) (Fin 1280 → Word) where
  Ms := Ms
  stmt b _ m := stmtOf N (len b) m
  q b _ m := (kindOf b).elim (.done none) fun kd => WordReading.codeQ e e4 5 1280 102
    ((pinOf b).sys kd.gm (Ms b) (stmtOf N (len b) m))
    (fun x => algebraMap K E2 (cm x)) kd
  items _ m _ j := m.at j
  rowK r t := word (r.at t)
  rowE r j := e (r.at (2 * j), r.at (2 * j + 1))
  root b i m _ j := m.at ((if i = 0 then 9 + len b else 0) + j)
  kd _ m j := m.at j

/-- The game on words, where a digest is the first four words of a value, a chaining value its first eight, and the stream
the 102 words after them. A row's length is its count of words, and the fixed row `fill` is empty. The field `V` is a
placeholder, read from the check of `wordBuild` at zero parameters with no levels, and `game` replaces it. -/
noncomputable def wordGame : Game (sorts (wordSorts N) K) where
  dig u j := u (Fin.castLE (by norm_num) j)
  cv u j := u (Fin.castLE (by norm_num) j)
  stream u j := u (Fin.natAdd 8 j)
  len r := r.1.length
  fill := ⟨[], Nat.zero_le N⟩
  V b := (((wordBuild N e e4 Ms len).check b).reading 5 cm ⟨0, 0, 0, []⟩).V
    ⟨[], Nat.zero_le N⟩

end Aggregate.Iop.CompileOuter
