import Aggregate.Outer.Statement.OpeningByRuns
import Aggregate.Outer.Statement.Queries
import Aggregate.Outer.Statement.Streams
import Aggregate.Outer.Statement.Verifier
/-! # The outer verifier's reading of proof words

This module fixes which words the outer verifier reads for each message and draws for each challenge of the check
`outerCheckQ`. It follows steps 2 to 7 of the outer verifier (section 7 of specs/aggregate-proof-system.md) and the
reads of section 3. A `Step` list gives the reads and draws in the verifier's order, and `readQ` runs a check along
such a list, so `codeQ` is one definite check over 64-bit words. The statement `OpenReadStmt` claims that the reading
`openQ`, of which `codeQ` is one case, is fair, covers its messages and runs `outerCheckQ` unchanged. Its hypotheses
are that the front follows its steps, that every level is at most 32 deep, and that every step fits. -/
open Aggregate.Iop.Keccak Aggregate.Iop.Levels

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.WordReading

/-- One step of the verifier. The constructor `msg` holds a decoder `d` that reads a message of type `M` from the words
absorbed in a round. The constructor `draw` holds a decoder `d` that reads a run of draws of type `C` from the words
squeezed after them; both decoders start at word 0. -/
inductive Step : Type 1
  | msg {M : Type} (d : Decode M)
  | draw {C : Type} (d : Decode C)

/-- A step fits the bounds `L` and `W` if a read takes at most `L` words and a run of draws takes at most `W` words. The
width of a step is the width `d.w` of its decoder. -/
def Step.Fits (L W : ℕ) : Step → Prop
  | msg d => d.w ≤ L
  | draw d => d.w ≤ W

/-- The number of draw steps in a list of steps. Each draw step is one run of draws, so this is the number of rounds.
Message steps do not add to the count. -/
def rounds : List Step → ℕ
  | [] => 0
  | .msg _ :: ss => rounds ss
  | .draw _ :: ss => rounds ss + 1

/-- No two reads stand next to each other in the list, so each round holds at most one read. Each message is then read
once, from its first word. -/
def Single : List Step → Prop
  | .msg _ :: .msg _ :: _ => False
  | _ :: ss => Single ss
  | [] => True

/-- `readQ` runs a check along a list of steps, reading each message from the first `L` words of its round and each run of
draws from the first `W` words drawn after it. A `send` or `commit` node takes a `msg` step, a `chal` node takes a
`draw` step, a `read` node takes none, and a `done` node returns its output whatever steps are left. A missing step, a
step of the wrong kind or type, a message wider than `L` or a draw wider than `W` refuses. -/
noncomputable def readQ {Row S : Type} (L W : ℕ) :
    Iop Row S → List Step → FlatQ (Fin L → Word) (Fin W → Word) Row S
  | .done o, _ => .done o
  | .read i t xs k, ss => .read i t xs fun rows => readQ L W (k rows) ss
  | .send M k, .msg (M := M') d :: ss => if h : M' = M ∧ d.w ≤ L then
      .send M (fun u => cast h.1 (d.pad L h.2 u)) fun m => readQ L W (k m) ss else .done none
  | .commit i M k, .msg (M := M') d :: ss => if h : M' = M ∧ d.w ≤ L then
      .commit i M (fun u => cast h.1 (d.pad L h.2 u)) fun m => readQ L W (k m) ss else .done none
  | .chal C μ k, .draw (C := C') d :: ss => if h : C' = C ∧ d.w ≤ W then
      .chal C μ (fun y => cast h.1 (d.pad W h.2 y)) fun c => readQ L W (k c) ss else .done none
  | _, _ => .done none

/-- `Follows p ss` says that the protocol `p` takes exactly the steps `ss` on each path that it does not refuse: a refusal
fits any list, and an acceptance needs the empty list. A message node needs a `msg` step of its type whose decoder
reaches every message, and a challenge node needs a `draw` step of its type whose decoder maps uniform words to the
node's distribution. Each branch must follow the remaining steps, and every other pairing fails. -/
def Follows {T : Type} : Prot T → List Step → Prop
  | .done none, _ => True
  | .done (some _), ss => ss = []
  | .send M k, .msg (M := M') d :: ss =>
      M' = M ∧ Function.Surjective d.run ∧ ∀ m, Follows (k m) ss
  | .chal C μ k, .draw (C := C') d :: ss => (∃ h : C' = C,
      (PMF.uniformOfFintype (Fin d.w → Word)).map (fun v => cast h (d.run v)) = μ) ∧
      ∀ c, Follows (k c) ss
  | _, _ => False

variable {E E4 : Type} [Field E] (e : Word × Word ≃ E) (e4 : (Fin 4 → Word) ≃ E4) (nz : ℕ)

/-- The decoder that reads the same words as `d` and applies `f` to its result. -/
def map {A B : Type} (d : Decode A) (f : A → B) : Decode B := ⟨d.w, fun v => f (d.run v)⟩

/-- Reads `n` elements of `E` in turn, each from two words through `e`, as `n` calls of Read of section 3 of specs/aggregate-proof-system.md. -/
def reads (n : ℕ) : Decode (Fin n → E) := Decode.pi n (Decode.elem e)

/-- Two Reads in turn, giving a pair of elements of `E`. -/
def two : Decode (E × E) := (Decode.elem e).pair (Decode.elem e)
/-- Three Reads in turn, giving a triple of elements of `E`. -/
def three : Decode (E × E × E) := (Decode.elem e).pair (two e)
/-- Four Reads in turn, giving four elements of `E`. -/
def four : Decode (E × E × E × E) := (Decode.elem e).pair (three e)

/-- ReadList(n): reads `n` elements of `E` from 2 n words in limb-major order. Word `i` is the low limb and word n + i the
high limb of element `i`. -/
def list (n : ℕ) : Decode (Fin n → E) :=
  ⟨n + n, fun v i => e (v (Fin.castAdd n i), v (Fin.natAdd n i))⟩

/-- Reads four words as they stand: a Merkle root, or the limbs of an element of E4. -/
def quad : Decode (Fin 4 → Word) := Decode.pi 4 Decode.word

/-- A round with one challenge: a message read by `d`, then a draw read by `Decode.finalRound e`, which takes the nonce's
test word and the challenge r. The nonce ends the message, and no step reads it. -/
def round {M : Type} (d : Decode M) : List Step := [.msg d, .draw (Decode.finalRound e)]

/-- The steps of a level's folds, from the fold that leaves `c` folds after it. Each fold reads four elements (c0, c2, e0,
e1); the last fold then draws by `Decode.lastFold e`. Every other fold draws r, beta and the next points by
`Decode.fold e nz`, reads the halves in the shape of points, and draws the merge weights by `Decode.merge e nz` before
the next fold. -/
def foldSteps : ℕ → List Step
  | 0 => [.msg (four e), .draw (Decode.lastFold e)]
  | c + 1 => [.msg (four e), .draw (Decode.fold e nz), .msg (Decode.points e nz),
      .draw (Decode.merge e nz)] ++ foldSteps c

/-- The steps of the opening from a level on, where `before` counts the coordinates left before it and n = `before` - k. A
level that is not last runs its folds, reads the next root and k elements o, draws points, reads halves and draws its
query indices at depth n + rate by `Decode.index`. The last level runs its folds, reads ReadList(2^n) and k elements
o, draws its query indices by `Decode.lastIndex`, then runs n last rounds of two Reads each. -/
noncomputable def levelSteps : ℕ → List Lv → List Step
  | _, [] => []
  | before, [lv] =>
      let n := before - lv.k
      foldSteps e nz (lv.k - 1) ++
        [.msg ((map (list e (2 ^ n)) pt0).pair (map (reads e lv.k) pt0)),
          .draw (Decode.lastIndex e nz lv.t (n + lv.rate))] ++
        (List.range n).flatMap fun _ => round e (two e)
  | before, lv :: lv' :: rest =>
      let n := before - lv.k
      foldSteps e nz (lv.k - 1) ++
        [.msg (map (quad.pair (reads e lv.k)) fun x => pt0 x.2), .draw (Decode.points e nz),
          .msg (Decode.points e nz), .draw (Decode.index e nz lv.t (n + lv.rate))] ++
        levelSteps n (lv' :: rest)

/-- The steps of the outer verifier after its first message: step 2's draw of points and read of halves, then the front
steps `fs`, then the opening's steps from `kd.mu` coordinates over the levels `kd.levels`. -/
noncomputable def checkSteps (kd : Kind) (fs : List Step) : List Step :=
  [.draw (Decode.points e nz), .msg (Decode.points e nz)] ++ fs ++ levelSteps e nz kd.mu kd.levels

/-- The steps of the top layer of Keccak in section 7.1 of specs/aggregate-proof-system.md: one draw of the test word, zeta and the 9 + fv coordinates r0,
then 9 + fv rounds Eq_n, then the round of Close with five Reads. Round `k` of Eq_n reads three elements if 6 <= k < 9
or 9 + (lu - 3) <= k < 9 + (lu - 2 + lf), and two otherwise. -/
def topSteps (ly : Layout) : List Step :=
  .draw (Decode.word.pair ((Decode.elem e).pair (reads e (9 + ly.fv)))) ::
    ((List.range (9 + ly.fv)).flatMap fun k => round e (reads e
      (if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2))) ++
    round e (reads e 5)

/-- The steps of one lower layer of Keccak in section 7.1 of specs/aggregate-proof-system.md: nine rounds Cubic of three Reads each, fv rounds Eq_2 of two
Reads each, then the round of Close with five Reads. -/
def lowerSteps (ly : Layout) : List Step :=
  ((List.range (9 + ly.fv)).flatMap fun k =>
    if k < 9 then round e (three e) else round e (reads e 2)) ++ round e (reads e 5)

/-- The row rounds of step 5 of the outer verifier on the coordinates below `k`, from the highest down. A coordinate of 5
or above has a round of two Reads, and a lower one a round of three. -/
def rowSteps : ℕ → List Step
  | 0 => []
  | k + 1 => (if 5 ≤ k then round e (two e) else round e (three e)) ++ rowSteps k

/-- The steps of steps 3 to 6 of the outer verifier: the top layer, five lower layers and 6 + lf rounds of two Reads for
the linear check, then ReadList(64) and a draw of a test word with the m + 7 challenges delta, tau and rho. The row
rounds follow, then a read of va, vb and vc as elements of E4 of four words each, and a draw of a test word with step
6's sl + 5 challenges. -/
def frontSteps (ly : Layout) : List Step :=
  topSteps e ly ++ ((List.range 5).flatMap fun _ => lowerSteps e ly) ++
    ((List.range (6 + ly.lf)).flatMap fun _ => round e (two e)) ++
    [.msg (list e 64), .draw (Decode.word.pair (reads e (ly.m + 7)))] ++ rowSteps e ly.m ++
    [.msg ((map quad e4).pair ((map quad e4).pair (map quad e4))),
      .draw (Decode.word.pair (reads e (ly.sl + 5)))]

variable [Fintype E]

/-- `openQ` runs the check `outerCheckQ` behind the front `front` through `readQ`, along `checkSteps` with the front steps
`fs`. Each message step reads at most `L` words and each draw step at most `W` words, and a wider step refuses. -/
noncomputable def openQ (L W : ℕ) (cm : ℕ → E) (kd : Kind) (front : Prot (E × (ℕ → E)))
    (fs : List Step) : FlatQ (Fin L → Word) (Fin W → Word) (ℕ → E) Unit :=
  readQ L W (outerCheckQ nz cm kd front) (checkSteps e nz kd fs)

/-- The outer verifier as one check over 64-bit words: `openQ` with steps 3 to 6 of the system `S` as its front and
`frontSteps` as the front's steps. -/
noncomputable def codeQ {K : Type} [Field K] [Algebra (ZMod 2) K] [Field E4] [Algebra E E4]
    [Algebra K E] (L W : ℕ) (S : Sys K E E4) (cm : ℕ → E) (kd : Kind) :
    FlatQ (Fin L → Word) (Fin W → Word) (ℕ → E) Unit :=
  openQ e nz L W cm kd (S.front (step3 S.ly)) (frontSteps e e4 S.ly)

/-- Each level has a depth of at most 32, since an index field has 32 bits. The depth of a level is `before - lv.k +
lv.rate`, where `before` starts at the given count of variables and drops by `lv.k` at each level. -/
def Shallow : ℕ → List Lv → Prop
  | _, [] => True
  | before, lv :: rest => before - lv.k + lv.rate ≤ 32 ∧ Shallow (before - lv.k) rest

/-- Take any finite field `E` with its word encoding `e`, and a front `front` that follows its steps `fs`. Assume that
every level is shallow and that every step of `checkSteps` fits the bounds `L` and `W`. Then the reading `openQ` is
fair and covers its messages. Its underlying protocol is exactly `outerCheckQ` behind that front. -/
def OpenReadStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] (e : Word × Word ≃ E) (nz L W : ℕ) (cm : ℕ → E) (kd : Kind)
    (front : Prot (E × (ℕ → E))) (fs : List Step), Follows front fs → Shallow kd.mu kd.levels →
    (∀ s ∈ checkSteps e nz kd fs, s.Fits L W) →
    let q := openQ e nz L W cm kd front fs
    q.Fair ∧ q.Covers ∧ q.iop = outerCheckQ nz cm kd front

/-- The front of steps 3 to 6 of the outer verifier follows the steps `frontSteps`. These steps make 69 + 6 fv + lf + m
rounds, and the front has that count of rounds. For every `nz` and `kd`, no round of the whole check `checkSteps`
built on this front holds two reads. -/
def FrontReadStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [Field E4] [Algebra E E4]
    [Algebra K E] (e : Word × Word ≃ E) (e4 : (Fin 4 → Word) ≃ E4) (S : Sys K E E4),
    Follows (S.front (step3 S.ly)) (frontSteps e e4 S.ly) ∧
    rounds (frontSteps e e4 S.ly) = 69 + 6 * S.ly.fv + S.ly.lf + S.ly.m ∧
    Rounds (S.front (step3 S.ly)) (rounds (frontSteps e e4 S.ly)) ∧
    ∀ nz kd, Single (checkSteps e nz kd (frontSteps e e4 S.ly))

/-- The claim ranges over all fields `K`, `E`, `E4` with the listed algebra structures and `E` finite, all bijections `e`
and `e4` from words to elements of `E` and `E4`, and every map `cm`. Take any pinned system `pc` in `pins.zip
Levels.classes`, any `S` with the layout `pc.1.ly`, and five sample points. Then each message of the check is read
from at most 1,280 words, each run of draws takes at most 102 words, and the check has at most 241 rounds. The reading
`codeQ` at these sizes satisfies `Fair` and `Covers`, and its underlying protocol `iop` equals `outerCheckQ` with
steps 3 to 6 of the outer verifier as its front. Some pinned system has exactly 241 rounds. -/
def CodeStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [Field E4] [Algebra E E4]
    [Algebra K E] (e : Word × Word ≃ E) (e4 : (Fin 4 → Word) ≃ E4) (cm : ℕ → E),
    (∀ pc ∈ pins.zip classes, ∀ S : Sys K E E4, S.ly = pc.1.ly →
      let q := codeQ e e4 5 1280 102 S cm pc.2.2
      (∀ s ∈ checkSteps e 5 pc.2.2 (frontSteps e e4 S.ly), s.Fits 1280 102) ∧ q.Fair ∧ q.Covers ∧
        q.iop = outerCheckQ 5 cm pc.2.2 (S.front (step3 S.ly)) ∧
        rounds (checkSteps e 5 pc.2.2 (frontSteps e e4 S.ly)) ≤ 241) ∧
    ∃ pc ∈ pins.zip classes, rounds (checkSteps e 5 pc.2.2 (frontSteps e e4 pc.1.ly)) = 241

end Aggregate.Iop.WordReading
