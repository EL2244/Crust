import Aggregate.Outer.Statement.PinnedReading
import Aggregate.Outer.Statement.Words
/-! # The outer verifier as a program that calls the outer hash

This module writes the outer verifier of section 7 of specs/aggregate-proof-system.md as a program that reads the
words of a proof and makes calls of the outer hash. It takes each message from the proof, each run of draws from a
call of the outer hash on the round's input, and each row that the opening reads from the proof, hashed up to its
root. It records the inputs of the hash that it uses for rows and nodes, so that a run can be matched against the
calls it made. -/
open Aggregate.Iop.Compile Aggregate.Iop.Fields Aggregate.Iop.WordReading

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fields (K E2 E4)

/-- A bound of 262144, that is 2^18, on the length of the word lists that the check hashes. -/
abbrev Nw : ℕ := 262144
/-- The sorts of the inputs of the outer hash: word lists of at most `Nw` words, with an optional table over `K` as the witness. -/
abbrev Srt : Sorts := sorts (wordSorts Nw) K
/-- One output of the outer hash, as 110 words. -/
abbrev Val : Type := Fin 110 → Word
/-- A digest of a tree node or row, as 4 words. -/
abbrev Dig : Type := Fin 4 → Word
/-- Keeps the first `Nw` words of a list, so that it fits one input of the hash. -/
def cut (l : List Word) : Words Nw := ⟨l.take Nw, List.length_take_le _ _⟩
/-- Words 0 to 7 of an output of the outer hash, which become the next `cv`. -/
def cv (u : Val) : Fin 8 → Word := fun j => u (Fin.castLE (by norm_num) j)
/-- Words 0 to 3 of an output of the outer hash, read as a digest. -/
def dig (u : Val) : Dig := fun j => u (Fin.castLE (by norm_num) j)

/-- A program that makes calls of the outer hash and ends with an output. The constructor `ret` holds the output. The
constructor `call` holds one input of the hash and the rest of the program as a function of the hash's value. -/
inductive Calls (O : Type) : Type
  | ret (o : O)
  | call (c : Cell Srt) (next : Val → Calls O)

/-- Runs the first program and then the second on its output. -/
def Calls.bind {O O' : Type} : Calls O → (O → Calls O') → Calls O'
  | .ret o, k => k o
  | .call c n, k => .call c fun v => (n v).bind k

/-- The output of the program when the outer hash is the function `g`. -/
def Calls.on {O : Type} (g : Cell Srt → Val) : Calls O → O
  | .ret o => o
  | .call c n => (n (g c)).on g

/-- The state of the transcript of the outer hash. The field `cls` holds the system, `past` the chain of rounds that have
ended (none before round 0), `val` the output of the last round's call, `read` the place of the next word to draw from
it, and `msg` the words absorbed since. Only an implementation reads `read`. -/
structure Link where
  cls : Cls
  past : Option (Chain Srt)
  val : Val
  read : ℕ
  msg : List Word

/-- The chain with the open round as its last. It is round 0 on the open message if no round has ended, and otherwise the
next round with the `cv` of `val` and the open message. -/
def Link.next (l : Link) : Chain Srt :=
  l.past.elim (.first l.cls (cut l.msg)) fun ch => .next ch (ch.num + 1) (cv l.val) (cut l.msg)

/-- Ends the open round with the output `u`, of which words 8 up to `read` are drawn. The open message becomes empty. -/
def Link.closed (l : Link) (u : Val) (read : ℕ) : Link := ⟨l.cls, some l.next, u, read, []⟩

/-- The state of the check. The field `link` holds the transcript, `block` the block of nonces, `taken` the count of its
bits taken, `rest` the proof words not read yet, `rows` the row hashed at each tree and index, and `nodes` the pair of
children hashed at each position. -/
structure Tx where
  link : Link
  block : List Word
  taken : ℕ
  rest : List Word
  rows : Compile.Tree → Index → Option (Words Nw)
  nodes : Pos → Option (Dig × Dig)

/-- A step of the check. From a state it gives a program of calls of the outer hash that refuses or returns a value and
the next state. -/
def Act (A : Type) : Type := Tx → Calls (Option (A × Tx))

instance : Monad Act where
  pure a := fun t => .ret (some (a, t))
  bind a k := fun t => (a t).bind fun r => r.elim (.ret none) fun x => k x.1 x.2

/-- The step that refuses. -/
def refuse {A : Type} : Act A := fun _ => .ret none
/-- Passes if `p` holds and refuses otherwise. Each use compares numbers, words, field elements or short lists of them. -/
noncomputable def need (p : Prop) : Act Unit := if p then pure () else refuse
/-- Appends the words `w` to the open message of the transcript. -/
def absorb (w : List Word) : Act Unit := fun t => .ret (some ((), { t with link.msg := t.link.msg ++ w }))
/-- Takes the next `n` proof words without absorbing them. It refuses if fewer than `n` words are left. -/
def hint (n : ℕ) : Act (List Word) := fun t =>
  .ret (if n ≤ t.rest.length then some (t.rest.take n, { t with rest := t.rest.drop n }) else none)
/-- Takes the proof words of one message, absorbs them, and decodes them with `d`. -/
def recv {M : Type} (d : Decode M) : Act M := do
  let w ← hint d.w
  absorb w
  pure (d.run fun i => w.getD i 0)

/-- The count of bits of the nonce for the grinding value `gv`, written as g + 64 e with g < 64. It is 0 if `gv` is 0.
Otherwise it is g + 5 if e = 0 and g + 6 if e > 0. -/
def width (gv : ℕ) : ℕ := if gv = 0 then 0 else gv % 64 + if gv < 64 then 5 else 6
/-- Takes the next `width gv` bits of the nonce block as an integer and absorbs it. A grinding value of 0 takes and
absorbs nothing. A nonce that passes the end of the block is refused. -/
def nonce (gv : ℕ) : Act Unit := fun t =>
  let all := Nat.ofDigits (2 ^ 64) (t.block.map Fin.val)
  let w : List Word := [Fin.ofNat _ (all / 2 ^ t.taken % 2 ^ width gv)]
  if gv ≠ 0 ∧ 64 * t.block.length < t.taken + width gv then .ret none
  else absorb (if gv = 0 then [] else w) { t with taken := t.taken + width gv }
/-- Runs `nonce gv`, then calls the outer hash on the open round's input and ends the round with that output. It decodes
the run of draws with `d`, reading the output from word 8 on. A run of more than 102 words is refused. -/
def draws {C : Type} (gv : ℕ) (d : Decode C) : Act C := do
  nonce gv
  fun t => if h : d.w ≤ 102 then .call t.link.next.last fun u => .ret (some
    (d.pad 102 h fun j => u (Fin.natAdd 8 j), { t with link := t.link.closed u (8 + d.w) })) else .ret none

/-- Runs a protocol tree along the listed steps: `recv` takes a message, and `draws` takes a challenge with the next
grinding value of `gs`. It refuses if the next step is missing, has the wrong kind or type, or lacks a grinding value,
and if the tree ends with no output. It ignores the steps and grinding values that are left when the tree ends. -/
noncomputable def walk {A : Type} : Prot A → List Step → List ℕ → Act A
  | .done o, _, _ => o.elim refuse pure
  | .send M k, .msg (M := M') d :: ss, gs =>
    if h : M' = M then recv d >>= fun m => walk (k (cast h m)) ss gs else refuse
  | .chal C _ k, .draw (C := C') d :: ss, gv :: gs =>
    if h : C' = C then draws gv d >>= fun c => walk (k (cast h c)) ss gs else refuse
  | _, _, _ => refuse

/-- Hashes the row of words at the given index as a row of the tree, records it, and returns the index with the row's
digest. -/
def hashLeaf (tree : Compile.Tree) (x : ℕ × List Word) : Act (ℕ × Dig) := fun t =>
  .call (.leaf tree (leaf x.1) (cut x.2)) fun u => .ret (some ((x.1, dig u),
    { t with rows := fun i j => if i = tree ∧ j = leaf x.1 then some (cut x.2) else t.rows i j }))
/-- Hashes two children as the node at height `h` and the given index of the tree, records them, and returns the index
with the node's digest. -/
noncomputable def hashNode (tree : Compile.Tree) (h : ℕ) (x : ℕ × Dig × Dig) : Act (ℕ × Dig) := fun t =>
  let p : Pos := ⟨tree, Fin.ofNat _ h, leaf x.1⟩
  .call (.node p x.2.1 x.2.2) fun u => .ret (some ((x.1, dig u),
    { t with nodes := fun q => if q = p then some x.2 else t.nodes q }))

/-- Takes the sibling of a known digest by `hint 4` and returns the parent's index with the two children in order. -/
def beside (a : ℕ × Dig) : Act (ℕ × Dig × Dig) := do
  let w ← hint 4
  let s : Dig := fun i => w.getD i 0
  pure (a.1 / 2, if a.1 % 2 = 0 then (a.2, s) else (s, a.2))
/-- The inputs of the nodes above a list of digests at rising indices. Two known siblings are paired, and any other digest
takes its sibling from the proof. -/
def paired : List (ℕ × Dig) → Act (List (ℕ × Dig × Dig))
  | [] => pure []
  | [a] => do pure [← beside a]
  | a :: b :: l => if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then do pure ((a.1 / 2, a.2, b.2) :: (← paired l))
    else do let p ← beside a; pure (p :: (← paired (b :: l)))
/-- Hashes the rows at rising indices and climbs heights 1 to `depth`, height by height. It requires that the one digest
at the top equals `root`. -/
noncomputable def climb (tree : Compile.Tree) (depth : ℕ) (rows : List (ℕ × List Word)) (root : Dig) : Act Unit := do
  let top ← (List.range' 1 depth).foldlM (fun known h => do (← paired known).mapM (hashNode tree h))
    (← rows.mapM (hashLeaf tree))
  need (top.map Prod.snd = [root])

/-- The grinding values of a level's folds, where the argument is the count of folds less one. Each fold round takes `powG
4`, and the merge between two folds takes `powG 1`. The value for the level's queries is not in this list. -/
def foldGrinds : ℕ → List ℕ
  | 0 => [powG 4]
  | c + 1 => powG 4 :: powG 1 :: foldGrinds c
/-- The grinding values of steps 3 to 6 of the outer verifier, in order. They cover the top point, the rounds and the
Close of the top Keccak layer and of the five lower layers, and the rounds of the linear check. Then come Pow(m + 7)
for step 4, the row rounds of step 5, and `gm` for step 6. -/
def frontGrinds (ly : Layout) (gm : ℕ) : List ℕ :=
  powG (13 + ly.fv) :: ((List.range (9 + ly.fv)).map fun k => powG
    (if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2)) ++ powG 5 ::
  ((List.range 5).flatMap fun _ =>
    ((List.range (9 + ly.fv)).map fun k => powG (if k < 9 then 3 else 2)) ++ [powG 5]) ++
  List.replicate (6 + ly.lf) (powG 2) ++ powG (ly.m + 7) ::
  ((List.range ly.m).reverse.map fun k => powG (if 5 ≤ k then 3 else 4)) ++ [gm]
/-- The total count NB of nonce bits of a proof. It sums `width` over the grinding values of steps 3 to 6, of each level's
queries and folds, and of the last rounds. -/
def nonceBits (ly : Layout) (kd : Kind) : ℕ :=
  ((frontGrinds ly kd.gm ++ kd.levels.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++
    List.replicate (lastVars kd.mu kd.levels) (powG 2)).map width).sum

/-- The point cm(x) of the code's row `x`, mapped from `K` into `E2`. -/
noncomputable def cm (x : ℕ) : E2 := algebraMap K E2 (Fields.cm x)
/-- The distinct rows among the queries, in rising order. -/
def distinct {t n : ℕ} (x : Fin t → Fin n) : List ℕ := (univ.image fun h => (x h).val).sort (· ≤ ·)
/-- Element `j` of a row of level `i` as an element of `E2`. At level 0 it is word `j`, or zero from `cols` on, and at
other levels it is built from two limbs side by side. -/
noncomputable def rowAt (cols i : ℕ) (r : List Word) (j : ℕ) : E2 :=
  if i = 0 then algebraMap K E2 (if j < cols then word (r.getD j 0) else 0)
  else e2 (r.getD (2 * j) 0, r.getD (2 * j + 1) 0)

/-- Runs the opening of section 7.3 of specs/aggregate-proof-system.md from level `i` on, under its tree's root, and
refuses an empty list of levels. A level other than the last runs its folds, reads the next root and the overflow
coefficients, draws points and requires `Distinct`, reads the halves, draws the queries and requires `passes`, opens
the rows, adds the terms of the merged samples and of the rows to the claim, and goes on under the next root. The last
level runs its folds, reads the final table and the overflow coefficients, draws the queries and requires `passes`,
solves for the missing first element of each row, opens the rows, adds the terms of the merged samples, and runs the
final rounds and check. -/
noncomputable def levels (cols : ℕ) (om0 : (ℕ → E2) → E2) : ℕ → ℕ → List Lv → Dig → St E2 5 → Act Unit
  | _, _, [], _, _ => refuse
  | i, before, [lv], root, st => do
    let n := before - lv.k
    let st ← walk (folds (lv.k - 1) st) (foldSteps e2 5 (lv.k - 1)) (foldGrinds (lv.k - 1))
    let Go ← recv ((WordReading.map (list e2 (2 ^ n)) pt0).pair (WordReading.map (reads e2 lv.k) pt0))
    let d ← draws lv.gq (Decode.lastIndex e2 5 lv.t (n + lv.rate))
    need (passes lv.gq d.1)
    let rows ← (distinct d.2.1).mapM fun x => do
      let w ← hint (2 * 2 ^ lv.k - 2)
      let z := e2.symm ((enc n Go.1 (cm x) + above n lv.k Go.2 (cm x) + ∑ j ∈ Ico 1 (2 ^ lv.k),
        cj lv.k st.cf (cm x) j * rowAt cols 1 (0 :: 0 :: w) j) / cj lv.k st.cf (cm x) 0)
      pure (x, z.1 :: z.2 :: w)
    climb (treeOf i) (n + lv.rate) rows root
    walk (final om0 n Go.1 n ((st.merge d.2.2).close n lv.k Go.2))
      ((List.range n).flatMap fun _ => WordReading.round e2 (two e2)) (List.replicate n (powG 2))
  | i, before, lv :: lv' :: more, root, st => do
    let n := before - lv.k
    let st ← walk (folds (lv.k - 1) st) (foldSteps e2 5 (lv.k - 1)) (foldGrinds (lv.k - 1))
    let ro ← recv (quad.pair (reads e2 lv.k))
    let pt ← draws 0 (Decode.points e2 5)
    need (Distinct pt)
    let hv ← recv (Decode.points e2 5)
    let d ← draws lv.gq (Decode.index e2 5 lv.t (n + lv.rate))
    need (passes lv.gq d.1)
    let rows ← (distinct d.2.1).mapM fun x => do pure (x, ← hint (if i = 0 then cols else 2 * 2 ^ lv.k))
    climb (treeOf i) (n + lv.rate) rows root
    let s := (st.merge d.2.2.1).close n lv.k (pt0 ro.2)
    levels cols om0 (i + 1) n (lv' :: more) ro.1 { s with
      claim := s.claim + ∑ h, d.2.2.2 h * (above n lv.k (pt0 ro.2) (cm (d.2.1 h)) + ∑ j ∈ range (2 ^ lv.k),
        cj lv.k st.cf (cm (d.2.1 h)) j * rowAt cols i ((rows.lookup (d.2.1 h).val).getD []) j)
      out := s.out ++ List.ofFn fun h => (n, d.2.2.2 h, cm (d.2.1 h))
      pt := pt
      hv := hv }

/-- The outer verifier once the identifier, the zero word and the statement are absorbed. It reads the prover's counter
and the root, draws the first points and requires `Distinct` of them, reads the halves, runs steps 3 to 6, and then
runs `levels` with the weight w0 written as a sum over its table. It requires that exactly `nonceBits` bits of the
nonce block are taken and that no proof word is left. -/
noncomputable def afterStatement (S : Sys K E2 E4) (kd : Kind) (cols : ℕ) : Act Unit := do
  let _ ← recv Decode.word
  let root ← recv quad
  let pt ← draws 0 (Decode.points e2 5)
  need (Distinct pt)
  let hv ← recv (Decode.points e2 5)
  let o ← walk (S.front (Keccak.step3 S.ly)) (frontSteps e2 e4 S.ly) (frontGrinds S.ly kd.gm)
  levels cols (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels root
    ⟨o.1, [], [], [], [], pt, hv, pt, 0⟩
  fun t => need (t.taken = nonceBits S.ly kd ∧ t.rest = []) t

/-- The outer verifier on the identifier `id`, the statement `st` and the proof, where `b` names the system in the
transcript and `S`, `kd` and `cols`, which nothing here ties to `b`, give the constraint system and the parameters. It
refuses unless the proof opens with a nonce block of ceil(NB / 64) words whose bits from NB on are zero, where NB is
`nonceBits`. It then runs `afterStatement` with `id`, a zero word in place of word 0 of `st`, and the rest of `st` as
the open message, and it returns the last state, or none on a refusal. -/
noncomputable def outerCheck (b : Cls) (S : Sys K E2 E4) (kd : Kind) (cols : ℕ) (id st proof : List Word) :
    Calls (Option Tx) :=
  let bits := nonceBits S.ly kd
  let m := (bits + 63) / 64
  if m ≤ proof.length ∧ Nat.ofDigits (2 ^ 64) ((proof.take m).map Fin.val) < 2 ^ bits then
    (afterStatement S kd cols ⟨⟨b, none, 0, 0, id ++ 0 :: st.tail⟩, proof.take m, 0, proof.drop m,
      fun _ _ => none, fun _ => none⟩).bind fun r => .ret (r.map Prod.snd)
  else .ret none

end Aggregate.Reader
