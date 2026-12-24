import Aggregate.Circuit.Statement.Fidelity.TranscriptMeaning
import Aggregate.Outer.Statement.Queries
/-! # Transcript walks of verifier trees

This module ties a verifier, written as a tree of sends, commitments, challenges and reads of committed rows, to the
transcript machine of the inner hash in section 2 of specs/aggregate-proof-system.md. A list of steps says which
transcript words each node of the tree absorbs or squeezes, and `readQ` turns a tree with its steps into a check on
round messages and round output streams. `Follows` and `FollowsQ` say that a tree takes exactly these steps on each
path that it does not refuse and that each draw has the distribution of its node, and `Runs` and `RunsQ` say that the
machine walks an accepted path of the tree. `FairStmt` claims that `readQ` is a fair reading of a tree when the tree
follows the steps and the steps pass `Sound`. `WalkStmt` claims that a run along steps that pass `Sound`, from a
reachable transcript with no ended round and a non-empty message, is a walk that `readQ` accepts. -/

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript

/-- One read of the transcript in section 2 of specs/aggregate-proof-system.md. `k n` is n ReadK, `e n` is n ReadE,
`boundary` is Boundary, `list n` is ReadList(n) and `digests n` is ReadDigests(n). -/
inductive Op
  | k (n : ℕ) | e (n : ℕ) | boundary | list (n : ℕ) | digests (n : ℕ)

/-- The count of proof words that a read absorbs. It is n for `k n`, 4 n for `e n` and `list n`, 7 n for `digests n` and 0
for `boundary`. -/
def Op.len : Op → ℕ
  | .k n => n | .e n => 4 * n | .boundary => 0 | .list n => 4 * n | .digests n => 7 * n

/-- The total count of words that the reads `ops` absorb, in order. -/
def lens (ops : List Op) : ℕ := (ops.map Op.len).sum

/-- One step of a check on the transcript. `skip ops` absorbs words that no node reads, such as a nonce, `msg ops dec`
absorbs words and decodes a message from them by `dec`, and `cap i n` absorbs the n digests of the cap of tree `i`.
`draw now later dec` starts a run with squeezes of the sizes `now` and decodes the challenge by `dec` from these words
and from the words that squeezes of the sizes `later` would give, whether or not the check makes them, and `more n` is
a further squeeze of n words in the same run. -/
inductive Step (K : Type) : Type 1
  | skip (ops : List Op)
  | msg {M : Type} (ops : List Op) (dec : List K → M)
  | cap (i n : ℕ)
  | draw {C : Type} (now later : List ℕ) (dec : List K → C)
  | more (n : ℕ)

/-- The places, within the outputs of one round's calls, that squeezes of the given sizes read, when the counter is `j`
and `sq` words of the current output are read. A squeeze that would pass word 7 moves to the next call, at place 7 (j
+ 1), and restarts the count; otherwise it reads from place 7 j + sq on. The code does not test the bound on `j`;
`Sound` does so through the bound 224. -/
def spots : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | j, sq, n :: l => if 7 < sq + n then List.range' (7 * (j + 1)) n ++ spots (j + 1) n l
      else List.range' (7 * j + sq) n ++ spots j (sq + n) l

variable {K : Type}

/-- The well-formedness test on steps, where `off` words have been absorbed since the last squeeze. A `draw` requires at
least one absorbed word, a non-empty `now`, every size in `now` and `later` from 1 to 7, and all places of these
squeezes below 224 (32 calls of 7 words). A `more` requires that no word was absorbed since the last squeeze. -/
def Sound : ℕ → List (Step K) → Prop
  | _, [] => True
  | off, .skip ops :: ss => Sound (off + lens ops) ss
  | off, .msg ops _ :: ss => Sound (off + lens ops) ss
  | off, .cap _ n :: ss => Sound (off + 7 * n) ss
  | off, .draw now later _ :: ss => 0 < off ∧ now ≠ [] ∧ (∀ n ∈ now ++ later, 1 ≤ n ∧ n ≤ 7) ∧
      (∀ p ∈ spots 0 0 (now ++ later), p < 224) ∧ Sound 0 ss
  | off, .more _ :: ss => off = 0 ∧ Sound 0 ss

/-- The count of `draw` steps, which is the count of transcript rounds. -/
def rounds : List (Step K) → ℕ
  | [] => 0
  | .draw _ _ _ :: ss => rounds ss + 1
  | _ :: ss => rounds ss

/-- For each `cap` step, its tree, its round, its first offset in that round's message and its length of 7 n words,
counting from round `r` and offset `off`. A `draw` moves to the next round at offset 0. -/
def sites : ℕ → ℕ → List (Step K) → List (ℕ × ℕ × ℕ × ℕ)
  | _, _, [] => []
  | r, off, .skip ops :: ss => sites r (off + lens ops) ss
  | r, off, .msg ops _ :: ss => sites r (off + lens ops) ss
  | r, off, .cap i n :: ss => (i, r, off, 7 * n) :: sites r (off + 7 * n) ss
  | r, _, .draw _ _ _ :: ss => sites (r + 1) 0 ss
  | r, off, .more _ :: ss => sites r off ss

/-- Skips the leading `skip` and `more` steps. It returns the count of words that these `skip` steps absorb, and the steps
from the next node on. -/
def lead : List (Step K) → ℕ × List (Step K)
  | .skip ops :: ss => (lens ops + (lead ss).1, (lead ss).2)
  | .more _ :: ss => lead ss
  | ss => (0, ss)

/-- The check that a tree gives along the steps `ss`, where `off` words of the current round's message are already used,
and where ends and reads of committed rows take no step. After `lead` passes over leading `skip` and `more` steps, a
send needs a `msg` step of its type, a challenge needs a `draw` step of its type, and a commitment needs the message
type `Unit` and a `cap` step of any tree, and each refuses otherwise. A send decodes its message from the round's
words at its offset, a commitment passes over 7 words for each digest of the cap, and a challenge decodes from the
round's output stream at the places that `spots` gives for `now` and `later` (0 from place 224 on) and resets the
offset to 0. -/
noncomputable def readQ [Zero K] {Row S : Type} :
    Iop Row S → List (Step K) → ℕ → FlatQ (List K) (Fin 224 → K) Row S
  | .done o, _, _ => .done o
  | .read i t xs k, ss, off => .read i t xs fun rows => readQ (k rows) ss off
  | .send M k, ss, off => match lead ss with
    | (n, .msg (M := M') ops dec :: ss) => if h : M' = M then
        .send M (fun u => cast h (dec ((u.drop (off + n)).take (lens ops)))) fun m =>
          readQ (k m) ss (off + n + lens ops)
      else .done none
    | _ => .done none
  | .commit i M k, ss, off => match lead ss with
    | (n, .cap _ w :: ss) => if h : Unit = M then
        .commit i M (fun _ => cast h ()) fun m => readQ (k m) ss (off + n + 7 * w) else .done none
    | _ => .done none
  | .chal C μ k, ss, _ => match lead ss with
    | (_, .draw (C := C') now later dec :: ss) => if h : C' = C then
        .chal C μ (fun y => cast h (dec ((spots 0 0 (now ++ later)).map fun p =>
          if hp : p < 224 then y ⟨p, hp⟩ else 0))) fun c => readQ (k c) ss 0
      else .done none
    | _ => .done none

/-- `Law w dec μ` holds if `dec`, applied to w uniform words, has the distribution `μ`. -/
def Law [Fintype K] [Nonempty K] {C : Type} (w : ℕ) (dec : List K → C) (μ : PMF C) : Prop :=
  (PMF.uniformOfFintype (Fin w → K)).map (fun v => dec (List.ofFn v)) = μ

/-- `Follows t ss` says that the tree `t` takes exactly the steps `ss` on each path that it does not refuse, and that each
draw has the distribution of its node. `refuse` allows any steps after a refusal, and `ret` ends an accepted path with
no steps left. `skip` passes over absorbed words that no node reads, `more` passes over a further squeeze of the
current run of draws, `msg` matches a message node with a step that decodes its words, and `draw` matches a challenge
node with a draw whose decoder maps uniform words, as many as all its squeezes give, to the node's distribution. -/
inductive Follows [Fintype K] [Nonempty K] {S : Type} : Prot S → List (Step K) → Prop
  | refuse (ss) : Follows (.done none) ss
  | ret (s) : Follows (.done (some s)) []
  | skip {p ss} (ops) : Follows p ss → Follows p (.skip ops :: ss)
  | more {p ss} (n) : Follows p ss → Follows p (.more n :: ss)
  | msg {M k ss} (ops) (dec : List K → M) : (∀ a, Follows (k a) ss) →
      Follows (.send M k) (.msg ops dec :: ss)
  | draw {C μ k ss} (now later) (dec : List K → C) : Law (now ++ later).sum dec μ →
      (∀ c, Follows (k c) ss) → Follows (.chal C μ k) (.draw now later dec :: ss)

/-- The tree `p`, a check that may read committed rows, takes exactly the steps `ss` on each path that does not refuse. A
refusing node follows any steps, a returning node follows none, `skip` and `more` steps may stand anywhere, and `read`
nodes take no step. A `send` takes a `msg` step, a commitment of tree `i` takes a `cap` step of tree `i`, and a
challenge takes a `draw` step whose decoder has the node's distribution on uniform words. -/
inductive FollowsQ [Fintype K] [Nonempty K] {Row S : Type} : Iop Row S → List (Step K) → Prop
  | refuse (ss) : FollowsQ (.done none) ss
  | ret (s) : FollowsQ (.done (some s)) []
  | skip {p ss} (ops) : FollowsQ p ss → FollowsQ p (.skip ops :: ss)
  | more {p ss} (n) : FollowsQ p ss → FollowsQ p (.more n :: ss)
  | msg {M k ss} (ops) (dec : List K → M) : (∀ a, FollowsQ (k a) ss) →
      FollowsQ (.send M k) (.msg ops dec :: ss)
  | cap {i k ss} (n) : FollowsQ (k ()) ss → FollowsQ (.commit i Unit k) (.cap i n :: ss)
  | draw {C μ k ss} (now later) (dec : List K → C) : Law (now ++ later).sum dec μ →
      (∀ c, FollowsQ (k c) ss) → FollowsQ (.chal C μ k) (.draw now later dec :: ss)
  | read {i t xs k ss} : (∀ rows, FollowsQ (k rows) ss) → FollowsQ (.read i t xs k) ss

variable {R : Type} [Field K] [Field R] [Algebra K R] (X : Model K R)

/-- The transcript machine `m` after one read of the words `ws`, given in the order of absorption. `e n` absorbs n
elements of four words each, and `list n` takes word n l + i as limb l of element i. -/
def Op.run (m : Mach K) (ws : List K) : Op → Mach K
  | .k _ => m.absorbAll X ws
  | .e n => (List.range n).foldl (fun m i => m.element X ((ws.drop (4 * i)).take 4)) m
  | .boundary => m.boundary X
  | .list n => m.list X n fun l i => ws.getD (n * l + i) 0
  | .digests n => m.digests X n ws

/-- The machine after the reads `ops` in order, each taking its count of words from the front of `ws`. -/
def absorbs : List Op → Mach K → List K → Mach K
  | [], m, _ => m
  | o :: os, m, ws => absorbs os (o.run X m (ws.take o.len)) (ws.drop o.len)

/-- One squeeze for each size in the list, in order. It returns all squeezed words and the final machine, or none if any
squeeze refuses. -/
def squeezes : List ℕ → Mach K → Option (List K × Mach K)
  | [], m => some ([], m)
  | n :: ns, m => (m.squeeze X n).bind fun a => (squeezes ns a.2).map fun b => (a.1 ++ b.1, b.2)

/-- The words that squeezes of the sizes `l` would give from the machine `m`, or the empty list if one of them refuses. -/
def ahead (l : List ℕ) (m : Mach K) : List K := ((squeezes X l m).map Prod.fst).getD []

/-- `Runs X t ss m s m'` says that the transcript, started at `m`, goes along a path of the tree `t` that ends in the
output `s` and leaves the transcript at `m'`. `ret` is an accepted end, `skip` absorbs words that no node reads, and
`more` makes one further squeeze. `msg` absorbs the words of a message and passes their decoding to the tree, and
`draw` squeezes the words of a draw and decodes them together with the words that the later squeezes would give. -/
inductive Runs {S : Type} : Prot S → List (Step K) → Mach K → S → Mach K → Prop
  | ret (s m) : Runs (.done (some s)) [] m s m
  | skip {p ops ss m s m'} (ws) : ws.length = lens ops → Runs p ss (absorbs X ops m ws) s m' →
      Runs p (.skip ops :: ss) m s m'
  | more {p ss m n ws m₁ s m'} : m.squeeze X n = some (ws, m₁) → Runs p ss m₁ s m' →
      Runs p (.more n :: ss) m s m'
  | msg {M : Type} {k : M → Prot S} {ops dec ss m s m'} (ws) : ws.length = lens ops →
      Runs (k (dec ws)) ss (absorbs X ops m ws) s m' → Runs (.send M k) (.msg ops dec :: ss) m s m'
  | draw {C : Type} {μ} {k : C → Prot S} {now later dec ss m ws m₁ s m'} :
      squeezes X now m = some (ws, m₁) → Runs (k (dec (ws ++ ahead X later m₁))) ss m₁ s m' →
      Runs (.chal C μ k) (.draw now later dec :: ss) m s m'

/-- The committed trees of a run. `row i x` is row x of tree i, `seen i x` says that this row is hashed, and `cap i` holds
the words of tree i's cap. -/
structure Trees (K Row : Type) where
  row : ℕ → ℕ → Row
  seen : ℕ → ℕ → Prop
  cap : ℕ → List K

/-- From machine `m` the transcript walks a path of the tree along the steps `ss` to the output `s` and the machine `m'`,
with the committed trees `e`, and `ret` ends the walk at an accepting end with no step left and the machine unchanged.
`skip` and `msg` absorb `lens ops` words, from which `msg` decodes the message by `dec`, `more` squeezes without
refusal, and `draw` makes the squeezes `now` without refusal and decodes the challenge from these words and the words
that `ahead` gives for the sizes `later`. `cap` absorbs the 7 n words of the committed tree's cap as digests, and
`read` takes no step and reads the rows of `e` only at places whose rows are hashed. -/
inductive RunsQ {Row S : Type} (e : Trees K Row) :
    Iop Row S → List (Step K) → Mach K → S → Mach K → Prop
  | ret (s m) : RunsQ e (.done (some s)) [] m s m
  | skip {p ops ss m s m'} (ws) : ws.length = lens ops → RunsQ e p ss (absorbs X ops m ws) s m' →
      RunsQ e p (.skip ops :: ss) m s m'
  | more {p ss m n ws m₁ s m'} : m.squeeze X n = some (ws, m₁) → RunsQ e p ss m₁ s m' →
      RunsQ e p (.more n :: ss) m s m'
  | msg {M : Type} {k : M → Iop Row S} {ops dec ss m s m'} (ws) : ws.length = lens ops →
      RunsQ e (k (dec ws)) ss (absorbs X ops m ws) s m' →
      RunsQ e (.send M k) (.msg ops dec :: ss) m s m'
  | cap {i} {k : Unit → Iop Row S} {n ss m s m'} : (e.cap i).length = 7 * n →
      RunsQ e (k ()) ss (m.digests X n (e.cap i)) s m' →
      RunsQ e (.commit i Unit k) (.cap i n :: ss) m s m'
  | draw {C : Type} {μ} {k : C → Iop Row S} {now later dec ss m ws m₁ s m'} :
      squeezes X now m = some (ws, m₁) → RunsQ e (k (dec (ws ++ ahead X later m₁))) ss m₁ s m' →
      RunsQ e (.chal C μ k) (.draw now later dec :: ss) m s m'
  | read {i t xs k ss m s m'} : (∀ h, e.seen i (xs h)) →
      RunsQ e (k fun h => e.row i (xs h)) ss m s m' → RunsQ e (.read i t xs k) ss m s m'

/-- `val φ σ a` evaluates the form `a` at the words `σ` and maps the result into the field `E` by `φ`. -/
def val {E : Type} [Field E] [Algebra K E] (φ : R →ₐ[K] E) (σ : ℕ → K) (a : Lc R) : E := φ (ev σ a)

/-- The circuit part `p` runs the verifier `t` along the steps `ss`, in the sense of `SpecT` for words `σ` that meet the
rows of `p`. Let `m` and `m'` be the transcript states before and after `p`, and let `a` be its output. If `pre m`
holds, then for some result `s` the transcript goes from `m` to `m'` along a path of `t` that accepts with `s`
(`Runs`), and `out a s m'` holds. -/
def Plays (σ : ℕ → K) {α S : Type} (p : T R α) (t : Prot S) (ss : List (Step K))
    (pre : Mach K → Prop) (out : α → S → Mach K → Prop) : Prop :=
  SpecT X σ p fun m a m' => pre m → ∃ s, Runs X t ss m s m' ∧ out a s m'

/-- `cells X iv rs` lists the ended rounds `rs`, given newest first, as pairs oldest first. Each pair holds the round's
whole message, its absorbed buffers joined in order, and its stream of 224 words. The stream comes from the round's
buffers and the chaining value that the initial state `iv` and the older rounds give. -/
def cells (iv : List K) : List (List (List K)) → List (List K × (Fin 224 → K))
  | [] => []
  | r :: older => cells iv older ++ [(r.reverse.flatten, fun p : Fin 224 => stream X (cv X iv older) r p)]

/-- `FairStmt` claims that `readQ` reads a tree fairly. For every tree `p` with committed rows, steps `ss` and offset
`off`, if `p` follows `ss` in the sense of `FollowsQ` and the steps pass `Sound` from `off`, then `readQ p ss off` is
fair and its underlying tree is `p` itself. -/
def FairStmt : Prop :=
  ∀ (K Row S : Type) [Zero K] [Fintype K] [Nonempty K] (p : Iop Row S) (ss : List (Step K)) (off : ℕ),
    FollowsQ p ss → Sound off ss → (readQ p ss off).Fair ∧ (readQ p ss off).iop = p

/-- `WalkStmt` claims that a run of the transcript along a tree is a walk that `readQ` accepts. The hypotheses are that
the transcript `m` is reachable from the initial state under `salt` and `tag`, has ended no round and holds pending
words of message 0, that the steps pass `Sound`, and that `RunsQ` holds from `m` to `m'` with output `s`. Then `m'` is
reachable and has ended one round for each draw. The walk of `readQ` on the messages and streams of those rounds ends
in `s` and reads only hashed rows. Moreover the words pending in `m` begin the first message, and each cap stands in
its round's message at the place that `sites` gives. -/
def WalkStmt : Prop :=
  ∀ (K R Row S : Type) [Field K] [Field R] [Algebra K R] (X : Model K R) (salt : ℕ → K) (tag : K)
    (e : Trees K Row) (p : Iop Row S) (ss : List (Step K)) (m m' : Mach K) (s : S),
    Reach X salt tag m → m.ended = [] → m.since ≠ [] → Sound m.since.length ss →
    RunsQ X e p ss m s m' →
    let q := readQ p ss m.since.length
    let c := cells X (ivFs X salt tag) m'.ended
    let tr := c.map fun a => ((fun _ => a.1 : ℕ → List K), a.2)
    Reach X salt tag m' ∧ c.length = rounds ss ∧
      (q.walk e.row tr).ends e.row (fun _ => m'.since) = some s ∧
      (∀ a ∈ q.places e.row tr fun _ => m'.since, e.seen a.1 a.2) ∧
      m.since <+: (c.map Prod.fst ++ [m'.since]).headD [] ∧
      ∀ x ∈ sites 0 m.since.length ss,
        e.cap x.1 = (((c.map Prod.fst ++ [m'.since]).getD x.2.1 []).drop x.2.2.1).take x.2.2.2

end Aggregate.Iop.Fidelity.Walk
