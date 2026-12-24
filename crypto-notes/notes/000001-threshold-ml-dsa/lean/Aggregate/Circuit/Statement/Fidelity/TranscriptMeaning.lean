import Aggregate.Circuit.Statement.Fidelity.Join
import Aggregate.Circuit.Statement.Fidelity.Transcript
import Aggregate.Circuit.Statement.Fidelity.Values
/-! # The inner hash's transcript inside the circuits

This module states the transcript of the inner hash (section 2 of specs/aggregate-proof-system.md) as a machine on
words. It then states that the rows of the circuit force each transcript step to be that machine's step. It also reads
the machine as a chain of rounds, each round being one input of the inner hash (a capacity with the round's words),
and reads words as 64-bit numbers. Every call is one `p12` with zero in lane 16, as in item 5 of the constraint
system. Grinding with fractional bits has no circuit here. -/
open Aggregate.Iop.Fields

open Finset Classical

namespace Aggregate.Iop.Fidelity.Transcript

/-- The state of an inner-hash transcript. `cap` holds lanes 17 to 24 of `cv`, `pend` the pending words, `msg` and `icap`
the words and lanes 17 to 24 of the last input `inp`, `buf` lanes 0 to 6 of the buffer, `sq` the words read from it
and `j` the counter. `called` records that a call was made, `drawn` that a word was squeezed since the last call, and
`log` holds the words of each call grouped by round, newest round and newest call first, where a round ends at its
first squeeze. -/
structure Mach (K : Type) where
  (cap pend msg icap buf : List K)
  (sq j : ℕ)
  (called drawn : Bool)
  log : List (List (List K))

variable {K R : Type} [Field K] [Field R] [Algebra K R] (X : Model K R)

/-- Output lanes 17 to 24 of one call of `p12` that takes the words `ws` in its low lanes and `cap` in lanes 17 to 24.
Missing capacity lanes count as zero. -/
def capOut (ws cap : List K) : List K :=
  (List.range 8).map fun l => Fidelity.call X ws (fun i => cap.getD i 0) (56 + l)
/-- Output lanes 0 to 6 of one call of `p12` that takes the words `ws` in its low lanes and `cap` in lanes 17 to 24. These
are the seven words a squeeze reads. -/
def bufOut (ws cap : List K) : List K :=
  (List.range 7).map fun l => Fidelity.call X ws (fun i => cap.getD i 0) (49 + l)

/-- Lanes 17 to 24 of a transcript's initial state. Lanes 17 to 22 hold the salt words 0 to 5, lane 23 holds `tag` with
the domain 0x2c and length 0, and lane 24 holds salt word 6. -/
def ivFs (salt : ℕ → K) (tag : K) : List K :=
  (List.range 6).map salt ++ [tag + X.wd (0x2c * 2 ^ 16), salt 6]

/-- The counter buffer for counter `j`: lanes 0 to 6 of `p12` on the last input, with `j` added (XORed) to lane 22. -/
def counted (ws cap : List K) (j : ℕ) : List K := bufOut X ws (cap.set 5 (cap.getD 5 0 + X.wd j))

namespace Mach

/-- The machine of `Init(tag)` under a salt. Both `cv` and `inp` have the initial capacity `ivFs`, no word is pending, and
the buffer is seven zeros with `sq = 7` and `j = 0`. No call has been made, nothing has been drawn, and the log is
empty. -/
def init (salt : ℕ → K) (tag : K) : Mach K :=
  ⟨ivFs X salt tag, [], [], ivFs X salt tag, List.replicate 7 0, 7, 0, false, false, []⟩

/-- Flush: the pending words and the current capacity become the input, and `cap` and `buf` become the outputs of the
permutation on it. It sets `sq` and `j` to zero, clears the pending words, sets `called` and clears `drawn`. The
pending words start a new round in `log` if a word was drawn since the last call or the log is empty, and otherwise
join the newest round. -/
def call (m : Mach K) : Mach K :=
  ⟨capOut X m.pend m.cap, [], m.pend, m.cap, bufOut X m.pend m.cap, 0, 0, true, false,
    if m.drawn then [m.pend] :: m.log else (m.pend :: m.log.headD []) :: m.log.tail⟩

/-- Absorb(w): the machine first calls if 16 words are pending. It then appends `w` to the pending words. -/
def absorb (m : Mach K) (w : K) : Mach K :=
  let m := if m.pend.length = 16 then m.call X else m
  { m with pend := m.pend ++ [w] }

/-- Absorbs the words of `ws` one after another, in order. -/
def absorbAll (m : Mach K) (ws : List K) : Mach K := ws.foldl (absorb X) m

/-- Boundary: the machine calls if any word is pending, and otherwise does nothing. -/
def boundary (m : Mach K) : Mach K := if 0 < m.pend.length then m.call X else m

/-- Absorbs an element (ReadE): the machine first calls if four more words would pass 16 pending words. It then absorbs
the limbs of `e`, lowest first. -/
def element (m : Mach K) (e : List K) : Mach K :=
  (if 16 < m.pend.length + 4 then m.call X else m).absorbAll X e

/-- ReadList(n), with limb `l` of element `i` given by `w l i`. After a Boundary, the machine absorbs for each of the four
limbs its `n` words in runs of 16, with a call after each run. -/
def list (m : Mach K) (n : ℕ) (w : ℕ → ℕ → K) : Mach K :=
  (List.range 4).foldl (fun m l => (List.range ((n + 15) / 16)).foldl (fun m b =>
    (m.absorbAll X ((List.range' (16 * b) (min n (16 * b + 16) - 16 * b)).map (w l))).call X) m)
    (m.boundary X)

/-- ReadDigests(n) on the words `ws`, seven for each digest. After a Boundary, the machine absorbs the 14 words of each
pair of digests (the last run may be short) and calls after each pair. -/
def digests (m : Mach K) (n : ℕ) (ws : List K) : Mach K :=
  (List.range ((n + 1) / 2)).foldl (fun m b => (m.absorbAll X ((ws.drop (14 * b)).take 14)).call X)
    (m.boundary X)

/-- Squeeze(n), where `none` is a refusal and `n` outside 1 to 7 is refused. If a word is pending or no call was made, the
machine calls first; otherwise, if sq + n > 7, it refuses when `j` is 31 or more, and else raises `j` by one, takes
that counter buffer and sets `sq` to zero. It then returns `n` buffer words from place `sq`, adds `n` to `sq` and sets
`drawn`. -/
def squeeze (m : Mach K) (n : ℕ) : Option (List K × Mach K) :=
  let read (m : Mach K) := some ((m.buf.drop m.sq).take n, { m with sq := m.sq + n, drawn := true })
  if ¬ (1 ≤ n ∧ n ≤ 7) then none
  else if 0 < m.pend.length ∨ m.called = false then read (m.call X)
  else if 7 < m.sq + n ∧ m.j < 31 then
    read { m with j := m.j + 1, buf := counted X m.msg m.icap (m.j + 1), sq := 0 }
  else if 7 < m.sq + n then none else read m

/-- `Grinds g m m'` is Grind(g) for a whole number `g` of bits, with `g < 64`. It holds if some `nonce` and `w` exist such
that absorbing `nonce` into `m` and squeezing one word gives `[w]` and the machine `m'`. The word `w` must also have a
zero AND with the mask 2^g - 1. -/
def Grinds (g : ℕ) (m m' : Mach K) : Prop :=
  g < 64 ∧ ∃ nonce w, (m.absorb X nonce).squeeze X 1 = some ([w], m') ∧
    X.band w (X.wd (2 ^ g - 1)) = 0

end Mach

/-- The element of the extension field with the limbs `ws`, lowest first, where missing limbs count as zero. -/
def elem (ws : List K) : R := ∑ p ∈ range 4, algebraMap K R (ws.getD p 0) * X.O.y p

/-- Word `i` of `Hash(ws, dom, tag)` under a salt, with `i` below 7. The chain of calls starts from salt words 0 to 5 in
lanes 17 to 22, `tag + 2^16 dom + 2^40 len` in lane 23 and salt word 6 in lane 24. A list of messages (domain 0x29) is
hashed after its count of words, with len = 0. -/
def hashT (salt : ℕ → K) (dom : ℕ) (tag : K) (ws : List K) (i : ℕ) : K :=
  let m := if dom = 0x29 then X.wd ws.length :: ws else ws
  chain X ((m.length - 1) / 16) m (fun l => if l < 6 then salt l else
    if l = 6 then tag + X.wd (dom * 2 ^ 16 + (if dom = 0x29 then 0 else ws.length) * 2 ^ 40) else salt 6) (49 + i)

variable (σ : ℕ → K)

/-- The machine that the witness words `σ` give a recorded transcript `t`. The fields `cap`, `pend`, `msg`, `icap` and
`log` hold the words of the recorded forms, and `sq`, `j`, `called` and `drawn` are copied from `t`. The buffer is
output lanes 0 to 6 of the recorded source call if a call was made, and seven zeros otherwise. -/
noncomputable def view (t : Tr R) : Mach K :=
  ⟨t.cap.map (vk σ), (absorbed X.O t.id t.slots).map (vk σ), t.msg.map (vk σ), t.icap.map (vk σ),
    if t.called then (cols X.O t.src 49 7).map (vk σ) else List.replicate 7 0, t.sq, t.j, t.called,
    t.drawn, t.log.map (List.map (List.map (vk σ)))⟩

/-- `SpecT p Φ` says that for every recorded transcript `t`, the rows of `p t` under the assignment `σ` imply `Φ`. `Φ` is
applied to the machine that `view` gives before the step, the step's result, and the machine that `view` gives after
it. -/
def SpecT {α : Type} (p : T R α) (Φ : Mach K → α → Mach K → Prop) : Prop :=
  ∀ t, Spec X σ (p t) fun r => Φ (view X σ t) r.1 (view X σ r.2)

/-- The form `a` holds a word under `σ`: its value is the image of the word `vk σ a`. -/
def IsWord (a : Lc R) : Prop := ev σ a = algebraMap K R (vk σ a)

/-- `Thread Φ l m r m'` runs one step `Φ i` for each entry `i` of `l`, each from the machine that the last one left.
Constructor `nil` relates the empty list to an unchanged machine. Constructor `cons` takes a step for the head from
`m` to `m₁` with result `a`, then a thread of the rest from `m₁`. -/
inductive Thread {ι α : Type} (Φ : ι → Mach K → α → Mach K → Prop) :
    List ι → Mach K → List α → Mach K → Prop
  | nil (m) : Thread Φ [] m [] m
  | cons {i l m m₁ m₂ a r} : Φ i m a m₁ → Thread Φ l m₁ r m₂ → Thread Φ (i :: l) m (a :: r) m₂

/-- `ReadE m a m'` is ReadE: some list `e` of four words has `elem e` as the value of the form `a`. The machine `m'` is
`m.element e`, which calls first if the pending words would pass 16. -/
def ReadE (m : Mach K) (a : Lc R) (m' : Mach K) : Prop :=
  ∃ e, e.length = 4 ∧ ev σ a = elem X e ∧ m' = m.element X e
/-- `ChalE m a m'` is ChalE: squeezing four words from `m` succeeds with the words `e` and the machine `m'`. The form `a`
takes the value `elem e`, the element with limbs `e`, lowest first. -/
def ChalE (m : Mach K) (a : Lc R) (m' : Mach K) : Prop :=
  ∃ e, m.squeeze X 4 = some (e, m') ∧ ev σ a = elem X e

/-- `ReadKs n m r m'` says that `r` holds `n` forms, each holding a word. The machine `m'` is `m` after absorbing these
words in order. -/
def ReadKs (n : ℕ) (m : Mach K) (r : List (Lc R)) (m' : Mach K) : Prop :=
  r.length = n ∧ (∀ a ∈ r, IsWord σ a) ∧ m' = m.absorbAll X (r.map (vk σ))

/-- Each recorded step is the machine's step of the same name, on the words that its forms hold, and none is a refusal.
Fields `start` and `startConst` give `Mach.init` for a new transcript, with a word tag under statement word 0 equal to
1, or with a constant tag below 2^16. Fields `absorb`, `readK`, `boundary`, `readKs`, `readCalls`, `readE`, `readEs`,
`readList` and `readDigests` fix the reads and absorbs, with `readCalls n` taking 16 n words and `readList` absorbing
limb-major. Fields `squeeze`, `chal`, `chals` and `chalK` fix the draws, and `grind` fixes Grind(g), which leaves the
machine unchanged when `g = 0`. -/
structure Steps : Prop where
  start : ∀ salt tag, σ (stmt 0) = 1 → IsWord σ tag →
    view X σ (new X.O salt tag) = .init X (fun l => vk σ (salt l)) (vk σ tag)
  startConst : ∀ salt tag, Spec X σ (newConst X.O salt tag) fun t =>
    tag < 2 ^ 16 ∧ view X σ t = .init X (fun l => vk σ (salt l)) (X.wd tag)
  absorb : ∀ w, SpecT X σ (absorb X.O w) fun m _ m' => IsWord σ w ∧ m' = m.absorb X (vk σ w)
  readK : SpecT X σ (readK X.O) fun m a m' => IsWord σ a ∧ m' = m.absorb X (vk σ a)
  boundary : SpecT X σ (boundary X.O) fun m _ m' => m' = m.boundary X
  readKs : ∀ n, SpecT X σ (readKs X.O n) (ReadKs X σ n)
  readCalls : ∀ n, SpecT X σ (readCalls X.O n) (ReadKs X σ (16 * n))
  readE : SpecT X σ (readE X.O) (ReadE X σ)
  readEs : ∀ n, SpecT X σ (readEs X.O n) (Thread (fun _ => ReadE X σ) (List.range n))
  readList : ∀ n, SpecT X σ (readList X.O n) fun m r m' => ∃ w : ℕ → ℕ → K, r.length = n ∧
    (∀ i < n, ev σ (r.getD i []) = elem X ((List.range 4).map (w · i))) ∧ m' = m.list X n w
  readDigests : ∀ n, SpecT X σ (readDigests X.O n) fun m r m' =>
    r.length = 7 * n ∧ (∀ a ∈ r, IsWord σ a) ∧ m' = m.digests X n (r.map (vk σ))
  squeeze : ∀ n, SpecT X σ (squeeze X.O n) fun m r m' =>
    r.length = n ∧ (∀ a ∈ r, IsWord σ a) ∧ m.squeeze X n = some (r.map (vk σ), m')
  chal : SpecT X σ (chal X.O) (ChalE X σ)
  chals : ∀ n, SpecT X σ (chals X.O n) (Thread (fun _ => ChalE X σ) (List.range n))
  chalK : SpecT X σ (chalK X.O) fun m a m' => IsWord σ a ∧ m.squeeze X 1 = some ([vk σ a], m')
  grind : ∀ g, SpecT X σ (grind X.O g) fun m _ m' => if g = 0 then m' = m else m.Grinds X g m'

/-- The rules that join specified steps. Field `lift` says that a step with no transcript satisfies its own specification
and leaves the machine unchanged. Field `bind` composes two steps in a row, and fields `seqT` and `eachT` turn a step
for each entry of a list into a `Thread`. -/
structure Joins : Prop where
  lift : ∀ {α} (p : M R α) Φ, Spec X σ p Φ → SpecT X σ (lift p) fun m a m' => Φ a ∧ m' = m
  bind : ∀ {α β} (p : T R α) (f : α → T R β) Φ (Ψ : α → Mach K → β → Mach K → Prop),
    SpecT X σ p Φ → (∀ a, SpecT X σ (f a) (Ψ a)) →
    SpecT X σ (p >>= f) fun m b m' => ∃ a m₁, Φ m a m₁ ∧ Ψ a m₁ b m'
  seqT : ∀ {ι α} (f : ι → T R α) (Φ : ι → Mach K → α → Mach K → Prop) (l : List ι),
    (∀ i ∈ l, SpecT X σ (f i) (Φ i)) → SpecT X σ (seqT f l) (Thread Φ l)
  eachT : ∀ {ι α} (f : ι → T R α) (Φ : ι → Mach K → α → Mach K → Prop) (l : List ι),
    (∀ i ∈ l, SpecT X σ (f i) (Φ i)) → SpecT X σ (eachT X.O l f) (Thread Φ l)

/-- `After Φ n k ws b b'` chains `Φ` over n + 1 calls of a hash, from the state `b` to `b'`. Call `k` takes the first 16
words of `ws`, and the remaining n calls, numbered from `k + 1`, take the rest in the same way. With `n = 0` the
single call `k` takes all of `ws`. -/
def After {β : Type} (Φ : ℕ → List (Lc R) → β → β → Prop) : ℕ → ℕ → List (Lc R) → β → β → Prop
  | 0, k, ws, b, b' => Φ k ws b b'
  | n + 1, k, ws, b, b' => ∃ b₁, Φ k (ws.take 16) b b₁ ∧ After Φ n (k + 1) (ws.drop 16) b₁ b'

/-- `Hashes` claims that a hash in the circuit, run with a step `f` per call whose rows imply `Φ`, computes Hash(ws, dom,
tag) under the salt. Under these hypotheses the rows imply that `0 < dom < 2^24`, `m` has fewer than 2^24 entries, and
the tag is a word. The absorbed forms equal the entries of `m` that the caller fixed, and they and the digest are
words. The seven digest words are `hashT` of the absorbed words, and the states chain by `After Φ` from `b` to the
final state. -/
def Hashes : Prop :=
  ∀ {β : Type} (salt : ℕ → Lc R) (dom : ℕ) (tag : Lc R) (m : List (Option (Lc R)))
    (f : ℕ → List (Lc R) → β → M R β) (Φ : ℕ → List (Lc R) → β → β → Prop) (b : β),
    (∀ k ws b, Spec X σ (f k ws b) (Φ k ws b)) → Spec X σ (hashWith X.O salt dom tag m f b) fun r =>
      (0 < dom ∧ dom < 2 ^ 24 ∧ m.length < 2 ^ 24) ∧ IsWord σ tag ∧
      List.Forall₂ (fun x a => ∀ v, x = some v → a = v) m r.1 ∧ (∀ a ∈ r.1, IsWord σ a) ∧
      (∀ a ∈ r.2.1, IsWord σ a) ∧ r.2.1.map (vk σ) = (List.range 7).map
        (hashT X (fun l => vk σ (salt l)) dom (vk σ tag) (r.1.map (vk σ))) ∧
      After Φ ((m.length - 1) / 16) 0 r.1 b r.2.2

/-- `RowsStmt` claims that, for all fields `K` and `R`, every model `X` and every assignment `σ`, the rows force the
transcript machine. Under these hypotheses `Steps`, `Joins` and `Hashes` all hold. -/
def RowsStmt : Prop :=
  ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K),
    Steps X σ ∧ Joins X σ ∧ Hashes X σ

/-- The capacity lanes after the calls of one round, starting from `cap`. The round lists its calls newest first, so the
oldest call is applied first. -/
def enter (cap : List K) : List (List K) → List K
  | [] => cap
  | ws :: older => capOut X ws (enter cap older)

/-- The capacity lanes after the given rounds, starting from `iv`. The rounds are listed newest first, and each round
starts from the capacity that the rounds before it left. -/
def cv (iv : List K) : List (List (List K)) → List K
  | [] => iv
  | r :: older => enter X (cv iv older) r

/-- Word `p` of the words that a round can give, read from its last call on the capacity that its earlier calls left from
`cap`. Places 0 to 6 are the call's output lanes 0 to 6, and place `p` from 7 on is word `p mod 7` of counter buffer
`p / 7`. It depends only on `cap` and the round's words, that is on one input of the hash. -/
def stream (cap : List K) (r : List (List K)) (p : ℕ) : K :=
  (if p < 7 then bufOut X (r.headD []) (enter X cap r.tail)
    else counted X (r.headD []) (enter X cap r.tail) (p / 7)).getD (p % 7) 0

/-- The machines reachable from `Mach.init` under the salt and tag. Constructor `init` is the start, `absorb` appends a
word, `call` calls on a nonempty list of pending words, and `squeeze` is any squeeze that does not refuse. -/
inductive Reach (salt : ℕ → K) (tag : K) : Mach K → Prop
  | init : Reach salt tag (.init X salt tag)
  | absorb {m} (w) : Reach salt tag m → Reach salt tag (m.absorb X w)
  | call {m} : Reach salt tag m → m.pend ≠ [] → Reach salt tag (m.call X)
  | squeeze {m n ws m'} : Reach salt tag m → m.squeeze X n = some (ws, m') → Reach salt tag m'

/-- The rounds that have ended. This is the whole log if a word was drawn since the last call, and otherwise the log
without its open newest round. -/
def Mach.ended (m : Mach K) : List (List (List K)) := if m.drawn then m.log else m.log.tail
/-- The words absorbed since the last squeeze. If a word was drawn since the last call, these are the pending words alone.
Otherwise they are the words of the open round's calls in order, followed by the pending words. -/
def Mach.since (m : Mach K) : List K :=
  (if m.drawn then [] else (m.log.headD []).reverse.flatten) ++ m.pend
/-- The place after the words read so far from the last call, 7 `j` + `sq`. A further squeeze that reads from that call starts there, or at the next buffer if
it does not fit the rest of this one. Place p is word p mod 7 of buffer p div 7, where
buffer 0 is the call's output and buffer j is its j-th counter buffer. -/
def Mach.place (m : Mach K) : ℕ := 7 * m.j + m.sq

/-- `RoundStmt` claims facts for every machine that `Reach` admits under the salt and tag. Absorbing a word keeps the
ended rounds and appends the word to `since`, a call on pending words keeps both, and `element`, `boundary`, `list`
and `digests` on 7 n words stay reachable. A successful squeeze of n words leaves a newest round `r` of calls of at
most 16 words each and an empty `since`, reads places p to p + n - 1 of the `stream` of `r` on the `cv` of the older
rounds, and moves `place` to p + n, where p mod 7 + n is at most 7 and p + n is at most 224. If `since` was empty and
a call was made, the ended rounds stay the same and p is at least the old `place`; otherwise the older rounds are the
old ended rounds, `r` holds the words of `since` in order, and p is 0. Separately, for every capacity and round,
filling each call with zeros to 16 words changes neither `enter` nor `stream`. -/
def RoundStmt : Prop :=
  ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (X : Model K R) (salt : ℕ → K) (tag : K),
    (∀ m, Reach X salt tag m →
      (∀ w, (m.absorb X w).ended = m.ended ∧ (m.absorb X w).since = m.since ++ [w]) ∧
      (m.pend ≠ [] → (m.call X).ended = m.ended ∧ (m.call X).since = m.since) ∧
      (∀ e, Reach X salt tag (m.element X e)) ∧ Reach X salt tag (m.boundary X) ∧
      (∀ n w, Reach X salt tag (m.list X n w)) ∧
      (∀ n ws, ws.length = 7 * n → Reach X salt tag (m.digests X n ws)) ∧
      ∀ n ws m', m.squeeze X n = some (ws, m') → ∃ r older p, m'.ended = r :: older ∧ m'.since = [] ∧
        ws = (List.range' p n).map (stream X (cv X (ivFs X salt tag) older) r) ∧
        m'.place = p + n ∧ p % 7 + n ≤ 7 ∧ p + n ≤ 7 * 32 ∧ (∀ b ∈ r, b.length ≤ 16) ∧
        if m.since = [] ∧ m.called then m'.ended = m.ended ∧ m.place ≤ p
        else older = m.ended ∧ r.reverse.flatten = m.since ∧ p = 0) ∧
    ∀ cap r, let fill (b : List K) := b ++ List.replicate (16 - b.length) 0
      enter X cap (r.map fill) = enter X cap r ∧ stream X cap (r.map fill) = stream X cap r

/-- `WordStmt` claims that in the pinned field the word of an XOR is the sum of the words, and that a tag below 2^16 adds
to x 2^16 as a number. For g < 64 and w < 2^64, the AND of w with the mask 2^g - 1 is zero exactly if `passes g w`,
the grinding test w mod 2^g = 0. Every element of `Fields.K` is the word of some number below 2^64. -/
def WordStmt : Prop :=
  (∀ a b, word (a ^^^ b) = word a + word b) ∧
  (∀ tag x, tag < 2 ^ 16 → word tag + word (x * 2 ^ 16) = word (tag + x * 2 ^ 16)) ∧
  (∀ g < 64, ∀ w < 2 ^ 64, pinned.band (word w) (word (2 ^ g - 1)) = 0 ↔ passes g w) ∧
  ∀ k : Fields.K, ∃ w < 2 ^ 64, k = word w

end Aggregate.Iop.Fidelity.Transcript
