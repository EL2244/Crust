import MoulinMajority.Sealed.Adaptive.OnBytes.Wire
import MoulinMajority.Model.Bytes.Game
/-! # The sealed game on bytes, with parties that fall during the game

The game of `Sealed/OnBytes/Game` on the types of the game with falls: batches, plain and packed, and their six-round online phases under the sealed layer, with the labels, inputs, encodings and
samplers of specs/moulin-majority-bytes.md. Hash, XOF and PRF are random oracles on byte strings, and outputs of XOF and PRF are cut at 2^25 bytes. Each point
of `Process` is computed from them, with no change in
the code (`Same`). Added here: between two steps the adversary may let any machine fall. Short paths name files of this folder.

*Words.* A fall is an adaptive corruption, and a machine stands until it falls. A committee with threshold T bears f = (T - 1)/2 falls. A key run is a key generation or a resharing. A session is what one identifier names.
The steps of a machine in a session lie on one line if no two of them start from one state of the session, and else they fork.

*What a fall shows.* It shows the kept shares, the pair keys and the hedge of the machine, its approvals, and the memory of each of its processes, also of those that have dropped their batch.
The memory is that of the model: the task with its parts, the source of the draw and its nonce, the hashes, the replies as read, the streams under run keys as field elements, the dithers and the shares of the batch.
Nothing is erased after the set-up. The code erases some values that the model keeps, and holds bytes that the model drops, such as refused words and buffers. By hand these are values of the shown keys and the recorded inputs.
A fall shows no ML-KEM seed, since the listed keys serve as names alone. It shows neither the bytes from which a party drew its keys nor the store key of a host. The adversary speaks for the machine from then on.
The reduction programs the oracles at a fall, under run keys, seeds and sums of tags that an earlier call meets only by a guess, which the terms charge.

*What the adversary must call for.* Draws, secrets, seeds, run keys and the bytes of streams are not in the memory. They follow from the keys and the recorded inputs by calls of PRF and XOF, and these calls add to the count of the adversary.
By hand, at 128 machines, a process costs 130 calls for its keys and 254 · 42 for its streams, so up to 2^72 calls at 2^59 steps. This moves no point at which a bound is void (`Statement`).

*What is refused.* After the set-up no first fall is refused, also past the bound f. The game answers nothing to a second fall, to a step of a fallen machine, and to a second command under one number.
A task whose bytes fail a test starts no process. Replies, handed tags and End out of turn end a batch that is not ready, and a reply that a phase cannot read ends the phase. Once the identifier is formed, such an input is a step of its session.
A ready batch takes requests and replies of its phases alone. Requests and online replies out of turn change nothing.

*The set-up* is that of `Sealed/Adaptive/Layer`. It plays the game with falls over ideal channels, refuses a fall past f, ends first and calls neither Hash, XOF nor PRF. A machine that falls there is corrupt from the start,
and its shares reach the adversary only through the public value of the set-up. A machine that falls later shows nothing of the set-up but its kept shares.

*The premise on shown keys.* Pair keys and hedges are drawn after the set-up and apart from it. So the claims rest on this premise: what a fall shows is independent of all key runs, but for the kept shares. No erasure gives this premise for the
specified scheme. In specs/moulin-majority.md, specs/moulin-majority-bytes.md and the code, a stored share keeps pair keys that its key run made. After a key generation
these give the run keys, streams, pads and seals of that run again, with the
recorded identifier. After a resharing they are those among the new parties, and give their tags.
The hedge serves the draws of key runs too, the ML-KEM seed lies beside the share until the committee retires, and old shares stay until a key file comes. So a real fall opens the recorded key runs of its machine, and a fall in this game does not.
Under falls, no bound follows for a key that the specified key runs made or moved. This is a limit of the claims and no attack. Theorem E of
proofs/resets-moulin-majority.md bears the whole history, and `Sealed/Adaptive/Keys` plays key runs
under the layer on field elements, in a game that no claim joins to this one.

*The budget* is that of `Sealed/Adaptive/Layer` too. It is read at the end, over all committees and all sessions of all keys: at most f members of each committee have fallen, and each session under which a machine
stepped has a signer that never fell and whose steps lie on one line. So one committee past f, also one that keeps no share, or one session with no such signer, also by an End at restored copies, voids the claims on all keys.
The adversary can cause this at will, since it copies processes and repeats draws. Four steps fork a signer: two starts on the same bytes, or a start and a copy, and the first reply at both. By hand, 12 steps and no fall void all claims at T = 3,
and so do 8 steps and one fall, or 260 steps and 63 falls at T = 128, with no approval. No claim bounds the chance of such a session with sound seeds and no copies.

*The goal.* A forgery counts under a key whose kept shares carry one public key, which no claim shows of the set-up, whose named threshold is at most T, and of which a machine that never fell
keeps a share. A message is excused by one signing set whose standing members all approved one request, read at the end. Members that fell need not approve, so T - f approvals and f falls, also later ones, excuse it with no session.
A request names the signing set and the attempts. An approval of the specification never names the attempts, and names the set as an option, which the levels above 1 need. The levels of the common game excuse more: commands to move a key,
which the machines ignore, can make it count as lost there.

*Ideal or fixed.* Pair keys and hedges are uniform, so ML-KEM and its terms are absent, and one pair key serves all sharings of a pair. One committee keeps shares. It may keep many keys here, where the specification allows one stored share
for a committee, so the specified case is one key. Many keys need many committees that keep shares, which no claim on bytes plays. The bytes of the committee and the names of sharings are fixed before the oracles
are drawn, where a real name is a value of Hash and parties choose their keys. Values on which, by hand, no word depends come from a spare table, which the adversary may read, and so do hashes of strings of 2^64 bytes or more.
A fall shows some of these values.

The other limits of `Sealed/OnBytes/Game` hold here too. Among them: H is cut at 256 bytes, and the term for SampleInBall (2^-182 at 2^128 calls) is not joined. A forgery is a decoded signature on M′ with at most 55 hints. Approvals
are never spent, and excuse a message also where no machine would act on them, so strong and one-more forgeries are outside. A copy that only drops is a fork once another process has taken that step. The duties of the caller, what the channel shows and the lack of
expiry are as there. Left out: key runs under the layer, a fall inside a step, a read that is no fall, erasure during the game, the clock, key consistency, identification, key files, three rounds and helped
Moulin. The claims are upper bounds. `Witness` shows that their premises can be met by runs with no session, and that one degenerate run, outside the caps, signs. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type}

/-- H, ExpandA and the tie weights; Hash, XOF and PRF; and the spare table. -/
abbrev Octet (G : Setup) := Ora ⊕ Fun ⊕ Point G
abbrev Octet.Ans (G : Setup) : Octet G → Type := Two Ora.Ans (Two Fun.Ans Point.Ans)
def Octet.law (G : Setup) : (z : Octet G) → PMF (Octet.Ans G z) := laws Ora.law (laws Fun.law Point.law)
abbrev Octets (G : Setup) := Prog (Octet G) (Octet.Ans G)
def fn (f : Fun) : Octets G f.Ans := .ask (.inr (.inl f)) .ret
def spare (x : Point G) : Octets G x.Ans := .ask (.inr (.inr x)) .ret
def hashIn (w : String) (parts : List Bytes) : Fun := .hash (encode (label w :: parts))
def xofIn (w : String) (parts : List Bytes) : Fun := .g (label w) (encode parts)
def prfIn (key : Dig) (w : String) (parts : List Bytes) : Fun := .prf (List.ofFn key) (label w) (encode parts)
/-- A party's index in one byte and in two. -/
def part (j : Party G) : Bytes := le 1 (G.point j)
def num (j : Party G) : Bytes := le 2 (G.point j)
def Label.tag : Label → String | .view => "view tag" | .failed => "failed tag"
def Label.stream : Label → String | .view => "view stream" | .failed => "failed stream"
variable (N : Setting G V)
/-- The parties are in the committee, and the strings are fewer than 2^64 and have less than 2^64 bytes. -/
def Setting.Names (l : List (Party G)) (y : List Bytes := []) : Prop := (∀ j ∈ l, j ∈ G.members N.home) ∧ y.length < 2 ^ 64 ∧ ∀ p ∈ y, p.length < 2 ^ 64
/-- The input of a point that one call answers. -/
def Setting.input : Point G → Option Fun
  | .hash (.rid parts row) => let y := parts ++ row.map List.ofFn
    if N.Names [] y ∧ parts.getLast? = some (text "sealed") then some (hashIn "rid" y) else none
  | .hash (.view th common row) => let y := row.flatMap List.ofFn
    if N.Names [] [common, y] then some (hashIn "view" [List.ofFn th, common, y]) else none
  | .hash (.next th common) => let y := common.map (Fin.ofNat 256)
    if N.Names [] [y] ∧ ∀ n ∈ common, n < 256 then some (hashIn "view" [List.ofFn th, y]) else none
  | .hash (.opening th ts msg) =>
    if N.Names [] [msg] ∧ ts.length < 256 ∧ ∀ τ ∈ ts, τ < 256 then some (hashIn "sign" [List.ofFn th, counted ts, msg]) else none
  | .hash (.part y) => if N.Names [] [y] then some (xofIn "private" [y]) else none
  | .keyed k (.run rid p) => if N.Names [p.1, p.2] then some (prfIn k "run" [List.ofFn rid, part p.1, part p.2]) else none
  | .keyed k (.echo a b th (.inl x)) =>
    if N.Names [a, b] [x.1, x.2] then some (prfIn k "echo" [x.1, part a, part b, List.ofFn th, x.2]) else none
  | .keyed k (.mark l a b v) => if N.Names [a, b] then some (prfIn k l.tag [num a, num b, List.ofFn v]) else none
  | .draw hedge s => if s.1 < 2 ^ 72 then
      some (prfIn hedge "sealed draw" [[.ofNat 256 (s.1 / 2 ^ 64), 0], le 8 (s.1 % 2 ^ 64), List.ofFn s.2]) else none
  | .nonce dr i p => if N.Names [i] ∧ p < 2 ^ 64 then some (prfIn dr "sealed nonce" [N.key i, le 8 p]) else none
  | .secret dr i p => if N.Names [i] ∧ p < 2 ^ 64 then some (prfIn dr "sealed secret" [N.key i, le 8 p]) else none
  | .seeds sv th i => if N.Names [i] then some (prfIn sv "sealed seed" [List.ofFn th, num i]) else none
  | .bindKey rk rid p => if N.Names [p.1, p.2] then some (xofIn "key" [List.ofFn rk, List.ofFn rid, num p.1, num p.2]) else none
  | .bindSeed seed nonce i c => if N.Names [i] then some (xofIn "seed" [List.ofFn seed, List.ofFn nonce, num i, le 2 c]) else none
  | .markHash v a b y => if N.Names [a, b] then some (xofIn "sealed tag hash" [List.ofFn v, num a, num b, List.ofFn y]) else none
  | .cover l sum v i => if N.Names [i] then some (xofIn l.stream [List.ofFn sum, List.ofFn v, num i]) else none
  | .audit rid word => if N.Names [] [word] then some (xofIn "audit" [List.ofFn rid, word]) else none
  | _ => none
/-- The input of the stream from a to b for the use u, modulo q if h is set. -/
def streamIn (rk : Dig) (a b : Party G) (u : Use) (h : Bool) : Option Fun :=
  (StreamId.input (u, h, .ofNat _ (G.point a), .ofNat _ (G.point b))).map fun y => xofIn y.1 (List.ofFn rk :: y.2)
/-- The input of stream j of a dither. -/
def ditherIn (seed rid salt : Dig) (i : Party G) (c : Fin 64) (j : Fin 8) : Fun :=
  xofIn "dither" [List.ofFn seed, List.ofFn rid, List.ofFn salt, num i, le 2 c, le 2 j]
/-- An answer as a string of bytes, and back. -/
def bytesOf : (f : Fun) → f.Ans → ℕ → Fin 256 | .hash _, y => nth y | .g .., y => nth y | .prf .., y => nth y
def ofBytes : (f : Fun) → (ℕ → Fin 256) → f.Ans | .hash _, u => fun k => u k | .g .., u => fun k => u k | .prf .., u => fun k => u k
/-- A point takes the first bytes of the answer, and seed c is block c of 64 bytes. -/
def Point.cut : (x : Point G) → (ℕ → Fin 256) → x.Ans
  | .keyed _ (.run ..), u | .hash _, u | .draw .., u | .nonce .., u | .secret .., u | .markHash .., u => fun k => u k
  | .keyed _ (.echo ..), u => fun k => u k
  | .keyed _ (.mark ..), u => fun k => u k
  | .seeds .., u => fun c k => u (64 * c + k)
  | .bindKey .., u | .bindSeed .., u => fun k => u k
  | .cover .., u | .audit .., u => fun k => u k
  | .streams .., _ => 0
  | .dither .., _ => 0
/-- The value at a point. -/
def Setting.value : (x : Point G) → Octets G x.Ans
  | .streams rk a b => if N.Names [a, b] then do
      let w ← spare (.streams rk a b)
      let one (u : Use) (h : Bool) : Octets G (Option Drawn) := (streamIn rk a b u h).elim (pure none) fun f =>
        (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f
      let v ← uses.mapM fun u => Prod.mk <$> one u false <*> one u true
      pure fun u n => let y := v.getD (uses.idxOf u) (none, none)
        (y.1.elim (w u n).1 fun d => (d n : Moulin.Fp), y.2.elim (w u n).2 fun d => (d n : Fq))
    else spare _
  | .dither seed rid salt i c => if N.Names [i] then each 8 fun j => fn (ditherIn seed rid salt i c j) else spare _
  | x => (N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f
/-- The oracles of the process. -/
def Setting.oracle : (z : Oracle G) → Octets G (Oracle.Ans G z) | .inl z => .ask (.inl z) .ret | .inr x => N.value x

/-- Open process p on the bytes of a task, a period and a seed, copy a process, or feed it. -/
inductive Bid | «open» (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) | copy (p p' : ℕ) | feed (p : ℕ) (y : Feed)
/-- The hash of a key. -/
def keyHash (key : KeyInfo) : Octets G Bytes := do
  let A ← (.ask (.inl (.a key.rho)) .ret : Octets G Mat); let T := ofQ (nth key.t)
  let image ← fn (hashIn "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (T n).2)))])
  List.ofFn <$> fn (hashIn "key" [List.ofFn key.rho, pack [(true, 1536)] T, List.ofFn image])
/-- The order to the process. A task must hold the hashes of the committee and of the key, and the purpose of the draw is the kind of the batch.
A copy of a process onto itself stands for a refusal. -/
def Setting.order (pub : List KeyInfo) : Bid → Octets G (Order G V)
  | .copy p p' => pure (.copy p p')
  | .feed p y => pure (.feed p y)
  | .open p task period seed => match (decodeParts task).bind fun parts => (N.task pub parts).map (parts, ·) with
    | some (parts, t@(.batch _ key _)) => do
      let cohort ← fn (hashIn "cohort" [N.committee]); let named ← keyHash key
      pure (if parts.getD 3 [] = List.ofFn cohort ∧ parts.getD (parts.length - 2) [] = named then
        .start p t (period + 2 ^ 64 * (if t.slots = 0 then 2 else 4), seed) parts else .copy p p)
    | _ => pure (.copy p p)
/-- The scheme on bytes. -/
@[reducible] def onBytes : Scheme (types G V) (Octet G) (Octet.Ans G) where
  In := Bid
  Out := Said G
  State := Store G × Desk G V
  Shared := List (Party G)
  setup := (layered N.form).setup.via N.oracle
  card _ i := i
  given := Given N.level
  coins := .pure ()
  step i _ x _ s := onOracles do
    let o ← x.elim (pure ∘ .inl) fun b => .inr <$> N.order (s.1.1.map (·.2.1)) b
    (fun y => ((y.1, []), s.1, y.2)) <$> ((s.2.step i N.form s.1.1 o).via (Want.real i s.1.2.1 s.1.2.2)).via N.oracle
  ideal _ _ x := x.elim
  verify pub k msg σ := ((layered N.form).verify pub k msg σ).via N.oracle
variable {N}
/-- The record of a run as the goals read it: commands, answers and corruptions. -/
def asRead (g : Config (onBytes N)) : Config (layered N.form) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, g.state, g.shared⟩
variable (N)
/-- Any machine may fall at any time. -/
def modelOnBytes : Model (onBytes N) := .adaptive fun c => c.T - 1
/-- The chance of reaching a goal of the process in a run whose record meets P. The machines that fell in the set-up are corrupt from the start. -/
def reachIf (P : Log (layered N.form) → Prop) (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : ℝ := (Env.random (Octet.law G)).Pr do
  let (pub, state, C) ← (onBytes N).setup
  let (a, g) ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (modelOnBytes N).answer ⟨⟨pub, C.map .corrupt⟩, state, C⟩
  pure ((← (win a (asRead g)).via N.oracle) ∧ P (asRead g).log)
/-- The chance of a forgery, within the budget. -/
def forgeryOnBytes (A : Threshold.Adversary (onBytes N) (Forgery (types G V))) : ℝ := reachIf N Budget forges A
end MoulinMajority.Adaptive.Sealed.OnBytes
