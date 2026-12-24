import MoulinHelped.Sealed.OnBytes.Wire
import MoulinHelped.Model.Bytes.Game
/-! # The sealed game of helped Moulin on bytes

Batches, plain and packed, the deposit and online phases of four and of six rounds under the sealed layer, with the labels, inputs, encodings and samplers of
specs/moulin-majority-bytes.md and, for the parts that it leaves to the crate, those of the crate. Hash, XOF and PRF are random oracles on byte strings, and
outputs of XOF and PRF are cut at 2^25 bytes. Each point of `OnBytes/Process` is
computed from them. Values under a run key and pads are draws by rejection, 0 once the words are spent. A pad reads one stream for each modulus, and a dither eight streams.

H is cut at 256 bytes. A forgery is a decoded signature on M′, tested by Verify_internal with at most 55 hints. An approval is never spent, so strong and one-more forgeries are
outside. That SampleInBall may need more than 256 bytes of H has a term of its own in `Model/ShortChallenge`, which is stated for the game without tests of a verdict and is not joined here. By hand it is
2^-182 at 2^128 classical calls, and at 2^59 steps it passes the terms for verdicts from 2^187 calls on, at fewer steps sooner. At 2^128 calls in superposition it is about 2^-147 in depth 2^32, 2^-115 in depth 2^64 and 2^-51 in full depth, where it
passes all computed terms and reaches 1 near 2^154 calls.

The process asks for some values that no step uses, as read by hand: tags and streams for machines outside the committee, tags on values that no echo sends, the
streams of late pads, the halves modulo q of pads under run keys that hold values modulo P alone, and the first hash of a phase on 256 attempts or more. These come from a spare
table, which the adversary may read as well. So do hashes of strings of 2^64 bytes or more, and the claims are meant for shorter strings. A pad under a pair key is read
for both moduli, also where the code reads one. These pads share their label and keys with the late pads of runs that make or move keys, which do not occur here. Their
contexts alone keep them apart. The term for collisions of Hash pays for a context that meets another hash of a batch or a phase, and the case of a key run holds by hand alone.

*Ideal or fixed.* Key generation and resharing lie in a set-up over ideal channels, which ends first and calls neither Hash, XOF nor PRF. Shares of corrupt
parties reach the adversary through its public value. Pair keys and hedges are uniform, one pair key serves all sharings of a pair, and corruption is static.
One committee keeps shares, of up to 2^23 keys, where the specification ties a description of a committee to one key, so many committees follow by hand alone. Its bytes and the names of sharings are fixed before the oracles are drawn, where a real name is a value of Hash and corrupt
parties choose their keys. All builds are equal, and the claims on the process hold for any public values in contexts and for any rule by which a six-round phase may end with no fault. So no
claim shows that these values or that rule protect anything, and none tests the masked key in the context of the deposit. This context and the later ones share the label mask, with two parts and three.

*Left to the caller.* An approval names the key, the signers and the attempts, and not the kind of phase, where the code's caller passes the message alone, so the levels above 1 rest on
the caller. The approvals of the specification name no attempts. By hand, an approval in the game at the first request covers them, at up to twice the steps. A helper opens six rounds with no approval. After its last message a party takes no further call on the sealed batch, where the code would still answer handed tags. No key file is signed, where the specification signs one after each key run, and
a request for a message that starts with 255 is refused. No run without the layer occurs. Batches for crates above, the coordinator and its rule for the kind of phase are outside.

*More for the adversary.* It names the period, and nothing expires. End out of turn drops a batch that runs. A failed verdict keeps the batch, so lies can spend attempts with no
bound here.

*Less for the adversary.* A complaint, a changed own entry or a reply that cannot be read erases the batch, so a party that keeps it is not covered. The budget
ranges over all sessions of all keys, where proofs/resets-moulin-majority.md counts key by key, and a copy that only drops on a failed test is a hit once
it and another process have taken that step under one identifier. So
one session in which each honest signer forks voids the claims for all keys. Helpers count for nothing in the budget, and beside T - 1 corrupt signers one fork of the one honest
signer voids them. The budget stands in the goal, and `OnBytes/Unhit/Statement` takes it out for runs with no copy and no repeated draw. An approval excuses its message also where no machine would act on it, as for a string that
starts with 255, so no claim shows that this refusal protects anything.

*What shows.* The channel tells replies, handed tags and End apart. A nonce and a complaint are shown as values, which the code writes as 64 bytes and as the
index in one byte. All other aborts and an end with no message give the same word, so it does not show that forms are read here before the own hash and the sum are
tested. In a phase later calls tell a failed step, which erases the batch, from an end with no attempt left. Erasure shows only in this way: a helper keeps its term here, where the code
erases it. A failed verdict shows as zeros. The claims are upper bounds, whose leading terms beside key-only forgery `OnBytes/Claims` prints: 2^-169 for each
run, at least 2^-103 at 2^59 steps and 128 machines.
`OnBytes/WitnessRun` shows one degenerate run that ends in a signature, and the tie in `Refine/MoulinHelpedSealed` carries the bounds to the code. One of its claims says that the code gives the words of this game at each spare table, for committees of the crate's form, strings below 2^60 bytes
and a caller that keeps the duties listed there. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority MoulinHelped.Sessions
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
/-- The number of attempts with a challenge that the lengths tell, in the contexts of rounds 2, 3 and 4. -/
def Told.count (z : Told) : ℕ := if 15488 ≤ z.facts.length then (z.facts.length - 15488) / 5377 else
  if z.common.length < z.facts.length then (z.facts.length - z.common.length) / 120 else z.facts.length / 22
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
  | .hash (.opening th fast ts msg) =>
    if N.Names [] [msg] ∧ ts.length < 256 ∧ ∀ τ ∈ ts, τ < 256 then some (hashIn "sign" [List.ofFn th, counted ts, msg, [if fast then 1 else 2]]) else none
  | .hash (.deposit rid y) => if N.Names [] [y] then some (hashIn "mask" [List.ofFn rid, y]) else none
  | .hash (.context v z) => if N.Names [] [z.facts, z.common] ∧ z.live = z.count then some (hashIn "mask" [List.ofFn v, z.facts, z.common]) else none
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
/-- The input of the pad of the pair p on the context v, modulo q if h is set. -/
def padIn (k v : Dig) (p : Party G × Party G) (h : Bool) : Fun := prfIn k "pad" [List.ofFn v, part p.1, part p.2, le 8 (modulus h)]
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
  | .keyed _ (.pad ..), _ => 0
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
  | .keyed k (.pad v p) => if N.Names [p.1, p.2] then do
      let x ← fn (padIn k v p false); let y ← fn (padIn k v p true)
      pure fun n => ((Stream.draw x (modulus false) n : Moulin.Fp), (Stream.draw y (modulus true) n : Fq))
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
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, g.state, ()⟩
variable (N)
/-- The chance of reaching a goal of the process, within the budget. -/
def reach (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ Budget (asRead g).log)) A
/-- The chance of a forgery at a level, counted at approval. -/
def forgeryOnBytes (level : Fin 5) (A : Threshold.Adversary (onBytes N) (Forgery (types G V))) : ℝ := reach N ((model N.form).unapproved level) A
end MoulinHelped.Sealed.OnBytes
