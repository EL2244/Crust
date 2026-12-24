import Stateless.Steps.Statement.Party
/-! # The stateless signer with its real steps 1 to 5

`Stateless.Sessions` takes steps 1 to 5 of a session, the links, the cookies and the directed MACs as ideal. This file
puts the parties of `Statement.Party` in their place (Lemma 5 for these parts, on the specification's plans and its proof in five
levels). The game loses terms in `2^-256` and `2^-512` of the same kind as those of Theorem 1 of proofs/stateless-four.md, with other constants. For `Q` calls and `n`
requests the loss is about `(67 Q + 1538 n)/2^256 + 8 Q²/2^512`, and tags cost `3 n/q^9`. That theorem prints `66 Q` (one of them for a step of key
import, which is ideal here), `4096 n`, `Q²` and `n/(q^9 - n)`. The terms in `Q`, in `Q²` and for tags are larger here, and the term in `n/2^256` is
smaller. So the loss lies above the printed terms at `2^100` calls and `2^64` requests (`Witness.loss_above_text`), and below them at `2^64` requests
with no call of the forger (`Witness.loss_below_text`). The claims here do not give the printed constants in general.

**The adversary** corrupts one party `J` from the start and runs the coordinator and the network. After it sees `ρ` and `t`, and before
any call of the random oracles, it names its three pieces of the key and of every item, the tag keys that it shares, and every
value under a stored key that `J` holds. The soundness of the proofs needs this order. In the design, the
stored keys are fixed when key generation ends, and its digest `kd` enters the first view of each session, so an earlier call is of use
only if it names `kd` ahead. This is an argument by hand on key generation, and no claim states it. Then the adversary calls the oracles and sends any
request to any honest party, any number of times. So it may copy, reset and rewind them, lead them to different views, run a
session with one honest party alone, and give false facts.

**Approval.** A party takes part on a message when it starts a session on it, which its caller approves. This counts also if the
party then refuses a later round of the request. A session that starts always has a reply 0 (`Witness.started_replies`), so the adversary can have an
answer wherever a party took part. That nothing is lost against the design's "answered" is this argument by hand. As stated, the win
leaves out runs in which a party refused a request after its start and never answered. `μ` is approved once two honest parties took part on messages with this `μ`. A signature is new if its `μ` is not
approved, if no honest party took part on its own message, or if it is not the signature of its `μ`.

**The count** of attempts is that of `Sessions.settledCount`, on the sessions for attempts that an honest evaluator started. The
loss of Theorem 1 grows with it. `Unique65` holds in runs whose count is at most `N`, and `UniqueTail65` adds the chance of the other runs.
`StaysInReach` shows that the adversary cannot raise the count above the attempts within reach of the true values, so
`UniqueReach65` has a condition on these alone. `UniqueLabels65` and `UniqueAll65` take the cap of `2^20` attempts for each `μ` or for each request.

**The simulator** runs the same code for the honest parties, with 0 in place of piece `J` and with random values of its own under
the keys that `J` lacks. It differs in these places. At step 5 it asks the game of sessions for `g` or `w₁` and goes on with this value in
place of the adder's output, in every session. If the other evaluator is `J`, it shifts the halves of `η` so that they open this value,
under a MAC whose key `J` holds. An honest dealer's tags for `J` are uniform, and each tag that `J` later claims is moved by the
difference to the tags of the game of sessions. An honest dealer's tags for an honest prover are 0, since nobody else reads them. A
corrupt dealer's false tags for an honest prover are added to that prover's messages, and stop the verifier. Steps 6 to 9 are
asks to the game of sessions. It runs the forger once, reads no key and programs no oracle. It keeps its oracles' tables, and
the host's notes, which it does not read.

**The cost of the simulator.** For each request it replays the session as an honest party does, in at most 13 rounds and 128 calls of the
random oracles. Draws under keys are not counted, and those for given facts have no cap, since the limit of 5120 facts is dropped. As
written, one answer for the weights of a proof draws `2^24` elements of the field, of which a proof reads under `2^19`, and one stream of
the adder or one pad draws 3 MiB or more, whatever the list. The entries are independent, so they can be drawn when they are read;
`Stateless.Held.byPlace'` states this for the forger's reads of weights alone. Each MLWE distinguisher and the stock forger of Theorem 1 contain this work. The values that the forger
names are functions, which the simulator evaluates only at the places that requests read.

**What is ideal, and so outside the claims.** Key generation, with the digest `kd` and the hop that takes the dealer's draws out of it.
The PRF and the MAC under the seven keys that `J` lacks (its missing seed, three pair keys and three cookie keys), which are
random functions here, so the terms for the PRF do not appear. `𝖦'` and the streams of coins are random oracles apart from
FIPS 204's hash, with classical queries. Corruption is static, there is one version of the rules, and pair keys do not change.
The reasons of refusals, notices of refusal and the design's MAC on replies are not modelled (`Statement.Party`). The coordinator's
rules and progress (Theorem 2) are not stated, since the adversary runs the coordinator. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Nunatak (NoncePiece cOf dither)
open Nunatak.Adder (bit)
open Nunatak.Engine (B64)
open Stateless.Sessions (Index Item Session Poly Tag TagKey KeyPiece Claim Claims Finals Pieces Values Named label maskAt
  polys partOf itemPart itemTags keyTags expectedTag send6 send7 send8 send9 Takes6 Takes7 Takes8 Sound9 IsSignature
  NoneBefore Signs settledCount)

variable (P : Setup)
/-- The place of uniform tags for `J` in the simulator: the label, the verifier, and the item whose masks they read. -/
abbrev TagAt := Dig × Party × Item
/-- The tables that a host keeps: the random oracles, the values under hidden keys, and the simulator's tags. -/
abbrev Own := Call P ⊕ (Draw P ⊕ TagAt)
abbrev Own.Reply : Own P → Type := Two (Call.Reply P) (Two (Draw.Reply P) fun _ => Poly → Tag)
def Own.law : (x : Own P) → PMF (Own.Reply P x)
  | .inl x => Call.law P x | .inr (.inl x) => Draw.law P x | .inr (.inr _) => unif (Poly → Tag)
/-- The values under the keys that `J` holds, as the adversary names them. The others are not read. -/
abbrev Held := (x : Draw P) → Draw.Reply P x
/-- The forger calls an oracle or sends a request, and a refused request gives nothing. -/
abbrev Asks := Call P ⊕ Request P
abbrev Asks.Reply : Asks P → Type := Two (Call.Reply P) fun _ => Option (Steps.Reply P)
/-- A forger. Its first stage names its values, with no call of an oracle. Its second gets the key tags that `J` stores for each verifier. -/
structure Forger where
  (σ : Type) (first : (Rho × Mat) × Vec 6 Fq → PMF (Named × Held P × σ))
  (rest : σ → (Party → Poly → Fin 256 → Tag) → Prog (Asks P) (Asks.Reply P) (Bytes × Sig))
variable {P}
/-- The forger makes at most `c` calls of the oracles and `n` requests. -/
def Forger.Within (B : Forger P) (c n : ℕ) : Prop :=
  ∀ x U, (B.rest x U).Calls Sum.isLeft c ∧ (B.rest x U).Calls Sum.isRight n

section Hosts
variable {Z : Type} {V : Z → Type} (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party) (held : Held P)
/-- A call of an oracle. -/
def oracle (x : Call P) : Prog (Z ⊕ Own P) (Two V (Own.Reply P)) (Call.Reply P x) :=
  call (R := Two V (Own.Reply P)) (.inr (.inl x))
/-- A value under a stored key: the named one if `J` holds the key, and else that of a random function. -/
def keyed (x : Draw P) : Prog (Z ⊕ Own P) (Two V (Own.Reply P)) (Draw.Reply P x) :=
  if (x.key P).HeldBy J then pure (held x) else call (R := Two V (Own.Reply P)) (.inr (.inr (.inl x)))
/-- What the game notes, and no party reads: who took part on which label, the sessions for attempts that an honest
evaluator started, and the formatted messages on which an honest party took part. -/
structure Notes where (took : Set (Party × Dig)) (started : Set Session) (asked : Set Bytes)
/-- Two parties took part on the label. -/
def Notes.Approved (z : Notes) (l : Dig) : Prop := ∃ i j, i ≠ j ∧ (i, l) ∈ z.took ∧ (j, l) ∈ z.took
/-- The honest parties under a hook. A party computes `μ` itself. -/
def host {Memo : Type} (h : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Memo) :
    (x : Asks P) → Notes → Prog (Z ⊕ Own P) (Two V (Own.Reply P)) (Asks.Reply P x × Notes)
  | .inl x, z => (·, z) <$> h.ro x
  | .inr rq, z => if rq.party = J then pure (none, z) else do
    let l := label (muOf H pk rq.sess.S.msg)
    match ← (start h l rq).run with
    | none => pure (none, z)
    | some (y, g) => do
      let r ← (rounds h A l rq y g).run
      pure (r, ⟨insert (rq.party, l) z.took,
        if y ≠ 0 ∧ rq.sess.kind = .attempts then insert rq.sess.S z.started else z.started,
        insert rq.sess.S.msg z.asked⟩)

/-! ## The real game -/
section Real
variable (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey)
/-- The values on which an evaluator `e` runs steps 6 to 9 (Algorithm 16): `g` from its facts, `w₁` from its adder, its own sum over the
shift and the three pieces that it holds, and its tags from the dealer's tags and its stored key tags. The summand that it
lacks counts as 0. -/
def ownValues (x : Ctx) (o : Rounded) : Values :=
  let e := x.sess.party x.me
  let mu := muOf H pk x.sess.S.msg
  let c (i : Item) := cOf H mu (o.w1 i)
  { g := x.g, w1 := o.w1
    total := fun i => polys 0 (fun k => ((shiftOf A (x.g i.1) k).val : Fq)) + ∑ j ∈ univ.erase e, partOf A key F mu (c i) j i
    part := fun W i => if W = e then 0 else partOf A key F mu (c i) W i
    opens := fun W i => if W = e then 0 else (dither ((F x.l i.1).1 W), maskOf ((F x.l i.1).2 i.2 W))
    tag := fun _ W i ps => ∑ p ∈ ps, (x.tags i p + ∑ k, (c i k : Fq) • keyTags (κ e W) (key W) p k)
    ok := fun p W i cl => cl.tag = expectedTag (κ p W) x.l i (c i) cl.ps cl.val }
/-- **The real hook.** -/
def Hook.real : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Unit where
  ro := oracle
  draw := keyed J held
  pieces := F
  dealTags l p W i := pure (itemTags (κ p W) l i (itemPart A ((F l i.1).1 W) ((F l i.1).2 i.2 W)))
  unmask _ _ η mac := pure (η, mac, ())
  settle _ o := o
  step6 x _ o := pure (send6 (ownValues H A pk key F κ x o) x.sess.S)
  step7 x _ o m6 := do
    let v := ownValues H A pk key F κ x o
    need (Takes6 v x.sess.S m6); pure (send7 H pk t v x.sess.S m6)
  step8 x _ o m7 := do
    let v := ownValues H A pk key F κ x o
    need (Takes7 H pk t v x.sess.S m7); pure (send8 v x.sess.S m7)
  step9 x _ o m6 m8 := do
    let v := ownValues H A pk key F κ x o
    need (Takes8 H pk t v x.sess.S m6 m8 ∧ Sound9 H A pk t v x.sess.S m6 m8); pure (send9 H A pk t v x.sess.S m6 m8)
end Real
end Hosts

/-- Attempt `(ν, a)` is *within reach* of `μ`: `a < a*(ν) + 16` and `ν < ν* + 4`, where `a*(ν)` is the first attempt of `ν` that passes (T1)
and (T2), and `ν*` is the first nonce that signs. This reads the true values alone, and no list that the adversary chose. -/
def InReach (H : Bytes → Out) (A : Mat) (s : Pair) (F : Pieces) (mu : Bytes) (i : Item) : Prop :=
  (∃ lo : Index, NoneBefore H A s F mu (i.1, lo) ∧ (i.2 : ℕ) < lo + 16) ∧
    ∃ ν₀ : Index, (∀ ν < ν₀, ∀ a, ¬ Signs H A s F mu (ν, a)) ∧ (i.1 : ℕ) < ν₀ + 4
/-- The count of attempts within reach, over the labels of a set of sessions. For one label it is the sum of `a*(ν) + 16` over
`ν ≤ ν* + 3`, where indices stop at 1024. -/
def reachCount (H : Bytes → Out) (A : Mat) (pk : PK) (s : Pair) (F : Pieces) (started : Set Session) : ℕ :=
  Set.ncard {x : Dig × Item | ∃ S ∈ started, S.label H pk = x.1 ∧ InReach H A s F (muOf H pk S.msg) x.2}
/-- How a run ends: whether the stock verifier accepts the forger's output, whether that output is new, the count of attempts,
the count of values `μ` on which an honest evaluator started a session for attempts, and the count of attempts within their reach. -/
structure Outcome where (valid new : Prop) (count labels reach : ℕ)
set_option synthInstance.maxSize 2048 in
/-- A run with party `J` corrupt. The key, the pieces and the tag keys are drawn as in `Sessions.gameOn`. The result is `event` of
the run's outcome. An output is new if its `μ` is not approved, or no honest party took part on its message, or it is not the
signature of its `μ`. -/
def gameOn (event : Outcome → Prop) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger P) :
    (World.plain H expandA).Prog Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s; let pk := PK.of a t
  let (n, held, x) ← sample (B.first (a, t))
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  let ((m, σ), z) ← aside (Own.law P) ((B.rest x fun W => keyTags (κ J W) (key W)).serve
    (host H a.2 pk J (Hook.real H a.2 pk t J held key F κ)) ⟨∅, ∅, ∅⟩)
  pure (event
    { valid := ← accepts (World.plain H expandA).hash 55 pk m σ
      new := ¬ z.Approved (label (muOf H pk m)) ∨ m ∉ z.asked ∨ ¬ IsSignature H a.2 s J F (muOf H pk m) σ
      count := settledCount H a.2 pk s F ⟨z.started, ∅, ∅⟩
      labels := ((fun S : Session => S.label H pk) '' z.started).ncard
      reach := reachCount H a.2 pk s F z.started })
/-- The game with a cap: the forger wins with a valid and new signature, in a run whose count is at most `N`. -/
def game (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger P) : (World.plain H expandA).Prog Prop :=
  gameOn (fun o => o.valid ∧ o.new ∧ o.count ≤ N) H expandA J B
/-- The game with no cap. -/
def uncapped (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger P) : (World.plain H expandA).Prog Prop :=
  gameOn (fun o => o.valid ∧ o.new) H expandA J B

/-! ## The simulator -/
section Simulator
variable (A : Mat) (J : Party) (n : Named) (held : Held P)
/-- A program that asks the game of sessions and keeps tables of its own. -/
abbrev SimProg (P : Setup) := Prog (Sessions.Ask ⊕ Own P) (Two Sessions.Ask.Reply (Own.Reply P))
/-- An ask to the game of sessions whose answer may be a refusal. -/
def askIdeal (x : Sessions.Ask) : SimProg P x.Reply := call (R := Two Sessions.Ask.Reply (Own.Reply P)) (.inl x)
/-- The named pieces, with 0 in place of piece `J`. -/
def blank : Pieces := fun l ν => (update (n.pieces l ν).1 J 0, fun a => update ((n.pieces l ν).2 a) J (0, 0, 0))
/-- Uniform tags for `J` on an item: those on `ξ` by its nonce, and those on `ξ'` by the attempt. -/
def uniformTags (l : Dig) (W : Party) (i : Item) : SimProg P (Poly → Tag) := do
  let a ← call (R := Two Sessions.Ask.Reply (Own.Reply P)) (.inr (.inr (.inr (l, W, (i.1, 0)))))
  let b ← call (R := Two Sessions.Ask.Reply (Own.Reply P)) (.inr (.inr (.inr (l, W, i))))
  pure fun p => if p.isLeft then a p else b p
/-- What the game of sessions shows at step 5: the roundings, and the item tags of `J`. -/
abbrev Shown := Rounded × (Item → Poly → Tag)
/-- Asks for them. -/
def passStep (x : Ctx) : OptionT (SimProg P) Shown := match x.sess.kind with
  | .nonces => do
    let g ← OptionT.mk (askIdeal (.nonces x.sess.S))
    pure (fun i k => if hk : (k : ℕ) < 5 * 256 then (g i.1).elim 0 fun v => (v ⟨k, hk⟩).val else 0, 0)
  | .attempts => do
    let w ← OptionT.mk (askIdeal (.attempts x.sess.S))
    pure (fun i k => (w i).elim 0 fun v => (v.1 k).val, fun i => (w i).elim 0 Prod.snd)
/-- The shift of the halves of `η` that turns the output on the blank pieces into the rounding `o`. `lessTop v` is `v` less the top part
`r / 2^b` of `r`, modulo `2^κ`; the added multiple of `2^κ` keeps the difference from going below zero. -/
def shiftTo (x : Ctx) (o : Rounded) : Tops := fun k i j =>
  let s := x.sess; let C := s.C
  let r := publicPart A s x.l (blank J n) x.g k i
  let sum := pieceIndex A s x.l (blank J n) s.S.E₂ k i + pieceIndex A s x.l (blank J n) s.S.E₁ k i + r
  let lessTop (v : ℕ) := (v + 2 ^ C.κ * r - r / 2 ^ C.b) % 2 ^ C.κ
  if s.Uses k i ∧ (j : ℕ) < C.κ then bit (lessTop (sum / 2 ^ C.b)) j + bit (lessTop (o (s.item k) i)) j else 0
/-- Adds `Σ_p d_p` to the tag of a claim, over its polynomials. -/
def moveTag (d : Poly → Tag) (cl : Claim) : Claim := { cl with tag := cl.tag + ∑ p ∈ cl.ps, d p }
/-- The errors of a corrupt dealer in the tags that it gave this honest prover. -/
def dealerErrors (x : Ctx) (i : Item) : Poly → Tag :=
  let W := x.sess.party (across x.me)
  if x.sess.S.D = J then x.tags i - itemTags (n.tagKey (x.sess.party x.me) W) x.l i
    (itemPart A ((n.pieces x.l i.1).1 W) ((n.pieces x.l i.1).2 i.2 W)) else 0
/-- The difference between the tags of `J` in the game of sessions and those that the simulator gave it, by item. -/
def tagShift (x : Ctx) (m : Shown) : SimProg P (Item → Poly → Tag) := do
  let gave ← each 64 fun k => uniformTags x.l (x.sess.party x.me) (x.sess.item k)
  pure fun i => m.2 i - gave (Fin.ofNat 64 (x.sess.list.idxOf i))
/-- Moves the tags of a message of step 6 or 7, and of step 8. -/
def moveClaims (d : Item → Poly → Tag) (m : Claims) : Claims := fun i => (m i).map (moveTag (d i))
def moveFinals (d : Item → Poly → Tag) (m : Finals) : Finals := fun i => (m i).map fun e => (moveTag (d i) e.1, e.2)
/-- **The simulator's hook.** A message of steps 6 to 8 from an honest sender is taken only if it is the one of the game of
sessions, that is, if the dealer's errors on it add up to 0. -/
def Hook.sim : Hook P (Sessions.Ask ⊕ Own P) (Two Sessions.Ask.Reply (Own.Reply P)) Shown where
  ro := oracle
  draw := keyed J held
  pieces := blank J n
  dealTags l p W i := if p = J then uniformTags l W i else pure 0
  unmask x V η mac := do
    let m ← passStep x
    if x.sess.party (across x.me) = J then
      let η' := η + shiftTo A J n x m.1
      pure (η', P.mac (held (.etaKey (x.sess.party x.me) V)) η', m)
    else pure (η, mac, m)
  settle m _ := m.1
  step6 x _ _ := moveClaims (dealerErrors A J n x) <$> OptionT.mk (askIdeal (.step6 x.sess.S))
  step7 x m _ m6 := do
    let m6 ← if x.sess.S.E₂ = J then (moveClaims · m6) <$> OptionT.lift (tagShift x m) else do
      need (m6 = (← OptionT.mk (askIdeal (.step6 x.sess.S)))); pure m6
    moveClaims (dealerErrors A J n x) <$> OptionT.mk (askIdeal (.step7 x.sess.S m6))
  step8 x m _ m7 := do
    let m7 ← if x.sess.S.E₁ = J then (moveClaims · m7) <$> OptionT.lift (tagShift x m) else do
      need (m7 = (← OptionT.mk (askIdeal (.step7 x.sess.S fun _ => none)))); pure m7
    moveFinals (dealerErrors A J n x) <$> OptionT.mk (askIdeal (.step8 x.sess.S m7))
  step9 x m _ m6 m8 :=
    if x.sess.S.E₂ = J then do
      let d ← OptionT.lift (tagShift x m)
      OptionT.mk (askIdeal (.step9 x.sess.S (moveClaims d m6) (moveFinals d m8)))
    else do
      need (m8 = (← OptionT.mk (askIdeal (.step8 x.sess.S fun _ => none))))
      OptionT.mk (askIdeal (.step9 x.sess.S m6 m8))
end Simulator

/-- The forger of the game of sessions. It names what the forger names, passes on the key tags, and serves the forger's
requests and calls by the simulator. -/
def toSessions (H : Bytes → Out) (J : Party) (B : Forger P) : Sessions.Forger where
  σ := ((Rho × Mat) × Vec 6 Fq) × Named × Held P × B.σ
  first k := (B.first k).map fun y => (y.1, (k, y))
  rest x U := aside (Own.law P) (Prod.fst <$> (B.rest x.2.2.2 U).serve
    (host H x.1.1.2 (PK.of x.1.1 x.1.2) J (Hook.sim x.1.1.2 J x.2.1 x.2.2.1)) ⟨∅, ∅, ∅⟩)

/-! ## The claims -/

/-- The loss for `c` calls and `n` requests, with `Q = c + 128 n` calls in all, since an honest party makes at most 128 for a request.
Each call may let a false proof through (the weights at `1/|E|`, a point at `64/(|E| - 2^16)`) or guess a hidden salt of 32 bytes. A
call does at most one of these and names at most one salt, so the sum and the factor 2 leave room. Each request may pass its first
false value: a MAC on masks (`blocks/|E|`), a verifier's pair (`1/|E|`), or a MAC of a link, a cookie or a directed MAC (`2^-256`). One
request tests one false value, so the sum also covers the specification's MAC on masks, whose degree is one more. Two values of 64
bytes may collide, or one may be named before it is drawn, and a call names at most seven. At the design's sizes the loss is
under `(70 Q + 1540 n)/2^256 + 8 Q²/2^512` (`Witness.loss_at_256`). -/
def loss (P : Setup) (c n : ℕ) : ℝ :=
  let Q : ℝ := c + 128 * n
  let E : ℝ := Fintype.card P.F.E
  Q * (1 / E + 64 / (E - 2 ^ 16) + 2 / 2 ^ 256) + n * ((P.blocks + 1) / E + 1 / 2 ^ 256) + 8 * Q ^ 2 / 2 ^ 512
/-- **Steps 1 to 5 show the roundings alone** (Lemma 5, for steps 1 to 5, links, cookies and directed MACs). For every function in
place of FIPS 204's hash and of ExpandA, a forger of the real game gives a forger of the game of sessions that wins as often, up
to `loss`, with the same cap and with no cap. -/
def Realizes : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (c n : ℕ) (B : Forger P), B.Within c n →
  let W := World.plain H expandA
  (∀ N, W.Pr (game H expandA J N B) ≤ W.Pr (Sessions.game H expandA J N (toSessions H J B)) + loss P c n) ∧
    W.Pr (uncapped H expandA J B) ≤ W.Pr (Sessions.uncapped H expandA J (toSessions H J B)) + loss P c n
/-- For each request the simulator makes at most three asks on which tags are checked, and one for a session for attempts. -/
def AsksFew : Prop := ∀ (P : Setup) (H : Bytes → Out) (J : Party) (c n : ℕ) (B : Forger P), B.Within c n →
  (toSessions H J B).Requests (3 * n) ∧ (toSessions H J B).Lists n
/-- **Unforgeable and unique, with real steps 1 to 5** (Theorem 1 with the constants of `loss`, on ML-DSA-65's own MLWE instance), in a
run whose count of attempts is at most `N`. -/
def Unique65 : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N c n L : ℕ) (B : Forger P),
  B.Within c n → 6 ≤ L →
  (World.plain H expandA).Pr (game H expandA J N B) ≤
    Listed.bound65 H expandA J N (Sessions.toListed H J (toSessions H J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n
/-- **The same with no cap, and a tail.** For every `N`, the chance of a valid and new signature is at most the bound of `Unique65`
plus the chance that the count of the real run passes `N`. -/
def UniqueTail65 : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N c n L : ℕ) (B : Forger P),
  B.Within c n → 6 ≤ L →
  (World.plain H expandA).Pr (uncapped H expandA J B) ≤
    Listed.bound65 H expandA J N (Sessions.toListed H J (toSessions H J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n +
      (World.plain H expandA).Pr (gameOn (fun o => N < o.count) H expandA J B)
/-- **The adversary cannot raise the count.** An honest evaluator starts a session for attempts only on facts that honest parties
checked, and lists have caps. So the count of a run passes the count of attempts within reach only if a false value passes a tag
or an event of `loss` occurs. -/
def StaysInReach : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (c n : ℕ) (B : Forger P), B.Within c n →
  (World.plain H expandA).Pr (gameOn (fun o => o.reach < o.count) H expandA J B) ≤ (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n
/-- **Theorem 1 on the attempts within reach.** The bound holds in a run in which at most `N` attempts are within reach of the
values `μ` that were started. This condition reads the true values of these `μ` alone. The claim pays four MLWE terms for each attempt
within reach. The design computes a mean of about 89 such attempts for one `μ`, on uniform views, and sets `N` to 128 for each message. No
claim bounds the count within reach, for any hash. -/
def UniqueReach65 : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N c n L : ℕ) (B : Forger P),
  B.Within c n → 6 ≤ L →
  (World.plain H expandA).Pr (gameOn (fun o => o.valid ∧ o.new ∧ o.reach ≤ N) H expandA J B) ≤
    Listed.bound65 H expandA J N (Sessions.toListed H J (toSessions H J B)) L + 2 * ((3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n)
/-- **Theorem 1 by the count of messages.** One `μ` has `2^20` attempts in all. So in a run in which sessions for attempts start on at
most `m` values `μ`, the bound holds at `N = 2^20 m`. This is `2^22` MLWE terms for a message, against the design's `4 · 128`, and by
`Listed.Asks` a stock signer that is secure for `2^64` signatures covers `2^44` messages. -/
def UniqueLabels65 : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (m c n L : ℕ) (B : Forger P),
  B.Within c n → 6 ≤ L →
  (World.plain H expandA).Pr (gameOn (fun o => o.valid ∧ o.new ∧ o.labels ≤ m) H expandA J B) ≤
    Listed.bound65 H expandA J (2 ^ 20 * m) (Sessions.toListed H J (toSessions H J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n
/-- **The same with no condition on the run**, at the cap of `2^20` attempts for each request (`Sessions.UniqueAll`). Here `n` counts
every request to every party in every round. On plan 1 an honest session takes 22 requests for nonces and 27 for attempts, so the
shortest signing pays over `2^27` MLWE terms, and `2^64` stock signatures cover under `2^39` messages. `UniqueLabels65` is tighter. -/
def UniqueAll65 : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (c n L : ℕ) (B : Forger P),
  B.Within c n → 6 ≤ L →
  (World.plain H expandA).Pr (uncapped H expandA J B) ≤
    Listed.bound65 H expandA J (2 ^ 20 * n) (Sessions.toListed H J (toSessions H J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 +
      loss P c n
end Stateless.Steps
