import Potluck.Spec.Protocol
/-!
# The protocol with batches and its optimisations, against static corruptions, with no random oracle

The signers' algorithms and the winning condition are those of `Protocol.lean`, and key generation and the box are
ideal. The differences:
* The corrupt parties are fixed before the key is generated (`Group.f` is not used).
* The PRF is a fixed function. Sessions may share seeds and pair keys, by any rule on `sid` that all parties follow.
* The adversary chooses the masks that an honest signer shares with corrupt ones. This covers pair keys of its choice.
* One key check serves any number of sessions, which the adversary may even choose after seeing the result.
  This covers batches. The sessions of a failed check still open `iv_pre`.
* The box also opens `a + p` for a fresh `p`.
* The box may share an encoding of the tree, such as the sketch of `StaticSketch.lean`, in the place of its nodes.

Not covered: pruning, one-round signing, resharing, retried key generation, and everything inside the box, which here
is the whole of `preSign` (its circuits, and any masked value that an MPC protocol opens). The implementation's normal
form, shorter tickets and weighted key shares amount to wrappers around the forger. `NormalFormIsPublic` proves the algebra
of the first, and `Rep3.E2E.WeightedShares` treats the last for three parties.
-/
namespace Faest.Static
open Prog hiding pure bind
open Group (Sid Coins Request lazily)
variable {G : Group} {α : Type}

/-! ## Encodings of the tree -/

/-- The box shares `encode` of the nodes (a short encoding is padded with zeros). In Round 2 a signer sends the
inner product of its pad with each of the `rows` of the challenge. -/
structure Code (G : Group) where
  encode : G.Nodes → G.Nodes
  rows : G.C.Key → List G.Nodes

def Code.release (c : Code G) (ch3 : G.C.Key) (v : G.Nodes) : List G.K :=
  (c.rows ch3).map fun row => GF.sumOver fun j : Fin (2 * G.C.P.L - 2) => row[j] * v[j]

/-- The tree, with the hidden leaves and their ancestors set to zero. -/
def visible (G : Group) (ch3 : G.C.Key) (v : G.Nodes) : G.Nodes :=
  Vector.ofFn fun j => if G.C.hidden (ch3.setWidth _) (j.val + 1) then 0 else v[j]

/-- What is released does not depend on the hidden nodes. -/
def Code.Safe (c : Code G) : Prop := ∀ ch3 v, G.C.admissible ch3 = true →
  c.release ch3 (c.encode v) = c.release ch3 (c.encode (visible G ch3 v))

/-- As in `fig:protocol`: share every node, and release the revealed ones. -/
def Code.table (G : Group) : Code G where
  encode v := v
  rows ch3 := (G.C.revealed (ch3.setWidth _)).map fun α => Vector.ofFn fun j => if j.val + 1 = α then 1 else 0

/-! ## The PRF, and its security under many keys -/

abbrev CoinsInput (G : Group) := G.C.Mu × Sid G × G.Party
abbrev MaskInput (G : Group) := G.C.Mu × Request G × (G.Party × G.Party)

/-- The PRF on the two kinds of input, `(lbl, sid, i)` and `(lbl, (sid, Q, μ), {i, j})`. For `advPrf` to be small, it
must depend on all of its input, every field of `sid` included, and be pseudorandom on all of its output. So an
implementation's shorter outputs are to be extended by further PRF output, not by zeros, and if it hashes `sid` then
`advPrf` includes the chance of a collision. -/
structure Prf (G : Group) where
  coins : G.Seed → CoinsInput G → Coins G
  mask : G.Seed → MaskInput G → G.Word

/-- A key is named by a label and its one or two holders. -/
abbrev KeyName (G : Group) := Bits × List G.Party

inductive PrfQ (G : Group) where
  | ro (q : Query)
  | coins (key : KeyName G) (x : CoinsInput G)
  | mask (key : KeyName G) (x : MaskInput G)

abbrev PrfSig (G : Group) : Sig := ⟨PrfQ G, fun | .ro .. => G.C.Ans | .coins .. => Coins G | .mask .. => G.Word⟩

abbrev Keyring (G : Group) := List (KeyName G × G.Seed)
abbrev Outputs (G : Group) := List ((KeyName G × CoinsInput G) × Coins G) × List ((KeyName G × MaskInput G) × G.Word)

/-- Each name stands for an independent uniform key, drawn when it is first used. -/
def realPrf (F : Prf G) : (q : PrfQ G) → Keyring G → Prog G.C.O ((PrfSig G).R q × Keyring G)
  | .ro q, s => .query q fun a => pure (a, s)
  | .coins key x, s => do let r ← lazily (bits _) key s; pure (F.coins r.1 x, r.2)
  | .mask key x, s => do let r ← lazily (bits _) key s; pure (F.mask r.1 x, r.2)

/-- Each name stands for an independent random function. -/
def idealPrf : (q : PrfQ G) → Outputs G → Prog G.C.O ((PrfSig G).R q × Outputs G)
  | .ro q, s => .query q fun a => pure (a, s)
  | .coins key x, s => do let r ← lazily G.randomCoins (key, x) s.1; pure (r.1, r.2, s.2)
  | .mask key x, s => do let r ← lazily (vec GF.random _) (key, x) s.2; pure (r.1, s.1, r.2)

def withPrf (F : Prf G) (D : Prog (PrfSig G) α) : Prog G.C.O α := do pure (← D.simulate (realPrf F) []).1
def withRandom (D : Prog (PrfSig G) α) : Prog G.C.O α := do pure (← D.simulate idealPrf ([], [])).1

/-- The advantage of `D` against `F`. The hash `H` is a fixed function, which `F` may depend on. -/
def advPrf (H : Query → G.C.Ans) (F : Prf G) (D : Prog (PrfSig G) Bool) : Rat :=
  probWith H (withPrf F D) - probWith H (withRandom D)

/-! ## The game -/

structure Setup (G : Group) where
  corrupt : List G.Party
  /-- Sessions with equal labels use the same seeds, for example those of one batch. -/
  seedLabel : Sid G → Bits
  /-- The same for pair keys. A constant gives long-term keys. -/
  pairLabel : Sid G → Bits
  code : Sid G → Code G

inductive Call (G : Group) where
  | ro (q : Query)
  | sign (msg : Bits) (rho : G.C.Key)
  /-- step P2: the parties `first` input key shares, the corrupt ones their entries of `shares` -/
  | check (first : Vector G.Party G.t) (shares : Vector G.Triple G.t)
  /-- the other steps of one session, with the key of check number `b` (`sid.first` is only part of the name) -/
  | presign (b : Nat) (sid : Sid G) (coins : Vector (Coins G) G.n)
  /-- `known` is the sum of the masks that `i` shares with the corrupt members of `Q` -/
  | round1 (sid : Sid G) (i : G.Party) (Q : G.Quorum) (msg : Bits) (known : G.Word)
  | round2 (sid : Sid G) (i : G.Party) (msg : Bits) (a : Vector G.K 7) (m : G.K)

inductive Opened (G : Group) where
  | refused
  | aborted (ivpre : BitVec 128)
  | ok (b : G.Blob) (aPlusP : Vector G.K 7)

abbrev Api (G : Group) : Sig := ⟨Call G, fun
  | .ro .. => G.C.Ans
  | .sign .. => Option (Signature G.C.P)
  | .check .. => Option G.K
  | .presign .. => Opened G
  | .round1 .. => Option G.Word
  | .round2 .. => G.Reply⟩

/-- A forger gets the public key and the key shares of the corrupt parties. -/
abbrev Forger (G : Group) := PK G.C.P → (G.Party → Option G.Triple) → Prog (Api G) (Bits × List Bits)

structure State (G : Group) where
  /-- for each key check, the interpolated key if it passed -/
  checks : List (Option G.C.Key) := []
  sessions : List (Sid G × G.C.Presig × Vector (Coins G) G.n) := []
  votes : List G.Vote := []
  signed : G.C.Signed := []

def hashing (p : Prog G.C.O α) : Prog (PrfSig G) α := p.lift (S := G.C.O) fun q => ask (S := PrfSig G) (.ro q)

/-- Step P4: uniform Shamir shares of `x`, each under its signer's pad. -/
def maskedShares {S : Sig} {m : Nat} (sid : Sid G) (x : Vector G.K m) (pad : G.Party → Vector G.K m) :
    Prog S (List (Vector G.K m)) := do
  let r ← vec (vec GF.random m) (G.t - 1)
  pure (sid.signers.map fun i => G.plus (G.shareOf x r i) (pad i))

variable (E : Setup G)

def Setup.leak (share : G.Party → G.Triple) (i : G.Party) : Option G.Triple := if i ∈ E.corrupt then some (share i) else none

/-- The honest members of `Q` other than `i`. -/
def Setup.peers (Q : G.Quorum) (i : G.Party) : List G.Party := (G.members Q).filter fun j => j ∉ E.corrupt ∧ j ≠ i

/-- Step P1 for the listed (honest) signers. -/
def expandAll (lbl : G.C.Mu) (sid : Sid G) : List G.Party → Vector (Coins G) G.n → Prog (PrfSig G) (Vector (Coins G) G.n)
  | [], coins => pure coins
  | i :: is, coins => .query (.coins (E.seedLabel sid, [i]) (lbl, sid, i)) fun c => expandAll lbl sid is (coins.set i c)

def pairMask (lbl : G.C.Mu) (r : Request G) (ij : G.Party × G.Party) : Prog (PrfSig G) G.Word :=
  ask (S := PrfSig G) (.mask (E.pairLabel r.sid, [ij.1, ij.2]) (lbl, r, ij))

def oracles (k : G.C.Key) (pk : PK G.C.P) (lbl : G.C.Mu) (share : G.Party → G.Triple) :
    (q : Call G) → State G → Prog (PrfSig G) ((Api G).R q × State G)
  | .ro q, s => .query (.ro q) fun a => pure (a, s)
  | .sign msg rho, s => do
    let σ ← hashing (G.C.sign' k pk msg rho)
    pure (σ, { s with signed := (msg, σ) :: s.signed })
  | .check first shares, s =>
    if ¬ first.toList.Nodup then pure (none, s) else do
    let x := G.interpolate first fun p => if first[p] ∈ E.corrupt then shares[p] else share first[p]
    let ω ← GF.random
    let v := ω * (x[2] + x[1] ^ 3 + x[1] * x[0])
    pure (some v, { s with checks := s.checks ++ [if v = 0 then some x[0].val else none] })
  | .presign b sid coins, s =>
    if (s.sessions.lookup sid).isSome ∨ ¬ sid.wellFormed then pure (.refused, s) else
    match s.checks.getD b none with
    | none => do pure (.aborted (← bits 128), s)
    | some key => do
      let pre ← hashing (G.C.freshPresig key pk)
      let coins ← expandAll E lbl sid (sid.signers.filter (· ∉ E.corrupt)) coins
      let sHat ← maskedShares sid (G.ticket pre.a coins) (coins[·].s)
      let kHat ← maskedShares sid ((E.code sid).encode (G.nodesOf pre)) (coins[·].pad)
      let p ← vec GF.random 7
      pure (.ok ⟨pre.pub, sHat, kHat⟩ (G.plus pre.a p), { s with sessions := (sid, pre, coins) :: s.sessions })
  | .round1 sid i Q msg known, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some (_, coins) =>
      if i ∈ E.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q then pure (none, s) else do
      let mu ← hashing (G.C.digest pk msg)
      if G.records && s.votes.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu then pure (none, s) else
      let masks ← mapList (fun j => pairMask E lbl ⟨sid, Q, mu⟩ (G.pair i j)) (E.peers Q i)
      pure (some (G.round1 coins[i] i Q mu (known :: masks)), { s with votes := ⟨⟨sid, Q, mu⟩, i, msg⟩ :: s.votes })
  | .round2 sid i msg a m, s =>
    match s.sessions.lookup sid with
    | none => pure (.refused, s)
    | some (pre, coins) =>
      if i ∈ E.corrupt ∨ i ∉ sid.signers then pure (.refused, s) else do
      let mu ← hashing (G.C.digest pk msg)
      if m ≠ G.mac coins[i] a mu then pure (.badMac, s) else
      let found ← hashing (G.C.challenge pre.pub.ch2 a mu)
      pure (found.elim .noCounter fun c => .pads c ((E.code sid).release c.1 coins[i].pad), s)

/-- Generate and share a key, and run the forger. The last component is what `singleUse` and `timesSigned` read. -/
def play (A : Forger G) : Prog (PrfSig G) (PK G.C.P × (Bits × List Bits) × G.State) := do
  let (k, pk) ← G.C.keyGen
  let lbl ← hashing (G.C.label pk)
  let share ← G.deal ⟨k⟩
  let (out, s) ← (A pk (E.leak share)).simulate (oracles E k pk lbl share) {}
  pure (pk, out, { corrupt := E.corrupt, sessions := s.sessions, votes := s.votes, signed := s.signed })

/-- The experiment, which uses the honest parties' PRF keys only by name. It is also the distinguisher for the PRF.
It names at most `n` keys for each seed label and `n (n - 1) / 2` for each pair label (by inspection; `Resources` counts calls). -/
def experiment (strong : Bool) (A : Forger G) : Prog (PrfSig G) Bool := do
  let (pk, (msg, σs), s) ← play E A
  let oks ← hashing (mapList (G.C.verifyBits' pk msg) σs)
  pure (G.wins (G.singleUse s) strong s msg σs oks)

def game (F : Prf G) (strong : Bool) (A : Forger G) : Prog G.C.O Bool := withPrf F (experiment E strong A)

def Call.isRO (t : Tag) : Call G → Bool | .ro q => q.tag = t | _ => false
def Call.isSign : Call G → Bool | .sign .. => true | _ => false
def Call.isCheck : Call G → Bool | .check .. => true | _ => false
def Call.isPresign : Call G → Bool | .presign .. => true | _ => false
def Call.isRound1 : Call G → Bool | .round1 .. => true | _ => false
def Call.isRound2 : Call G → Bool | .round2 .. => true | _ => false

/-- Bounds on the number of calls to each oracle, refused ones included. -/
structure Budget where
  hash : Tag → Nat
  sign : Nat
  check : Nat
  presign : Nat
  round1 : Nat
  round2 : Nat

def Bounded (A : Forger G) (q : Budget) : Prop := ∀ pk shares, let B := A pk shares
  (∀ t, B.AtMost (Call.isRO t) (q.hash t)) ∧ B.AtMost Call.isSign q.sign ∧ B.AtMost Call.isCheck q.check ∧
    B.AtMost Call.isPresign q.presign ∧ B.AtMost Call.isRound1 q.round1 ∧ B.AtMost Call.isRound2 q.round2

end Faest.Static
