import Potluck.Spec.PreGame
/-!
# The threshold protocol (`fig:protocol` of the paper) and its unforgeability game

Key generation and the presigning box are ideal. The adversary is the coordinator and the network: it
starts sessions, chooses their signers and every input of the corrupt ones, sees everything the box opens,
and hands each honest signer whatever it likes, in any order. (To abort a session for a signer, it never calls
that signer.) It corrupts parties adaptively, and nothing is erased. The PRF, which signers only evaluate
locally, is a random oracle of its own; the hash functions of FAEST′ are left open.

To keep sizes fixed, the ticket has an entry for every party, signer or not. This only shows the adversary more.
-/
namespace Faest
open Prog hiding pure bind

namespace GF
variable {m : Nat}
/-- `a ^ (2^m - 2)`, the inverse of a non-zero element. -/
def inverse (a : GF m) : GF m := Nat.repeat (fun x => (x * a) * (x * a)) (m - 1) 1
def sumOver {k : Nat} (f : Fin k → GF m) : GF m := (List.finRange k).foldr (fun i acc => f i + acc) 0
def prodOver {k : Nat} (f : Fin k → GF m) : GF m := (List.finRange k).foldr (fun i acc => f i * acc) 1
def random {S : Sig} : Prog S (GF m) := (bits m).bind fun x => .pure ⟨x⟩
end GF
open GF (sumOver prodOver)

/-- `t` of `n` parties sign, and at most `f` are corrupt. -/
structure Group where
  C : Ctx
  n : Nat
  t : Nat
  f : Nat
  /-- whether each signer refuses a second digest in Round 1, which is one policy that a caller may add -/
  records : Bool

namespace Group
variable (G : Group) {S : Sig}

abbrev K := G.C.K
abbrev Party := Fin G.n
abbrev Slot := Fin G.t
/-- A set of parties. -/
abbrev Quorum := Vector Bool G.n
abbrev Seed := BitVec (2 * G.C.P.lam)
/-- The value of a ticket: `a`, and the MAC for party `i` at index `7 + i`. -/
abbrev Word := Vector G.K (7 + G.n)
/-- An affine function of `μ`: its value at 0, then the MACs' coefficients of `μ₀`, then those of `μ₁`. -/
abbrev Ticket := Vector G.K (7 + G.n + G.n + G.n)
/-- One entry for each tree node `α ≥ 1`, at index `α - 1`. -/
abbrev Nodes := Vector G.K (2 * G.C.P.L - 2)
/-- `(k, ξ, θ)`, or a share of it. -/
abbrev Triple := Vector G.K 3

structure Sid (G : Group) where
  name : Bits
  /-- the members of the committee that input their key shares; they need not be signers -/
  first : Vector G.Party G.t
  signers : List G.Party
  deriving DecidableEq

def Sid.wellFormed {G : Group} (sid : Sid G) : Bool := sid.first.toList.Nodup ∧ sid.signers.Nodup ∧ G.t ≤ sid.signers.length

def members (Q : G.Quorum) : List G.Party := (List.finRange G.n).filter (Q[·])

/-! ## Keys -/

def point (i : G.Party) : G.K := ⟨BitVec.ofNat _ (i.val + 1)⟩

/-- Party `i`'s Shamir share of each entry of `x`. The other `t - 1` coefficients are `r`. -/
def shareOf {m : Nat} (x : Vector G.K m) (r : Vector (Vector G.K m) (G.t - 1)) (i : G.Party) : Vector G.K m :=
  Vector.ofFn fun c => x[c] + sumOver fun d : Fin (G.t - 1) => r[d][c] * G.point i ^ (d.val + 1)

/-- Shares of `k`, of a uniform `ξ` and of `θ = ξ³ + ξ k`. -/
def deal (k : G.K) : Prog S (G.Party → G.Triple) := do
  let ξ ← GF.random
  let r ← vec (vec GF.random 3) (G.t - 1)
  pure (G.shareOf #v[k, ξ, ξ ^ 3 + ξ * k] r)

/-- The Lagrange coefficient at 0 of party `i` among the distinct parties `l`. -/
def weight (l : List G.Party) (i : G.Party) : G.K :=
  prodOver fun j : G.Party => if j ∈ l ∧ j ≠ i then G.point j * (G.point j + G.point i).inverse else 1

def interpolate (first : Vector G.Party G.t) (shares : G.Slot → G.Triple) : G.Triple :=
  Vector.ofFn fun c => sumOver fun p : G.Slot => G.weight first.toList first[p] * (shares p)[c]

abbrev PairKeys := Vector (Vector G.Seed G.n) G.n
/-- The set `{i, j}`. -/
def pair (i j : G.Party) : G.Party × G.Party := if i ≤ j then (i, j) else (j, i)
def pairKey (keys : G.PairKeys) (i j : G.Party) : G.Seed := keys[(G.pair i j).1][(G.pair i j).2]

/-! ## Presigning -/

/-- What a signer's seed expands to (step P1). -/
structure Coins (G : Group) where
  s : G.Ticket
  δ : Vector G.K 9
  β : G.K
  pad : G.Nodes

def randomCoins : Prog S (Coins G) := do
  pure ⟨← vec GF.random _, ← vec GF.random _, ← GF.random, ← vec GF.random _⟩

/-- `β + ⟨δ, (a, μ)⟩` -/
def mac (c : Coins G) (a : Vector G.K 7) (mu : G.C.Mu) : G.K :=
  c.β + (sumOver fun j : Fin 7 => c.δ[j] * a[j]) + c.δ[7] * G.C.mu0 mu + c.δ[8] * G.C.mu1 mu

def ticket (a : Vector G.K 7) (coins : Vector (Coins G) G.n) : G.Ticket :=
  a ++ coins.map (G.mac · a 0) ++ coins.map (·.δ[7]) ++ coins.map (·.δ[8])

def nodesOf (p : G.C.Presig) : G.Nodes := Vector.ofFn fun j => ⟨p.keys.getD (j + 1) 0⟩

def plus {m : Nat} (x y : Vector G.K m) : Vector G.K m := Vector.zipWith (· + ·) x y

/-- What the box opens in steps P3 and P4. The lists have one entry for each signer. -/
structure Blob (G : Group) where
  pub : G.C.Pub
  s : List G.Ticket
  k : List G.Nodes

def blob (sid : Sid G) (p : G.C.Presig) (coins : Vector (Coins G) G.n)
    (rs : Vector G.Ticket (G.t - 1)) (rk : Vector G.Nodes (G.t - 1)) : Blob G :=
  { pub := p.pub
    s := sid.signers.map fun i => G.plus (G.shareOf (G.ticket p.a coins) rs i) coins[i].s
    k := sid.signers.map fun i => G.plus (G.shareOf (G.nodesOf p) rk i) coins[i].pad }

/-! ## Signing -/

def eval (s : G.Ticket) (mu : G.C.Mu) : G.Word :=
  Vector.ofFn fun j => s[j.val] +
    if j.val < 7 then 0 else G.C.mu0 mu * s[j.val + G.n] + G.C.mu1 mu * s[j.val + G.n + G.n]

/-- `masks` has one PRF value for each other member of `Q`. -/
def round1 (c : Coins G) (i : G.Party) (Q : G.Quorum) (mu : G.C.Mu) (masks : List G.Word) : G.Word :=
  masks.foldr G.plus ((G.eval c.s mu).map (G.weight (G.members Q) i * ·))

/-- The entries of the nodes that `ch3` reveals. -/
def select (v : G.Nodes) (ch3 : G.C.Key) : List G.K :=
  (G.C.revealed (ch3.setWidth _)).map fun α => v.getD (α - 1) 0

/-- In the games the pads come with the challenge and the counter that the signer found, which `fig:protocol` does not send.
The signature contains both. So the adversary sees more, and it need not search for the counters of its signatures. -/
inductive Reply (G : Group) where
  | refused
  | badMac
  | noCounter
  | pads (found : G.C.Key × BitVec 32) (l : List G.K)

def round2 (c : Coins G) (ch2 : G.C.Ch2) (mu : G.C.Mu) (a : Vector G.K 7) (m : G.K) : Prog G.C.O (Reply G) :=
  if m ≠ G.mac c a mu then pure .badMac else do
  match ← G.C.challenge ch2 a mu with
  | none => pure .noCounter
  | some (ch3, ctr) => pure (.pads (ch3, ctr) (G.select c.pad ch3))

/-! ## The PRF, as a random oracle. One query returns the whole output. -/

structure Request (G : Group) where
  sid : Sid G
  Q : G.Quorum
  mu : G.C.Mu
  deriving DecidableEq

abbrev Table := List ((Sid G × G.Party × G.Seed) × Coins G)
abbrev MaskTable := List ((Request G × (G.Party × G.Party) × G.Seed) × G.Word)

/-- Lazy sampling. -/
def lazily {α β : Type} [BEq α] (draw : Prog S β) (x : α) (tb : List (α × β)) : Prog S (β × List (α × β)) :=
  match tb.lookup x with
  | some b => pure (b, tb)
  | none => do
    let b ← draw
    pure (b, (x, b) :: tb)

/-- Step P1 for the listed (honest) signers: overwrite their entries of `coins` by the expansions of their seeds. -/
def expandAll (sid : Sid G) (κ : Vector G.Seed G.n) :
    List G.Party → Vector (Coins G) G.n → G.Table → Prog S (Vector (Coins G) G.n × G.Table)
  | [], coins, tb => pure (coins, tb)
  | i :: is, coins, tb => do
    let (c, tb) ← lazily G.randomCoins (sid, i, κ[i]) tb
    expandAll sid κ is (coins.set i c) tb

/-- The masks that signer `i` shares with the listed parties. -/
def masksOf (keys : G.PairKeys) (r : Request G) (i : G.Party) :
    List G.Party → G.MaskTable → Prog S (List G.Word × G.MaskTable)
  | [], tb => pure ([], tb)
  | j :: js, tb => do
    let (w, tb) ← lazily (vec GF.random _) (r, G.pair i j, G.pairKey keys i j) tb
    let (ws, tb) ← masksOf keys r i js tb
    pure (w :: ws, tb)

/-! ## The adversary's oracles -/

inductive Call (G : Group) where
  /-- the hash functions of FAEST′ -/
  | ro (q : Query)
  /-- the PRF under a seed, and under a pair's key -/
  | expand (sid : Sid G) (i : G.Party) (κ : G.Seed)
  | mask (r : Request G) (ij : G.Party × G.Party) (key : G.Seed)
  /-- ordinary signing, by someone who imported the key and kept it -/
  | sign (msg : Bits) (rho : G.C.Key)
  | corrupt (i : G.Party)
  /-- `shares` and `coins` are the inputs of the corrupt parties; entries that an honest party supplies are ignored -/
  | presign (sid : Sid G) (shares : Vector G.Triple G.t) (coins : Vector (Coins G) G.n)
  | round1 (sid : Sid G) (i : G.Party) (Q : G.Quorum) (msg : Bits)
  | round2 (sid : Sid G) (i : G.Party) (msg : Bits) (a : Vector G.K 7) (m : G.K)

inductive Outcome (G : Group) where
  | refused
  /-- step P2 opened this non-zero value -/
  | badKey (v : G.K)
  | ok (b : Blob G)

/-- Every secret that a party has ever held. -/
structure Secrets (G : Group) where
  share : G.Triple
  pairKeys : Vector G.Seed G.n
  seeds : List ((Sid G × G.Party) × G.Seed)

abbrev Api : Sig := ⟨Call G, fun
  | .ro .. => G.C.Ans
  | .expand .. => Coins G
  | .mask .. => G.Word
  | .sign .. => Option (Signature G.C.P)
  | .corrupt .. => Option (Secrets G)
  | .presign .. => Outcome G
  | .round1 .. => Option G.Word
  | .round2 .. => Reply G⟩

/-- An honest signer answered Round 1. -/
structure Vote (G : Group) where
  req : Request G
  party : G.Party
  msg : Bits

structure State (G : Group) where
  corrupt : List G.Party := []
  table : G.Table := []
  maskTable : G.MaskTable := []
  /-- every session identifier that was accepted -/
  seen : List (Sid G) := []
  /-- every seed that an honest signer drew -/
  seeds : List ((Sid G × G.Party) × G.Seed) := []
  /-- the sessions that passed step P2 -/
  sessions : List (Sid G × G.C.Presig × Vector (Coins G) G.n) := []
  votes : List (Vote G) := []
  /-- ordinary signatures -/
  signed : G.C.Signed := []

def isQuorum (sid : Sid G) (Q : G.Quorum) : Bool := G.t ≤ (G.members Q).length && (G.members Q).all (· ∈ sid.signers)

def oracles (k : G.C.Key) (pk : PK G.C.P) (share : G.Party → G.Triple) (keys : G.PairKeys) :
    (q : Call G) → State G → Prog G.C.O (G.Api.R q × State G)
  | .ro q, s => do pure (← ask (S := G.C.O) q, s)
  | .expand sid i κ, s => do
    let (c, tb) ← lazily G.randomCoins (sid, i, κ) s.table
    pure (c, { s with table := tb })
  | .mask r ij key, s => do
    let (w, tb) ← lazily (vec GF.random _) (r, ij, key) s.maskTable
    pure (w, { s with maskTable := tb })
  | .sign msg rho, s => do
    let σ ← G.C.sign' k pk msg rho
    pure (σ, { s with signed := (msg, σ) :: s.signed })
  | .corrupt i, s =>
    if i ∈ s.corrupt ∨ G.f ≤ s.corrupt.length then pure (none, s) else
    pure (some ⟨share i, Vector.ofFn (G.pairKey keys i), s.seeds.filter fun e => e.1.2 = i⟩,
      { s with corrupt := i :: s.corrupt })
  | .presign sid shares coins, s =>
    if sid ∈ s.seen ∨ ¬ sid.wellFormed then pure (.refused, s) else do
    -- P1
    let hon := sid.signers.filter (· ∉ s.corrupt)
    let κ ← vec (bits _) G.n
    let (coins, tb) ← G.expandAll sid κ hon coins s.table
    let s := { s with table := tb, seen := sid :: s.seen, seeds := hon.map (fun i => ((sid, i), κ[i])) ++ s.seeds }
    -- P2
    let x := G.interpolate sid.first fun p => if sid.first[p] ∈ s.corrupt then shares[p] else share sid.first[p]
    let ω ← GF.random
    let v := ω * (x[2] + x[1] ^ 3 + x[1] * x[0])
    if v ≠ 0 then pure (.badKey v, s) else
    -- P3 and P4, with the interpolated key
    let pre ← G.C.freshPresig x[0].val pk
    let rs ← vec (vec GF.random _) _
    let rk ← vec (vec GF.random _) _
    pure (.ok (G.blob sid pre coins rs rk), { s with sessions := (sid, pre, coins) :: s.sessions })
  | .round1 sid i Q msg, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some (_, coins) =>
      if i ∈ s.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q then pure (none, s) else do
      let mu ← G.C.digest pk msg
      if G.records && s.votes.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu then pure (none, s) else
      let (masks, tb) ← G.masksOf keys ⟨sid, Q, mu⟩ i ((G.members Q).filter (· ≠ i)) s.maskTable
      pure (some (G.round1 coins[i] i Q mu masks), { s with maskTable := tb, votes := ⟨⟨sid, Q, mu⟩, i, msg⟩ :: s.votes })
  | .round2 sid i msg a m, s =>
    match s.sessions.lookup sid with
    | none => pure (.refused, s)
    | some (pre, coins) =>
      if i ∈ s.corrupt ∨ i ∉ sid.signers then pure (.refused, s) else do
      let mu ← G.C.digest pk msg
      pure (← G.round2 coins[i] pre.pub.ch2 mu a m, s)

/-! ## The game -/

/-- A forger outputs a message and a list of signatures, all as bit strings. -/
abbrev Forger := PK G.C.P → Prog G.Api (Bits × List Bits)

/-- Generate and share a key, and run the forger. -/
def play (A : G.Forger) : Prog G.C.O (PK G.C.P × (Bits × List Bits) × State G) := do
  let (k, pk) ← G.C.keyGen
  let share ← G.deal ⟨k⟩
  let keys ← vec (vec (bits _) _) _
  pure (pk, ← (A pk).simulate (G.oracles k pk share keys) {})

/-- The requests among `votes` that every honest member of their quorum has answered. -/
def complete (corrupt : List G.Party) (votes : List (Vote G)) : List (Request G) :=
  (votes.map (·.req)).filter fun r =>
    (G.members r.Q).all fun i => i ∈ corrupt || votes.any fun v => v.req = r ∧ v.party = i

/-- The requirement on the caller: all complete requests of a session have one digest. -/
def singleUse (s : State G) : Bool :=
  ∀ r ∈ G.complete s.corrupt s.votes, ∀ r' ∈ G.complete s.corrupt s.votes, r.sid = r'.sid → r.mu = r'.mu

/-- `N(msg)`: the sessions in which the answers for `msg` complete a request, and the ordinary signatures on it. -/
def timesSigned (s : State G) (msg : Bits) : Nat :=
  s.sessions.countP (fun e => (G.complete s.corrupt (s.votes.filter (·.msg = msg))).any (·.sid = e.1))
    + s.signed.countP (·.1 = msg)

/-- The winning condition of every threshold game: `use` holds, and there are more than `N(msg)` distinct signatures,
all valid by `oks`. Unless `strong`, `N(msg)` must be zero. -/
abbrev wins (use strong : Bool) (s : State G) (msg : Bits) (σs : List Bits) (oks : List Bool) : Bool :=
  let N := G.timesSigned s msg
  use && oks.all id && decide σs.Nodup && decide (N < σs.length) && (strong || N == 0)

/-- The forger must respect single use. -/
def game (strong : Bool) (A : G.Forger) : Prog G.C.O Bool := do
  let (pk, (msg, σs), s) ← G.play A
  let oks ← mapList (G.C.verifyBits' pk msg) σs
  pure (G.wins (G.singleUse s) strong s msg σs oks)

def Call.isRO {G : Group} (t : Tag) : Call G → Bool | .ro q => q.tag = t | _ => false
def Call.isPrf {G : Group} : Call G → Bool | .expand .. | .mask .. => true | _ => false
def Call.isSign {G : Group} : Call G → Bool | .sign .. => true | _ => false
def Call.isPresign {G : Group} : Call G → Bool | .presign .. => true | _ => false
def Call.isRound1 {G : Group} : Call G → Bool | .round1 .. => true | _ => false
def Call.isRound2 {G : Group} : Call G → Bool | .round2 .. => true | _ => false

/-- Bounds on the number of calls to each oracle, refused ones included. -/
structure Budget where
  hash : Tag → Nat
  prf : Nat
  sign : Nat
  presign : Nat
  round1 : Nat
  round2 : Nat

def Bounded (A : G.Forger) (q : Budget) : Prop :=
  ∀ pk, (∀ t, (A pk).AtMost (Call.isRO t) (q.hash t)) ∧ (A pk).AtMost Call.isPrf q.prf ∧
    (A pk).AtMost Call.isSign q.sign ∧ (A pk).AtMost Call.isPresign q.presign ∧
    (A pk).AtMost Call.isRound1 q.round1 ∧ (A pk).AtMost Call.isRound2 q.round2

end Group
end Faest
