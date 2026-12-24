import Potluck.Spec.StaticGame
import Potluck.Spec.ThresholdReduction
/-!
# The reductions for static corruptions

The simulator does not rewind and programs nothing. Its outer layer shares zeros and answers Round 1 with random
words, until a request is complete. Its inner layer then makes the ticket from `fin`. A reader need only check that
these programs are efficient, if the code is. Lists stand for dictionaries. To serve any code, the simulator expands the
tree of every signature, as a verifier does.
-/
namespace Faest.Static
open Prog hiding pure bind
open Group (Sid Coins Request lazily)
variable {G : Group} {α : Type} (E : Setup G)

/-- The challenge, the counter and the visible nodes, if a counter works. -/
abbrev Shown (G : Group) := Option ((G.C.Key × BitVec 32) × G.Nodes)

/-- The interface between the layers. -/
inductive TicketQ (G : Group) where
  | ro (q : Query)
  | sign (msg : Bits) (rho : G.C.Key)
  | presign (sid : Sid G) (given : Vector (Coins G) G.n)
  /-- the ticket at the digest `mu` of `msg` -/
  | ticket (sid : Sid G) (msg : Bits) (mu : G.C.Mu)
  /-- `none` unless `m` is the honest signer `i`'s MAC on `(a, μ)` -/
  | redeem (sid : Sid G) (i : G.Party) (mu : G.C.Mu) (a : Vector G.K 7) (m : G.K)

abbrev TicketApi (G : Group) : Sig := ⟨TicketQ G, fun
  | .ro .. => G.C.Ans
  | .sign .. => Option (Signature G.C.P)
  | .presign .. => Option G.C.Pub
  | .ticket .. => G.Word
  | .redeem .. => Option (Shown G)⟩

/-- The entries of `fresh` for the honest signers, and those of `given` for everybody else. -/
def Setup.merge (sid : Sid G) (fresh given : Vector α G.n) : Vector α G.n :=
  Vector.ofFn fun i => if i ∈ sid.signers ∧ i ∉ E.corrupt then fresh[i] else given[i]

structure Outer (G : Group) where
  passed : List Bool := []
  sessions : List (Sid G × Vector (Coins G) G.n) := []
  votes : List G.Vote := []
  /-- for each request, additive shares of the ticket among the honest members of its quorum -/
  parts : List ((Request G × G.Party) × G.Word) := []

def newPart (parts : List ((Request G × G.Party) × G.Word)) (r : Request G) (i : G.Party) (msg : Bits) :
    Prog (TicketApi G) G.Word :=
  if (E.peers r.Q i).all fun j => (parts.lookup (r, j)).isSome then
    .query (.ticket r.sid msg r.mu) fun w =>
      pure (((E.peers r.Q i).map fun j => (parts.lookup (r, j)).getD G.zeros).foldr G.plus w)
  else vec GF.random _

/-- `share` is a sharing of a dummy key. -/
def outer (pk : PK G.C.P) (share : G.Party → G.Triple) : (q : Call G) → Outer G → Prog (TicketApi G) ((Api G).R q × Outer G)
  | .ro q, s => .query (.ro q) fun r => pure (r, s)
  | .sign msg rho, s => .query (.sign msg rho) fun r => pure (r, s)
  | .check first shares, s =>
    if ¬ first.toList.Nodup then pure (none, s)
    else if G.sharesOk share ⟨[], first, []⟩ E.corrupt shares then pure (some 0, { s with passed := s.passed ++ [true] })
    else do pure (some (← GF.random), { s with passed := s.passed ++ [false] })
  | .presign b sid given, s =>
    if (s.sessions.lookup sid).isSome ∨ ¬ sid.wellFormed then pure (.refused, s)
    else if ¬ s.passed.getD b false then do pure (.aborted (← bits 128), s)
    else .query (.presign sid given) fun
      | none => pure (.refused, s)
      | some pub => do
        let coins := E.merge sid (← vec G.randomCoins G.n) given
        let sHat ← maskedShares sid G.zeros (coins[·].s)
        let kHat ← maskedShares sid G.zeros (coins[·].pad)
        pure (.ok ⟨pub, sHat, kHat⟩ (← vec GF.random 7), { s with sessions := (sid, coins) :: s.sessions })
  | .round1 sid i Q msg known, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some coins =>
      if i ∈ E.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q then pure (none, s) else do
      let mu ← (G.C.digest pk msg).lift fun q => ask (S := TicketApi G) (.ro q)
      if G.records && s.votes.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu then pure (none, s) else
      let w ← lazily (newPart E s.parts ⟨sid, Q, mu⟩ i msg) (⟨sid, Q, mu⟩, i) s.parts
      pure (some (G.round1 coins[i] i Q mu [known, w.1]), { s with parts := w.2, votes := ⟨⟨sid, Q, mu⟩, i, msg⟩ :: s.votes })
  | .round2 sid i msg a m, s =>
    match s.sessions.lookup sid with
    | none => pure (.refused, s)
    | some coins =>
      if i ∈ E.corrupt ∨ i ∉ sid.signers then pure (.refused, s) else do
      let mu ← (G.C.digest pk msg).lift fun q => ask (S := TicketApi G) (.ro q)
      .query (.redeem sid i mu a m) fun
        | none => pure (.badMac, s)
        | some none => pure (.noCounter, s)
        | some (some (found, nodes)) =>
          pure (.pads found ((E.code sid).release found.1
            (G.addMul coins[i].pad (G.vanishing E.corrupt i) ((E.code sid).encode nodes))), s)

/-- Expand the nodes of a signature, as the verifier does. -/
def shownBy (G : Group) (iv : BitVec 128) (σ : Signature G.C.P) : (G.C.Key × BitVec 32) × G.Nodes :=
  let keys := G.C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList
  ((σ.ch3, σ.ctr), visible G σ.ch3 (Vector.ofFn fun j => ⟨keys.getD (j + 1) 0⟩))

structure Issued (G : Group) where
  mu : G.C.Mu
  a : Vector G.K 7
  macs : Vector G.K G.n
  shown : Shown G

structure Inner (G : Group) where
  /-- the number of each session's presignature, its IV, and the inputs of the corrupt parties -/
  sessions : List (Sid G × Nat × BitVec 128 × Vector (Coins G) G.n) := []
  issued : List (Sid G × Issued G) := []

def inner (pk : PK G.C.P) : (q : TicketQ G) → Inner G → Prog G.C.PreSig ((TicketApi G).R q × Inner G)
  | .ro q, s => .query (.ro q) fun r => pure (r, s)
  | .sign msg rho, s => .query (.sign msg rho) fun r => pure (r, s)
  | .presign sid given, s =>
    if (s.sessions.lookup sid).isSome then pure (none, s) else .query .pre fun (pub : G.C.Pub) => do
    let iv ← ((G.C.label pk).bind fun lbl => G.C.hash .H4 (G.C.zH4 pub.ivpre lbl) 128).lift fun q =>
      ask (S := G.C.PreSig) (.ro q)
    pure (some pub, { s with sessions := (sid, s.sessions.length, iv, given) :: s.sessions })
  | .ticket sid msg mu, s =>
    match s.issued.lookup sid, s.sessions.lookup sid with
    | some x, _ => pure (x.a ++ x.macs, s)
    | none, none => pure (G.zeros, s)
    | none, some (j, iv, given) => .query (.fin j msg) fun
      | none => pure (G.zeros, s)
      | some (a, σ) => do
        let macs := E.merge sid (← vec GF.random G.n) (given.map (G.mac · a mu))
        pure (a ++ macs, { s with issued := (sid, ⟨mu, a, macs, σ.map (shownBy G iv)⟩) :: s.issued })
  | .redeem sid i mu a m, s =>
    pure ((s.issued.lookup sid).bind fun x =>
      if (i ∈ sid.signers ∧ i ∉ E.corrupt) ∧ mu = x.mu ∧ a = x.a ∧ m = x.macs[i] then some x.shown else none, s)

/-- Run the forger against the simulator, and output the first of its signatures that the single signer did not issue. -/
def reduction (A : Forger G) : G.C.PreForger := fun pk => do
  let share ← G.deal 0
  let (r, l) ← (((A pk (E.leak share)).simulate (outer E pk share) {}).simulate (inner E pk) {}).simulate G.recordIssued []
  pure (r.1.1.1, (r.1.1.2.find? (G.C.isFresh true l r.1.1.1)).getD [])

/-- Play the game with a key of one's own and random functions for the PRF, and look for a message on which a signer
answered Round 1 and which has the same digest as the forged message. -/
def collisionFinder (A : Forger G) : Prog G.C.O (Bits × Bits) := do
  let (pk, (msg, _), s) ← withRandom (play E A)
  let mu ← G.C.digest pk msg
  let other := s.votes.find? fun v => v.msg ≠ msg ∧ v.req.mu = mu
  pure (G.C.z0 pk msg, G.C.z0 pk ((other.map (·.msg)).getD msg))

end Faest.Static
