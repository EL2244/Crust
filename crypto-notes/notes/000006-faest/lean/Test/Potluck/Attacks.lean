import Test.Potluck.Common
import Potluck.Spec.ThresholdStatement
import Potluck.Spec.Deployment
import Potluck.Spec.Sanity
/-!
Explicit attackers, run in the game of `Potluck/Spec/Protocol.lean` with FAEST-EM-128f and SHAKE, for 2 of 3
signers and at most one corruption (party 0). The same file is compiled against the real game and against the
mutated one (build.py). Messages and sessions are numbered.
usage: attacks NAME (wins|loses) SEED … | attacks reduction NAME
-/
open Faest Test
open Prog hiding pure bind

structure Setting where
  C : Ctx
  records : Bool
  f : Nat := 1
abbrev Setting.G (X : Setting) : Group := ⟨X.C, 3, 2, X.f, X.records⟩
variable (X : Setting)

/-- An attacker gives up, with a reason, when an oracle refuses. -/
abbrev M := ExceptT String (Prog X.G.Api)
def call (q : X.G.Call) : M X (X.G.Api.R q) := ExceptT.lift (ask (S := X.G.Api) q)
def ro {α} (p : Prog X.C.O α) : M X α := ExceptT.lift (p.lift fun q => ask (S := X.G.Api) (.ro q))
def message (i : Nat) : Bits := toBits (BitVec.ofNat 32 i)
def sidOf (i : Nat) : X.G.Sid := ⟨message i, #v[0, 2], [0, 1, 2]⟩
def quorum (l : List (Fin 3)) : Vector Bool 3 := Vector.ofFn (l.contains ·)
def zeros : X.G.Coins := ⟨default, default, 0, default⟩
def scale (c : X.C.K) (w : X.G.Word) : X.G.Word := w.map (c * ·)
def total (l : List X.G.Word) : X.G.Word := l.foldr X.G.plus default

/-- What the attacker knows of a session. -/
structure Session where
  pk : PK X.C.P
  sid : X.G.Sid
  b : X.G.Blob
  /-- party 0's secrets, if it is corrupt, and its coins -/
  own : Option X.G.Secrets
  coins : X.G.Coins

def corrupt : M X X.G.Secrets := do
  let some secrets ← call X (.corrupt 0) | throw "corruption refused"
  pure secrets

def presign (pk : PK X.C.P) (i : Nat) (own : Option X.G.Secrets := none) (coins := zeros X) : M X (Session X) := do
  let .ok b ← call X (.presign (sidOf X i) (.replicate _ ((own.map (·.share)).getD default)) (.replicate _ coins))
    | throw "key check failed"
  pure ⟨pk, sidOf X i, b, own, coins⟩

namespace Session
variable {X} (s : Session X)

def mu (m : Nat) : M X X.C.Mu := ro X (X.C.digest s.pk (message m))

/-- The mask of the corrupt party with party `j`. -/
def mask (Q : List (Fin 3)) (m : Nat) (j : Fin 3) : M X X.G.Word := do
  let some own := s.own | throw "not corrupt"
  call X (.mask ⟨s.sid, quorum Q, ← s.mu m⟩ (X.G.pair 0 j) own.pairKeys[j])

/-- Party `i`'s public share of the ticket, at the digest of `m`. -/
def hat (m : Nat) (i : Fin 3) : M X X.G.Word := do pure (X.G.eval (s.b.s.getD i default) (← s.mu m))

/-- Round 1 of party `i`, as the coordinator's summand `y_i + l_i ŝ_i(μ)`. -/
def vote (Q : List (Fin 3)) (m : Nat) (i : Fin 3) : M X X.G.Word := do
  let y : Option X.G.Word ← if i = 0 ∧ s.own.isSome then do
      pure (some (X.G.round1 s.coins 0 (quorum Q) (← s.mu m) (← (Q.erase 0).mapM (s.mask Q m))))
    else call X (.round1 s.sid i (quorum Q) (message m))
  let some y := y | throw "round 1 refused"
  pure (X.G.plus y (scale X (X.G.weight Q i) (← s.hat m i)))

def ticket (Q : List (Fin 3)) (m : Nat) : M X X.G.Word := total X <$> Q.mapM (s.vote Q m)

/-- The ticket from party 1's share of it and that of the corrupt party, whose coins are zero. -/
def fromShare (m : Nat) (share : X.G.Word) : M X X.G.Word := do
  pure (X.G.plus (scale X (X.G.weight [0, 1] 0) (← s.hat m 0)) (scale X (X.G.weight [0, 1] 1) share))

/-- Round 2 with the parties `R` and the ticket `w`. -/
def finish (R : List (Fin 3)) (m : Nat) (w : X.G.Word) : M X (Signature X.C.P) := do
  let a : Vector X.C.K 7 := Vector.ofFn fun j => w.getD j 0
  let some (ch3, ctr) ← ro X (X.C.challenge s.b.pub.ch2 a (← s.mu m)) | throw "no counter"
  let nodes ← R.foldlM (init := X.G.select default ch3) fun sum i => do
    let reply : X.G.Reply ← if i = 0 ∧ s.own.isSome then pure (.pads (ch3, ctr) (X.G.select s.coins.pad ch3))
      else call X (.round2 s.sid i (message m) a (w.getD (7 + i.val) 0))
    match reply with
    | .pads _ l =>
      let c := X.G.weight R i
      pure (sum.zipWith (· + c * ·) (l.zipWith (· + ·) (X.G.select (s.b.k.getD i default) ch3)))
    | .badMac => throw "MAC check failed"
    | _ => throw "round 2 refused"
  pure (X.C.assemble s.b.pub a (← s.mu m) ch3 ctr (nodes.map (·.val)))

def sign (Q : List (Fin 3)) (m : Nat) : M X (Signature X.C.P) := s.ticket Q m >>= s.finish Q m

def iv : M X (BitVec 128) := ro X do X.C.hash .H4 (X.C.zH4 s.b.pub.ivpre (← X.C.label s.pk)) 128

end Session

abbrev Attacker := PK X.C.P → M X (Nat × List Bits)

def signWith (k : X.C.Key) (pk : PK X.C.P) (m : Nat) (rho : X.C.Key := 0) : M X Bits := do
  let some σ ← ro X (X.C.sign' k pk (message m) rho) | throw "no counter"
  pure σ.toBits

/-! ## Attacks on weakened protocols -/

/-- Moves a signature to another message by redoing C3. -/
def transplant : Attacker X := fun pk => do
  let s ← presign X pk 0
  let σ ← s.sign [0, 2] 0
  pure (1, [{ σ with a := X.C.addMu (← s.mu 1) (X.C.addMu (← s.mu 0) σ.a) }.toBits])

/-- Computes the key from two openings of one tree, and signs message 2. -/
def fromTwoOpenings (s : Session X) (σ τ : Signature X.C.P) : M X (Nat × List Bits) := do
  let iv ← s.iv
  let streams (σ : Signature X.C.P) :=
    (X.C.streams iv ((X.C.leaves 0 iv (X.C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList)).take 1)).flatten
  let j := X.C.idx (σ.ch3.setWidth _) 0
  let u := ((streams σ).set j ((streams τ).getD j 0)).foldl (· ^^^ ·) 0
  pure (2, [← signWith X (σ.d.setWidth _ ^^^ u.setWidth _) s.pk 2])

/-- Completes one session twice, with each honest signer answering once. -/
def reuse : Attacker X := fun pk => do
  let s ← presign X pk 0 (← corrupt X)
  let σ ← s.sign [0, 1] 0
  let τ ← s.sign [0, 2] 1
  fromTwoOpenings X s σ τ

/-- Completes one request, and asks for Round 2 a second time with another `a₀`. -/
def otherA : Attacker X := fun pk => do
  let s ← presign X pk 0 (← corrupt X)
  let w ← s.ticket [0, 1] 0
  let σ ← s.finish [0, 1] 0 w
  let τ ← s.finish [0, 1] 0 (w.mapIdx fun j x => if j = 0 then x + 1 else x)
  fromTwoOpenings X s σ τ

/-- Reads `ξ`, then the key, from two failed key checks. -/
def readCheck : Attacker X := fun pk => do
  let share := (← corrupt X).share
  let e : X.C.K := (X.G.weight [0, 2] 0).inverse
  let fail (c : Fin 3) : M X X.C.K := do
    let .badKey v ← call X (.presign (sidOf X c) (.replicate _ (share.set c (share[c] + e))) (.replicate _ (zeros X)))
      | throw "passed"
    pure v
  let ξ ← fail 0
  let v ← fail 1
  pure (0, [← signWith X (v + ξ * ξ + ξ + 1).val pk 0])

/-- Uses the ticket of message 0 for message 1, at a signer whose record holds message 1. -/
def otherMessage : Attacker X := fun pk => do
  let s ← presign X pk 0 (← corrupt X)
  let w ← s.ticket [0, 1] 0
  discard (s.vote [1, 2] 1 2)
  pure (1, [(← s.finish [0, 2] 1 w).toBits])

/-- Reads party 1's share off its answer to a request that party 2 never answers. -/
def oneVote : Attacker X := fun pk => do
  let s ← presign X pk 0 (← corrupt X)
  let share := scale X (X.G.weight [1, 2] 1).inverse (← s.vote [1, 2] 0 1)
  pure (0, [(← s.finish [0, 1] 0 (← s.fromShare 0 share)).toBits])

/-- Cancels the mask between party 1's answers for two quorums, neither of which party 2 answers. -/
def twoQuorums : Attacker X := fun pk => do
  let s ← presign X pk 0 (← corrupt X)
  let sum := total X [← s.vote [1, 2] 0 1, ← s.vote [0, 1, 2] 0 1, ← s.mask [0, 1, 2] 0 1]
  let share := scale X (X.G.weight [1, 2] 1 + X.G.weight [0, 1, 2] 1).inverse sum
  pure (0, [(← s.finish [0, 1] 0 (← s.fromShare 0 share)).toBits])

/-- Learns a mask in a complete session and uses it in an incomplete one: two signatures for one consent. -/
def twoSessions : Attacker X := fun pk => do
  let own ← corrupt X
  let s ← presign X pk 0 own
  let s' ← presign X pk 1 own
  let share := scale X (X.G.weight [0, 1] 1).inverse (total X [← s.vote [0, 1] 0 1, ← s.mask [0, 1] 0 1])
  let diff := scale X (X.G.weight [1, 2] 1).inverse (total X [← s.vote [1, 2] 0 1, ← s'.vote [1, 2] 0 1])
  pure (0, [(← s.sign [0, 1] 0).toBits, (← s'.finish [0, 1] 0 (← s'.fromShare 0 (X.G.plus share diff))).toBits])

/-- Without records: extrapolates party 1's answers for three messages to a fourth, which it never sees. -/
def extrapolate : Attacker X := fun pk => do
  let s ← presign X pk 0
  let base ← s.mu 0
  let u := base ^^^ (← s.mu 1)
  let v := base ^^^ (← s.mu 2)
  let w := base ^^^ (← s.mu 3)
  let det (p q : X.C.Mu) := X.C.mu0 p * X.C.mu1 q + X.C.mu1 p * X.C.mu0 q
  let (α, β) := (det w v * (det u v).inverse, det u w * (det u v).inverse)
  let tk := total X [scale X (1 + α + β) (← s.vote [1, 2] 0 1), scale X α (← s.vote [1, 2] 1 1),
    scale X β (← s.vote [1, 2] 2 1), ← s.vote [1, 2] 3 2]
  pure (3, [(← s.finish [1, 2] 3 tk).toBits])

/-- Gives two honest signers different messages and outputs its guess of `a`. -/
def split : Attacker X := fun pk => do
  let s ← presign X pk 0
  pure (0, [bitsK ((total X [← s.vote [1, 2] 0 1, ← s.vote [1, 2] 1 2]).toList.take 7)])

/-- A set of `cols` (as a bit mask) whose XOR is `target`. -/
def solve (cols : List Nat) (target : Nat) : Option Nat :=
  let reduce (basis : List (Nat × Nat)) (v : Nat × Nat) :=
    basis.foldl (fun v b => if v.1 ^^^ b.1 < v.1 then (v.1 ^^^ b.1, v.2 ^^^ b.2) else v) v
  let r := reduce (cols.zipIdx.foldl (fun basis (c, i) => basis ++ [reduce basis (c, 2 ^ i)]) []) (target, 0)
  if r.1 = 0 then some r.2 else none

/-- A corrupt signer flips bit 0, then bit 1, of the key, in two sessions each. The defect in the verifier's
equation gives the values of the violated constraints: the product of the two low key bits (81st from the
end) and the 16 bytes of the last round. -/
def shiftKey : Attacker X := fun pk => do
  let own ← corrupt X
  let unknowns : List (Nat × X.C.K) := (80, 1) :: (List.range 128).map fun i => (i / 8, alpha8 _ ^ (i % 8))
  let out ← [0, 1].mapM fun bit => do
    let error : X.C.K := ⟨.ofNat _ (2 ^ bit)⟩ * (X.G.weight [0, 2] 0).inverse
    let eqs ← [2 * bit, 2 * bit + 1].mapM fun i => do
      let s ← presign X pk i (some { own with share := own.share.set 0 (own.share[0] + error) })
      let w ← s.ticket [0, 1] 0
      let σ ← s.finish [0, 1] 0 w
      let δ : X.C.Chal := σ.ch3.setWidth _
      let rc ← ro X (X.C.reconstruct (← s.iv) 0 δ σ.coms σ.nodes.toList σ.c σ.cmult)
      let a0 := X.C.owfVerify pk σ.d rc.Q rc.qbar s.b.pub.ch2 (X.C.delta δ) (Vector.ofFn fun j => w.getD (j + 1) 0)
      pure (s.b.pub.ch2, (a0 + w.getD 0 0) * (X.C.delta δ ^ 7).inverse)
    let join (f : X.C.Ch2 × X.C.K → X.C.K) := eqs.foldl (fun n e => n <<< 128 ||| (f e).val.toNat) 0
    let some x := solve (unknowns.map fun (c, v) => join fun e => X.C.zkHash e.1 (v :: List.replicate c 0) 0) (join (·.2))
      | throw "no solution"
    pure (bitsK ((List.range 81).reverse.map fun c =>
      unknowns.zipIdx.foldl (fun s (u, i) => if u.1 = c ∧ x.testBit i then s + u.2 else s) (0 : X.C.K)))
  pure (0, out)

/-- The values of the last 81 constraints for the key `k`. -/
def violations (C : Ctx) (pk : PK C.P) (k : C.Key) : Bits :=
  bitsK (((C.cons (verifierAlg 1) pk ((C.bitsToField (C.ext pk.x k)).map (·, 1))).map (·.1)).drop C.P.ell)

/-! ## Probes of the game itself: does it give the adversary what it should? -/

/-- An honest session, finished by other parties than those who consented. -/
def honest (out : Bits → List Bits) : Attacker X := fun pk => do
  let s ← presign X pk 0
  pure (0, out (← s.finish [1, 2] 0 (← s.ticket [0, 2] 0)).toBits)

/-- Collects the listed votes (session, quorum, message, voters), then makes `count` signatures on message 0
with the key, which it is told. -/
def withKey (k : X.C.Key) (count : Nat) (votes : List (Nat × List (Fin 3) × Nat × List (Fin 3))) : Attacker X := fun pk => do
  for i in (votes.map (·.1)).eraseDups do
    let s ← presign X pk i
    for (_, Q, m, voters) in votes.filter (·.1 = i) do discard (voters.mapM (s.vote Q m))
  pure (0, ← (List.range count).mapM fun i => signWith X k pk 0 (.ofNat _ i))

/-- Has the owner sign message `m`, then makes `count` signatures on message 0 with the key. -/
def afterOwner (k : X.C.Key) (count m : Nat) : Attacker X := fun pk => do
  let some σ ← call X (.sign (message m) 7) | throw "the owner did not sign"
  if !(← ro X (X.C.verifyBits' pk (message m) σ.toBits)) then throw "the owner's signature is invalid"
  withKey X k count [] pk

/-- Corrupts party 0 after party 1 has answered, and plays its part from its seed and pair key. -/
def late : Attacker X := fun pk => do
  let s ← presign X pk 0
  let y ← s.vote [0, 1] 0 1
  let own ← corrupt X
  let [(_, κ)] := own.seeds | throw "no seed"
  let s := { s with own := some own, coins := ← call X (.expand s.sid 0 κ) }
  pure (0, [(← s.finish [0, 1] 0 (X.G.plus y (← s.vote [0, 1] 0 0))).toBits])

def ownCoins : Attacker X := fun pk => do
  let s ← presign X pk 0 (← corrupt X) (← ExceptT.lift X.G.randomCoins)
  pure (0, [(← s.sign [0, 1] 0).toBits])

/-- An error in each of the three shares makes the key check fail. -/
def ownShare : Attacker X := fun _ => do
  let share := (← corrupt X).share
  for c in List.finRange 3 do
    let .badKey _ ← call X (.presign (sidOf X c) (.replicate _ (share.set c (share[c] + 1))) (.replicate _ (zeros X)))
      | throw "the wrong share had no effect"
  pure (0, [[]])

/-- Two key checks on the same wrong share show different values. -/
def checkValues : Attacker X := fun _ => do
  let share := (← corrupt X).share.map (· + 1)
  let [.badKey v, .badKey w] ← [0, 1].mapM (m := M X) (β := X.G.Outcome) fun i =>
      call X (.presign (sidOf X i) (.replicate _ share) (.replicate _ (zeros X))) | throw "the wrong share had no effect"
  if v = w then throw "equal values"
  pure (0, [[]])

/-- Round 2 reads the `a` that it is given. -/
def ownA : Attacker X := fun pk => do
  let s ← presign X pk 0
  let w ← s.ticket [1, 2] 0
  let .badMac ← call X (.round2 s.sid 1 (message 0) (Vector.ofFn (w.getD · 0 + 1)) (w.getD 8 0)) | throw "another a passed"
  pure (0, [[]])

def secondDigest : Attacker X := fun pk => do
  let s ← presign X pk 0
  discard (s.vote [1, 2] 0 1 *> s.vote [0, 1] 1 1)
  pure (0, [[]])

def forger (A : Attacker X) : X.G.Forger := fun pk => do
  match ← (A pk).run with
  | .ok (m, σs) => pure (message m, σs)
  | .error why => dbgTrace s!"     attacker stopped: {why}" fun _ => pure ([], [])

def outcome (name : String) (seed : Nat) : IO Bool := do
  -- the first die gives the two low key bits, so seeds 0, 1, 2 cover all cases
  let run {α} (p : Prog X.C.O α) := exec (shakeOf X.C) (fun i => if i = 0 then seed else seeded seed i) p
  let play (A : Attacker X) := run (X.G.play (forger X A))
  let euf (A : Attacker X) := run (X.G.game false (forger X A))
  let suf (A : Attacker X) := run (X.G.game true (forger X A))
  let valid (A : Attacker X) : IO Bool := do
    let (pk, (msg, σs), _) ← play A
    σs.anyM fun σ => run (X.C.verifyBits' pk msg σ)
  let finishes (A : Attacker X) : IO Bool := do pure !(← play A).2.1.2.isEmpty
  let (k, pk) ← run X.C.keyGen
  match name with
  | "transplant" => euf (transplant X)
  | "reuse" => euf (reuse X)
  | "reuseIsValid" => valid (reuse X)
  | "otherMessage" => euf (otherMessage X)
  | "otherA" => euf (otherA X)
  | "readCheck" => euf (readCheck X)
  | "oneVote" => euf (oneVote X)
  | "twoQuorums" => euf (twoQuorums X)
  | "twoSessions" => suf (twoSessions X)
  | "extrapolate" => euf (extrapolate X)
  | "split" =>
    let (_, (_, out), s) ← play (split X)
    pure ((X.G.complete s.corrupt s.votes).isEmpty && s.sessions.any fun e => out == [bitsK e.2.1.a.toList])
  | "shiftKey" =>
    let (_, (_, out), _) ← play (shiftKey X)
    pure (out == [1, 2].map (fun e => violations X.C pk (k ^^^ e)) && out.map (·[0]!) == [k.getLsbD 1, k.getLsbD 0])
  | "honestIsValid" => valid (honest X ([·]))
  | "replay" => suf (honest X ([·]))
  | "replayTwice" => suf (honest X fun σ => [σ, σ])
  | "replayWithJunk" => suf (honest X fun σ => [σ, σ ++ [false]])
  | "keyAfterOne" => euf (withKey X k 1 [(0, [1, 2], 0, [1])])
  | "keyAfterSplit" => euf (withKey X k 1 [(0, [1, 2], 0, [1]), (0, [1, 2], 1, [2])])
  | "keyAfterTwoQuorums" => euf (withKey X k 1 [(0, [1, 2], 0, [1]), (0, [0, 1, 2], 0, [0, 2])])
  | "keyAfterTwoSessions" => euf (withKey X k 1 [(0, [1, 2], 0, [1]), (1, [1, 2], 0, [2])])
  | "keyAfterOthers" => euf (withKey X k 1 [(0, [0, 1], 1, [0, 1]), (0, [1, 2], 0, [2]), (1, [1, 2], 2, [1, 2])])
  | "keyAfterAll" => euf (withKey X k 2 [(0, [1, 2], 0, [1, 2])])
  | "keyAfterRetry" => suf (withKey X k 2 [(0, [1, 2], 0, [1, 2]), (0, [0, 1], 0, [0, 1])])
  | "ownerSignsOther" => euf (afterOwner X k 1 1)
  | "ownerSignsSame" => euf (afterOwner X k 1 0)
  | "ownerSignsSameOne" => suf (afterOwner X k 1 0)
  | "ownerSignsSameTwo" => suf (afterOwner X k 2 0)
  | "lateIsValid" => valid (late X)
  | "late" => suf (late X)
  | "ownCoins" => valid (ownCoins X)
  | "ownShare" => finishes (ownShare X)
  | "checkValues" => finishes (checkValues X)
  | "ownA" => finishes (ownA X)
  | "secondDigest" => finishes (secondDigest X)
  | _ => throw (.userError name)

/-! ## Runs of the reductions -/

/-- Two messages with one digest. The last signer to answer names the message that is then forged. -/
def collide : Attacker X := fun pk => do
  let s ← presign X pk 0
  pure (0, [(← s.finish [1, 2] 0 (total X [← s.vote [1, 2] 1 1, ← s.vote [1, 2] 0 2])).toBits])

/-- The outcomes of `forges`, of the game, of the reduction and of the collision finder. The thief may corrupt two parties. -/
def terms (name : String) : IO Unit := do
  let H := shakeOf X.C
  let run {α} (H : Query → X.C.Ans) (p : Prog X.C.O α) := exec H (seeded 0) p
  let row (H : Query → X.C.Ans) (strong : Bool) (A : X.G.Forger) (expected : List Bool) : IO Unit := do
    let G := X.G
    let got := [← run H (G.forges strong A), ← run H (G.game strong A), ← run H (X.C.preGame strong (G.reduction A)),
      ← run H (X.C.collisionGame (G.collisionFinder A))]
    check s!"{name}: forges, game, reduction, collision = {got}" (got == expected)
  let simulatedIsValid (A : Attacker X) : IO Unit := do
    check name <| ← run H do
      let (k, pk) ← X.C.keyGen
      let ((msg, σs), _) ← (X.G.simulated pk (forger X A pk)).simulate (X.C.preOracles k pk) {}
      pure (!σs.isEmpty && (← mapList (X.C.verifyBits' pk msg) σs).all id)
  let (k, _) ← run H X.C.keyGen
  match name with
  | "simulatedHonestIsValid" => simulatedIsValid (honest X ([·]))
  | "simulatedLateIsValid" => simulatedIsValid (late X)
  | "keyAfterSplit" =>
    row H false (forger X (withKey X k 1 [(0, [1, 2], 0, [1]), (0, [1, 2], 1, [2])])) [true, true, true, false]
  | "keyAfterRetry" =>
    row H true (forger X (withKey X k 2 [(0, [1, 2], 0, [1, 2]), (0, [0, 1], 0, [0, 1])])) [true, true, true, false]
  | "reuse" => row H false (forger X (reuse X)) [true, false, false, false]
  | "thief" => row H false (Checks.thief X.G #v[0, 1]) [true, true, false, false]
  | "collide" =>
    let blind (q : Query) := if q.tag = .H20 then H { q with inp := q.inp.take (q.inp.length - 32) } else H q
    row blind false (forger X (collide X)) [true, true, false, true]
  | _ => throw (.userError name)

/-- A name that ends in `-norecords` is run with `records := false`. -/
def main : List String → IO Unit
  | ["reduction", name] => terms ⟨ctx .em128f, true, if name = "thief" then 2 else 1⟩ name
  | name :: expected :: seeds => do
    let parts := name.splitOn "-"
    for seed in seeds do
      check s!"{name} {expected}, seed {seed}, mutation: {(← IO.getEnv "MUTANT").getD "none"}"
        ((← outcome { C := ctx .em128f, records := parts.length == 1 } parts.head! seed.toNat!) == (expected == "wins"))
  | _ => throw (.userError "usage")
