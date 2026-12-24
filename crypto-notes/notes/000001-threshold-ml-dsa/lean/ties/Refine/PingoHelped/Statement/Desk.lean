import Refine.PingoHelped.Statement.Calls
import Refine.Pingo.Statement.Steering
/-! # The coordinator on bytes

The steps of the coordinator in section 6 of specs/glaze-helped.md and in section 9 of specs/pingo.md, on lists of replies. They read the public
fields of K alone: parties, turns, approvers, names and layout. No game has this form. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open pingo.engine (Layout Relay Coins)
open coordinator (Coordinator Committed Session After)
open Glaze (Runs)
open Fips204 (Rq real ml65)
open _root_.JointTest (offsetVec)
open Mldsa (used)
open List (range finRange ofFn)
variable {Γ : Family}

/-! ## States -/

/-- The relay of the engine: the next round, the digest, and the bits of the coins that have opened. -/
structure Relayed where (round : ℕ) (g : Bytes) (shown : List ℕ)
/-- The names of the pool (tr is the pool's, where K.tr is the hash of the key), the digest and masked coins of the engine, and its relay. -/
structure Desk where (pid lst tr digest : Bytes) (coins : List ℕ) (relay : Option Relayed)
/-- A committed block: the cm and the padded sum. -/
structure Summed where (pid : Bytes) (b : ℕ) (cms padded : Bytes)
/-- A block on a message: approvers, mu, content, the sd read so far, the called pick with the bytes that name it, and the view. -/
structure Asked where (block : Summed) (V : ℕ) (mu ct : Bytes) (sds : List Bytes) (call : Option (glaze.steer.Pick × Bytes)) (view : Bytes)

/-- A step may refuse, and what it has changed by then stays. -/
abbrev Q (σ : Type) := ExceptT Abort (StateM σ)
def must {σ : Type} (c : Prop) (e : Abort) : Q σ Unit := if c then pure () else throw e
def orFail {σ β : Type} (e : Abort) (x : Option β) : Q σ β := x.elim (throw e) pure
def Counted (m : List Bytes) (count len : ℕ) : Prop := m.length = count ∧ ∀ x ∈ m, x.length = len
def xorAll (n : ℕ) (l : List Bytes) : Bytes := l.foldl (List.zipWith (· ^^^ ·)) (.replicate n 0)

/-- A round of the engine for n attempts: the sum of all messages, or at Verdict the sum toward each place, with coins and digest. -/
def relayed (Γ : Family) (n : ℕ) (m : List Bytes) : Q Relayed (Bytes ⊕ List Bytes × List ℕ × Bytes) := do
  let R ← get
  let verdict := 25 + Engine.levels (Rig.batch Γ n) + 2
  must (m.length = Γ.row.T ∧ R.round ≤ verdict) .Refused
  let w := if R.round = verdict then 256 * (Γ.row.T - 1) else Rig.width Γ n R.round
  must (∀ x ∈ m, x.length = (w + 7) / 8 ∧ number x < 2 ^ w) .Malformed
  if R.round = verdict then
    set { R with round := R.round + 1 }
    pure (.inr ((range Γ.row.T).map fun v => xorAll 32 (((range Γ.row.T).filter (· ≠ v)).map fun j =>
        (m[j]!.drop (32 * if v < j then v else v - 1)).take 32),
      (range n).map fun k => ∑ l ∈ Finset.range 13, (R.shown[l]!.testBit k).toNat * 2 ^ l, R.g))
  else
    let sum := xorAll ((w + 7) / 8) m
    set (⟨R.round + 1, digest cshake "pingo/coin-chain" [two R.round, R.g, sum],
      R.shown ++ if 13 ≤ R.round ∧ R.round ≤ 25 then [number sum / 2 ^ (w - n)] else []⟩ : Relayed)
    pure (.inl sum)

namespace Signer
variable (K : Signer Γ) (m : List Bytes)

/-! ## The steps of a pool -/

def listed : Q Desk Bytes := do
  must (Counted m Γ.row.T 32) .Malformed
  modify fun D => { D with pid := poolName K.kid (K.request K.blocks K.size) m.flatten }
  pure m.flatten
def relays : Q Desk (Bytes ⊕ List Bytes) := do
  let D ← get
  let (y, R) := (relayed Γ (K.blocks * K.size) m).run.run (D.relay.getD ⟨1, D.pid, []⟩)
  set { D with relay := some R }
  match y with
  | .ok (.inl x) => pure (.inl x)
  | .ok (.inr x) => do set { D with relay := some R, coins := x.2.1, digest := x.2.2 }; pure (.inr x.1)
  | .error e => throw e
def rooted : Q Desk (List Bytes) := do
  let D ← get
  must (D.coins.length = K.blocks * K.size) .Refused
  must (m.length = Γ.row.T ∧ ∀ p : Place Γ, m[p.val]!.length = K.rootsLength p) .Malformed
  set { D with lst := digest cshake "pingo/list" (D.pid :: m) }
  pure ((range Γ.row.T).map fun p => (m.eraseIdx p).flatten)
/-- The coefficients of the polynomial through the points of the first f + 1 places. -/
def tossed (Γ : Family) (m : List Bytes) : Q Desk Bytes := do
  let D ← get
  must (Counted m Γ.row.T 32) .Malformed
  let y ← orFail .Malformed ((m.take (Γ.row.f + 1)).mapM getF)
  let c := Lagrange.interpolate (Finset.range (Γ.row.f + 1)) (fun i => (i + 1 : F)) (y[·]!)
  let out := (range (Γ.row.f + 1)).flatMap fun i => putF (c.coeff i)
  set { D with tr := turnName D.lst D.digest D.coins out }
  pure out

/-! ## The steps of a block -/
variable (D : Desk)

def parties (b : ℕ) : List ℕ := ofFn fun a => K.party (K.seat b a)
def committed (b : ℕ) : Except Abort Summed :=
  if ¬ (b < K.blocks ∧ D.coins.length = K.blocks * K.size) then .error .Refused
  else if ¬ Counted m Γ.row.active (64 + K.size * 1920) then .error .Malformed
  else .ok ⟨D.pid, b, m.flatMap (·.take 64), putBits (.replicate (K.size * 1536) 10) ((range (K.size * 1536)).map fun x =>
    (m.map fun r => number (r.drop 64) / 2 ^ (10 * x) % 1024).sum % 1024)⟩
def keepers (b : ℕ) : Bytes := le 8 (((K.parties b).take (Γ.row.f + 1)).map (2 ^ ·)).sum
def Owns (x : Summed) : Prop := x.pid = D.pid ∧ x.b < K.blocks
/-- The requests of Reveal, by place. -/
def asks (x : Summed) (V : ℕ) (ctx msg : Bytes) : Except Abort (Asked × List Bytes) :=
  match muOf K.tr ctx msg with
  | some mu => if K.Owns D x ∧ K.Admits V then
      let sum := sumName D.pid x.b x.padded
      .ok (⟨x, V, mu, content D.tr x.b mu V x.cms sum, [], none, .replicate 64 0⟩, ofFn fun p => two x.b ++ le 8 V ++ x.cms ++
        (if K.Active x.b p then x.padded else sum) ++ if V.testBit (K.party p) then [] else mu)
    else .error .Refused
  | none => .error .Refused
/-- Reads the sd of the active signers, and removes the covers of each party that the keepers wait for. -/
def revealed : Q Asked Bytes := do
  let s ← get
  must (K.Owns D s.block) .Refused
  must (m.length = Γ.row.N) .Malformed
  set { s with sds := [] }
  for i in K.parties s.block.b do
    must (48 ≤ m[i]!.length) .Malformed
    modify fun s => { s with sds := s.sds ++ [m[i]!.take 48] }
    must (m[i]!.length = 48) .Malformed
  for i in (finRange _).filter (K.Waits s.block.b s.V ·) do
    for a in range (Γ.row.f + 1) do
      must (32 * a + 32 ≤ m[i.val]!.length) .Malformed
      modify fun s => { s with sds := s.sds.modify a (covered s.ct i.val (K.parties s.block.b)[a]! ((m[i.val]!.drop (32 * a)).take 32)) }
    must (m[i.val]!.length = 32 * (Γ.row.f + 1)) .Malformed
  pure (two s.block.b ++ (← get).sds.flatten)
def cellsOf (s : Asked) : Except Abort (List ℕ) := opened D.pid s.block.b (K.parties s.block.b) s.block.cms s.block.padded s.sds
def Opened (s : Asked) : Prop := K.Owns D s.block ∧ s.sds.length = Γ.row.active ∧ (K.cellsOf D s).isOk
/-- The scores of attempt k, as numbers and as bytes, and the test of the window. -/
def scoreBytes (k : ℕ) : List Bytes := m.map fun r => (r.drop (2 * k)).take 2
def Scores (k : ℕ) : Prop := ∀ o ∈ scoreBytes m k, number o < 2 ^ 13
def Passes (b k : ℕ) : Prop := K.Window ⟨D.pid, D.digest, D.coins, [], []⟩ b k ((scoreBytes m k).map number)
def passing (s : Asked) : Except Abort ℕ :=
  if ¬ K.Owns D s.block then .error .Refused
  else if Counted m Γ.row.active (2 * K.size) ∧ ∀ k < K.size, Scores m k then .ok ((range K.size).countP (K.Passes m D s.block.b ·))
  else .error .Malformed
/-- The first attempt of a list that passes and has a pick. -/
def firstPick (steer : Bytes → List ℕ → Option glaze.steer.Pick) (s : Asked) (cells : List ℕ) : List ℕ → Except Abort (Option (ℕ × glaze.steer.Pick))
  | [] => .ok none
  | k :: l => if ¬ Scores m k then .error .Malformed else
    match if K.Passes m D s.block.b k then steer s.mu ((cells.drop (1536 * k)).take 1536) else none with
    | some c => .ok (some (k, c))
    | none => firstPick steer s cells l
def scored (steer : Bytes → List ℕ → Option glaze.steer.Pick) (start : ℕ) : Q Asked (Option (ℕ × Bytes)) := do
  let s ← get
  must (K.Owns D s.block) .Refused
  must (Counted m Γ.row.active (2 * K.size)) .Malformed
  must (s.sds.length = Γ.row.active) .Refused
  let cells ← liftExcept (K.cellsOf D s)
  match ← liftExcept (K.firstPick m D steer s cells ((range K.size).drop start)) with
  | none => pure none
  | some (k, c) => do
    set { s with call := some (c, two k ++ (bytes c.c_tilde.val).take 48 ++ (scoreBytes m k).flatten) }
    pure (some (k, two s.block.b ++ two k ++ (scoreBytes m k).flatten))
def proved : Q Asked (List Bytes) := do
  let s ← get
  must (K.Owns D s.block) .Refused
  must (Counted m Γ.row.active K.proofLength) .Malformed
  let c ← orFail .Refused s.call
  set { s with view := ofFn (folds Γ.row.active (.view (s.ct :: c.2 :: m))).1 }
  pure (ofFn fun p => two s.block.b ++ c.2 ++ ((finRange _).filter (K.seat s.block.b · ≠ p)).flatMap (m[·.val]!))
/-- The responses less the locks, from the replies of all places. -/
def unlocked (b : ℕ) (vw : Bytes) : P (Common.Vec 5 Fq) := do
  need (m.length = Γ.row.T) .Malformed
  let r ← (finRange Γ.row.T).mapM fun p => within m[p.val]! do
    let keys ← many (Γ.row.f + 1) element'
    let z ← if K.Active b p then do
        let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
        need (∀ x ∈ v, x < Common.q) .Malformed
        pure fun i : Fin (5 * 256) => (v[i.val]! : Fq)
      else pure 0
    pure (keys, z)
  pure ((r.map (·.2)).sum - ∑ a : Slot Γ with Keeps a, vector (lockOf vw (K.party (K.seat b a)) (r.map (·.1[a.val]!)).sum) 0)
end Signer

/-! ## The code holds these states -/

def IsRelay (g : key.Group) (ℓ : Layout) (r : Relay) (R : Relayed) : Prop :=
  r.row = g.d.row ∧ r.layout = ℓ ∧ r.round.val = R.round ∧ bytes r.g.val = R.g ∧ 1 ≤ R.round ∧ R.shown.length = min 13 (R.round - 13) ∧
  List.Forall₂ (fun v x => v.length = (ℓ.blocks.val * ℓ.attempts.val + 63) / 64 ∧ Nat.ofDigits (2 ^ 64) (nats v.val) = x) r.shown.val R.shown
/-- The coordinator serves the pool of K, and holds D. -/
structure IsDesk (co : Coordinator) (K : Signer Γ) (D : Desk) : Prop where
  group : IsGroup co.group.val K ∧ nats co.order.val = ofFn K.party ∧ bytes co.request.val = K.request K.blocks K.size
  layout : co.layout.blocks.val = K.blocks ∧ co.layout.attempts.val = K.size ∧ K.blocks < 2 ^ 16 ∧ K.size < 2 ^ 16 ∧
    0 < K.blocks * K.size ∧ K.blocks * K.size ≤ 2 ^ 16
  names : bytes co.pid.val = D.pid ∧ bytes co.lst.val = D.lst ∧ bytes co.tr.val = D.tr
  coins : bytes co.coins.digest.val = D.digest ∧ nats co.coins.masked.val = D.coins ∧ D.coins.length ≤ 2 ^ 16
  relay : Option.Rel (IsRelay co.group.val co.layout) co.relay D.relay
/-- A block with the lengths that committed gives. -/
def IsSummed (K : Signer Γ) (c : Committed) (x : Summed) : Prop := bytes c.pid.val = x.pid ∧ c.b.val = x.b ∧ bytes c.cms.val = x.cms ∧
  bytes c.padded.val = x.padded ∧ x.cms.length = 64 * Γ.row.active ∧ x.padded.length = K.size * 1920
/-- A pick of the shape that steer gives on mu. Its hash is that of mu and w1, and its challenge has full weight. -/
def Formed (mu : Bytes) (c : glaze.steer.Pick) : Prop := c.first = none ∧ c.w1.length = 6 ∧ c.offset.1.val < 512 ∧ c.offset.2.val < 8 ∧
  let ct := (bytes c.c_tilde.val).take 48
  ct = real.h (mu ++ Fips204.w1Encode ml65 (Mldsa.vi c.w1.val 6)) 48 ∧ ∑ k, Common.sampleInBall (shake ct) k ^ 2 = 49
def IsAsked (K : Signer Γ) (s : Session) (y : Asked) : Prop := IsSummed K s.block y.block ∧ s.approvers.val = y.V ∧ bytes s.mu.val = y.mu ∧
  bytes s.ct.val = y.ct ∧ s.sds.val.map (bytes ·.val) = y.sds ∧ s.call.map (fun c => (c.1, bytes c.2.val)) = y.call ∧
  bytes s.view.val = y.view ∧ ∀ c ∈ y.call, Formed y.mu c.1 ∧ c.2.length < 2 ^ 16
/-- steer is the function that the steering of the group computes, on cells of 10 bits. -/
def Picks (g : key.Group) (steer : Bytes → List ℕ → Option glaze.steer.Pick) : Prop :=
  ∀ mu (cells : Slice (Std.Array U16 256#usize)), cells.length = 6 → (∀ p ∈ cells.val, ∀ v ∈ p.val, v.val < 1024) →
    pingo.steer.steer g.steering mu cells g.d.row.active ⦃ r =>
      r = steer (bytes mu.val) (cells.val.flatMap (nats ·.val)) ∧ ∀ c ∈ r, Formed (bytes mu.val) c ⦄
def Same (a : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes a.val = b
def AllSame (a : alloc.vec.Vec (alloc.vec.Vec U8)) (b : List Bytes) : Prop := owned a.val = b
/-- A call gave the value or the refusal of its step, and left the next state. -/
def Did {α β σ τ : Type} (R : α → β → Prop) (S : σ → τ → Prop) (x : Q τ β) (t : τ) (r : core.result.Result α Abort × σ) : Prop :=
  Res R r.1 (x.run.run t).1 ∧ S r.2 (x.run.run t).2

/-! ## Claims -/

/-- The calls on a pool, on any replies. -/
def Pools : Prop := Words64 → ∀ (Γ : Family) co (K : Signer Γ) D (x : Slice (alloc.vec.Vec U8)), IsDesk co K D → let m := owned x.val
  let Next (c : Coordinator) (D : Desk) := IsDesk c K D ∧ c.group = co.group
  Coordinator.impl.order co ⦃ r => nats r.val = ofFn K.party ⦄ ∧
  Coordinator.named co x ⦃ Did Same Next (K.listed m) D ⦄ ∧
  Coordinator.impl.coins co x ⦃ Did (fun
    | .Coins a, .inl b => bytes a.val = b
    | .Roots a, .inr b => owned a.val = b
    | _, _ => False) Next (K.relays m) D ⦄ ∧
  Coordinator.rooted co x ⦃ Did AllSame Next (K.rooted m) D ⦄ ∧
  Coordinator.tossed co x ⦃ Did Same Next (Signer.tossed Γ m) D ⦄ ∧
  ∀ b, Coordinator.commit co b ⦃ r => bytes r.val = two b.val ⦄ ∧ Coordinator.keepers co b ⦃ r => bytes r.val = K.keepers b.val ⦄ ∧
    Coordinator.actives co b ⦃ r => nats r.val = ofFn fun a => (K.seat b.val a).val ⦄ ∧
    Coordinator.committed co b x ⦃ r => Res (IsSummed K) r (K.committed m D b.val) ⦄

/-- The calls on a block, on any replies. The calls that read coins are claimed for a coordinator that holds them, as committed asks. -/
def Blocks : Prop := Words64 → ∀ (Γ : Family) co (K : Signer Γ) D, IsDesk co K D →
  (∀ c y V ctx msg, IsSummed K c y → Coordinator.reveal co c V ctx msg ⦃ r => Res (fun a b => IsAsked K a.1 b.1 ∧ owned a.2.val = b.2) r
    (K.asks D y V.val (bytes ctx.val) (bytes msg.val)) ⦄) ∧
  ∀ s y (x : Slice (alloc.vec.Vec U8)), IsAsked K s y → let m := owned x.val
    Session.content s ⦃ r => bytes r.val = y.ct ⦄ ∧ Session.impl.view s ⦃ r => bytes r.val = y.view ⦄ ∧
    Coordinator.revealed co s x ⦃ Did Same (IsAsked K) (K.revealed m D) y ⦄ ∧
    Coordinator.opened co s ⦃ r => (r = true ↔ K.Opened D y) ⦄ ∧
    Coordinator.proved co s x ⦃ Did AllSame (IsAsked K) (K.proved m D) y ⦄ ∧
    (D.coins.length = K.blocks * K.size → Coordinator.passing co s x ⦃ r => Res (·.val = ·) r (K.passing m D y) ⦄ ∧
      ∀ steer, Picks co.group.val steer → let R (a : Option (Usize × alloc.vec.Vec U8)) b := a.map (fun c => (c.1.val, bytes c.2.val)) = b
        Coordinator.scored co s x ⦃ Did R (IsAsked K) (K.scored m D steer 0) y ⦄ ∧
        ∀ k, Coordinator.scored_from co s x k ⦃ Did R (IsAsked K) (K.scored m D steer k.val) y ⦄)

/-- Once a coordinator holds its coins, no step of a pool takes them away, and it holds them if committed gives a block. -/
def KeepsCoins : Prop := ∀ (Γ : Family) (K : Signer Γ) D m, let Full (D : Desk) := D.coins.length = K.blocks * K.size
  (Full D → Full ((K.listed m).run.run D).2 ∧ Full ((K.relays m).run.run D).2 ∧ Full ((K.rooted m).run.run D).2 ∧
    Full ((Signer.tossed Γ m).run.run D).2) ∧ ∀ b, (K.committed m D b).isOk → Full D

/-- A session holds the mu of the context and message that it was asked for, and no later step changes it. -/
def KeepsMu : Prop := ∀ (Γ : Family) (K : Signer Γ) D m,
  (∀ x V ctx msg y, K.asks D x V ctx msg = .ok y → muOf K.tr ctx msg = some y.1.mu) ∧ ∀ y steer k,
    ((K.revealed m D).run.run y).2.mu = y.mu ∧ ((K.scored m D steer k).run.run y).2.mu = y.mu ∧ ((K.proved m D).run.run y).2.mu = y.mu

/-- The code's own steering meets Picks, with the model's choice under the rules of the specification. -/
def OwnPicks : Prop := Words64 → ∀ (g : key.Group) r k, OnRow g.d r → IsPublicKey g.public k →
  pingo.steer.Table.new g.public g.d.row.dev2 = .ok g.steering → ∃ steer, Picks g steer ∧ ∀ mu x,
    Common.fixed shake (Pingo.steer (.spec r.active r.dev2) k mu x) = pure ((steer mu (ofFn fun c => (x c).val)).map World.pickOf)

/-- The group holds the matrix A and t1 of its public key, and the first part u of its fraction. -/
structure Verifies (g : key.Group) (A : Vector (Vector Rq 5) 6) (u : Common.Vec 5 Fq) : Prop where
  format : g.public.format = pingo.params.FORMAT
  pk : g.public.pk.length = ml65.pkLen
  matrix : Mldsa.IsMatrix g.public.a A
  t1 : Mldsa.AllRed g.public.t1.val 6 ∧ Mldsa.vi g.public.t1.val 6 = (Fips204.pkDecode ml65 (bytes g.public.pk.val)).2
  fraction : 5 ≤ g.fraction.length ∧ Mldsa.AllRed g.fraction.val 5 ∧ flat g.fraction.val = u
/-- answered refuses a block of another pool and a session with no call. Else, on any replies, it refuses them or assembles on the offset,
plus the responses less the locks, less c u. If A is the matrix of the key, FIPS 204 accepts each signature that it gives on the mu of the
session. No clause says that honest replies give one. -/
def Combines : Prop := Words64 → ∀ (Γ : Family) co (K : Signer Γ) D s y A u (x : Slice (alloc.vec.Vec U8)), let pk := bytes co.group.val.public.pk.val
  IsDesk co K D → IsAsked K s y → Verifies co.group.val A u →
  (¬ K.Owns D y.block ∨ y.call = none → Coordinator.answered co s x = .ok (.Err .Refused)) ∧
  ∀ pick call, K.Owns D y.block → y.call = some (pick, call) → let ct := (bytes pick.c_tilde.val).take 48
    let c := Common.sampleInBall (shake ct); let o := offsetVec (pick.offset.1.val, .ofNat 8 pick.offset.2.val)
    Runs (Coordinator.answered co s x) (K.unlocked (owned x.val) y.block.b y.view []).run (Res fun a z =>
      a.map Glaze.text = Mldsa.assembleOn ml65 A (.ofFn c) pk ct (polys (Common.modq o + z.1 - Common.scale c u)) (Mldsa.vi pick.w1.val 6) ∧
      ∀ σ ∈ a, A ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1 → Fips204.verifyMu ml65 real used pk y.mu (Glaze.text σ) = some true)

end Refine.PingoHelped
