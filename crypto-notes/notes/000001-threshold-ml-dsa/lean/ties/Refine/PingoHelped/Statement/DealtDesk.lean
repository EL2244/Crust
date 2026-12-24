import Refine.PingoHelped.Statement.DealtDeals
import Refine.PingoHelped.Statement.Desk
import Refine.Glaze.Statement.Parts.Steer
import Rust.PingoHelpedDealtCalls.Funs
/-! # The coordinator on dealt masks

Its steps in section 9 of specs/glaze-helped-dealt.md, on lists of replies. The relay of the engine is not translated. -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open pingo.engine (Layout)
open dealt.coordinator (Coordinator Committed Session After)
open dealt.engine (Relay Replies)
open Glaze (Runs)
open Fips204 (Rq real ml65)
open _root_.JointTest (offsetVec)
open Mldsa (used)
open List (range)
open dealt

structure Desk where (pid lst tr linked digest : Bytes) (coins : List ℕ)
structure Asked where (block : Summed) (mu ct : Bytes) (sds : List Bytes) (call : Option (glaze.steer.Pick × Bytes)) (view : Bytes)
/-- A step that ends, inside a step with state. -/
def ended {σ β : Type} (x : P β) : Q σ β := match (x []).run with
  | some (.ok y) => pure y.1
  | some (.error e) => throw e
  | none => throw .Own

/-- Cuts each reply into its common part and its listing, and gives each place a head and then, for each other place, the common part
and its own part of the deal. -/
def hand (m : List Bytes) (deals : ℕ → Deal) (len : ℕ) (head : Bytes) : P (List Bytes × List Bytes) := do
  need (m.length = 25) .Malformed
  let parts ← (range 25).mapM fun q => do
    need (m[q]!.length = len + (deals q).listingLength) .Malformed
    (deals q).parts (m[q]!.drop len)
  pure (m.map (·.take len), (range 25).map fun j => head ++ ((range 25).filter (· ≠ j)).flatMap fun q => m[q]!.take len ++ parts[q]!.2[j]!)

namespace Group
variable (G : Group) (m : List Bytes)
def listed : Q Desk Bytes := do
  must (Counted m 25 32) .Malformed
  modify fun D => { D with pid := poolName G.kid G.request m.flatten }
  pure m.flatten
def rooted : Q Desk (List Bytes) := do
  let D ← get
  must (D.coins.length = G.blocks * G.size) .Refused
  let y ← ended (hand m (G.poolDeal D.pid) G.rootedLength [])
  set { D with lst := digest cshake "pingo/list" (D.pid :: y.1) }
  pure y.2
def tossed : Q Desk Bytes := do
  must (Counted m 25 32) .Malformed
  modify fun D => { D with tr := turnOf D.lst D.digest D.coins m.flatten }
  pure m.flatten
def linked : Q Desk (List Bytes) := do
  let D ← get
  let y ← ended (hand m (G.linkDeal D.pid) G.linkedLength [])
  set { D with linked := read (linkedOf D.tr y.1) 0 64 }
  pure y.2
variable (D : Desk)
def committed (b : ℕ) : Except Abort Summed :=
  if ¬ (b < G.blocks ∧ D.coins.length = G.blocks * G.size) then .error .Refused
  else if ¬ Counted m 25 (64 + G.cellsLength) then .error .Malformed
  else .ok ⟨D.pid, b, m.flatMap (·.take 64), putBits G.cellWidths ((range (1536 * G.size)).map fun x =>
    (m.map fun r => number (r.drop 64) / 2 ^ (G.cell * x) % 2 ^ G.cell).sum % 2 ^ G.cell)⟩
def Owns (x : Summed) : Prop := x.pid = D.pid ∧ x.b < G.blocks
def asks (x : Summed) (V : ℕ) (ctx msg : Bytes) : Except Abort (Asked × List Bytes) :=
  match muOf G.tr ctx msg with
  | some mu => if G.Owns D x ∧ G.Admits V then
      .ok (⟨x, mu, content D.linked x.b mu V x.cms (sumName D.pid x.b x.padded), [], none, .replicate 64 0⟩,
        (range 25).map fun q => two x.b ++ le 8 V ++ x.cms ++ x.padded ++ if V.testBit q then [] else mu)
    else .error .Refused
  | none => .error .Refused
def revealed : Q Asked Bytes := do
  let s ← get
  must (G.Owns D s.block) .Refused
  must (Counted m 25 48) .Malformed
  set { s with sds := m }
  pure (two s.block.b ++ m.flatten)
def firstPick (steer : Bytes → List ℕ → Option glaze.steer.Pick) (s : Asked) (cells : List ℕ) : List ℕ → Except Abort (Option (ℕ × glaze.steer.Pick))
  | [] => .ok none
  | k :: l => if ¬ Signer.Scores m k then .error .Malformed else
    match if G.Passes D.coins[s.block.b * G.size + k]! ((Signer.scoreBytes m k).map number) then steer s.mu ((cells.drop (1536 * k)).take 1536) else none with
    | some c => .ok (some (k, c))
    | none => firstPick steer s cells l
def scored (steer : Bytes → List ℕ → Option glaze.steer.Pick) (start : ℕ) : Q Asked (Option (ℕ × Bytes)) := do
  let s ← get
  must (G.Owns D s.block) .Refused
  must (Counted m 25 (2 * G.size)) .Malformed
  must (s.sds.length = 25) .Refused
  let cells ← liftExcept (G.opened D.pid s.block.b s.block.cms s.block.padded s.sds)
  match ← liftExcept (G.firstPick m D steer s cells ((range G.size).drop start)) with
  | none => pure none
  | some (k, c) => do
    set { s with call := some (c, two k ++ (bytes c.c_tilde.val).take 48 ++ (Signer.scoreBytes m k).flatten) }
    pure (some (k, two s.block.b ++ two k ++ (Signer.scoreBytes m k).flatten))
def proved : Q Asked (List Bytes) := do
  let s ← get
  must (G.Owns D s.block) .Refused
  let c ← orFail .Refused s.call
  let y ← ended (hand m (G.blockDeal D.pid s.block.b) G.proofLength (two s.block.b ++ c.2))
  set { s with view := read (viewOf s.ct c.2 y.1) 0 64 }
  pure y.2
end Group
/-- The responses less the locks, from the replies of all places. -/
def unlocked (m : List Bytes) (vw : Bytes) : P (Common.Vec 5 Fq) := do
  need (Counted m 25 (62 * 13 + 3680)) .Malformed
  let r ← m.mapM fun x => within x do
    let keys ← many 13 do pure (← orElse .Malformed (getK (← take 30)), ← orElse .Malformed (getL (← take 32)))
    let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
    need (∀ x ∈ v, x < Common.q) .Malformed
    pure (keys, fun i : Fin (5 * 256) => (v[i.val]! : Fq))
  pure ((r.map (·.2)).sum - ∑ a ∈ Finset.range 13, vector (lockOf vw a (r.map (·.1[a]!)).sum) 0)

/-! ## The code holds these states -/

structure IsDesk (co : Coordinator) (G : Group) (D : Desk) : Prop where
  group : IsGroup co.group.val G ∧ IsLayout co.layout G
  names : bytes co.pid.val = D.pid ∧ bytes co.lst.val = D.lst ∧ bytes co.tr.val = D.tr ∧ bytes co.linked.val = D.linked
  coins : bytes co.coins.digest.val = D.digest ∧ nats co.coins.masked.val = D.coins ∧ D.coins.length ≤ 2 ^ 16
def IsSummed (G : Group) (c : Committed) (x : Summed) : Prop := bytes c.pid.val = x.pid ∧ c.b.val = x.b ∧ bytes c.cms.val = x.cms ∧
  bytes c.padded.val = x.padded ∧ x.cms.length = 64 * 25 ∧ x.padded.length = G.cellsLength
/-- A pick of the shape that steer gives on mu and a plain table. Its hash is that of mu and w1. -/
def Picked (mu : Bytes) (c : glaze.steer.Pick) : Prop := c.first = none ∧ c.w1.length = 6 ∧ c.offset.1.val < 512 ∧ c.offset.2.val < 8 ∧
  (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ (bytes c.c_tilde.val).take 48 = real.h (mu ++ Fips204.w1Encode ml65 (Mldsa.vi c.w1.val 6)) 48
def IsAsked (G : Group) (s : Session) (y : Asked) : Prop := IsSummed G s.block y.block ∧ bytes s.mu.val = y.mu ∧ bytes s.ct.val = y.ct ∧
  s.sds.val.map (bytes ·.val) = y.sds ∧ s.call.map (fun c => (c.1, bytes c.2.val)) = y.call ∧ bytes s.view.val = y.view ∧
  ∀ c ∈ y.call, Picked y.mu c.1 ∧ c.2.length < 2 ^ 16
/-- steer is the function that a table computes for 25 signers, on cells of up to 11 bits. -/
def Steers (T : glaze.steer.Table) (steer : Bytes → List ℕ → Option glaze.steer.Pick) : Prop :=
  ∀ mu (cells : Slice (Std.Array U16 256#usize)), cells.length = 6 → (∀ p ∈ cells.val, ∀ v ∈ p.val, v.val < 2 ^ 11) →
    glaze.steer.steer T mu cells 25#usize ⦃ r =>
    r = steer (bytes mu.val) (cells.val.flatMap (nats ·.val)) ∧ ∀ c ∈ r, Picked (bytes mu.val) c ⦄
/-- The state D under a table, a relay and a group that stay. -/
def Kept (co : Coordinator) (G : Group) (co' : Coordinator) (D : Desk) : Prop :=
  IsDesk co' G D ∧ co'.steering = co.steering ∧ co'.relay = co.relay ∧ co'.group = co.group

/-! ## Claims -/

/-- new refuses a layout out of range. Else it gives the request, zero names, no coins, no relay and the table of the row, if
Table::new returns. -/
def Opens : Prop := ∀ [Dealing], Words64 → ∀ (g : alloc.sync.Arc key.Group) (ℓ : Layout) G T, IsGroup g.val G → ℓ.blocks.val = G.blocks →
  ℓ.attempts.val = G.size → key.dealt.steering g.val = .ok T → Coordinator.new g ℓ ⦃ r => match r with
    | .Ok x => bytes x.2.val = G.request ∧ x.1.steering = T ∧ x.1.relay = none ∧ x.1.group = g ∧
        let z := List.replicate 64 0; IsDesk x.1 G ⟨z, z, z, z, z, []⟩
    | .Err e => e = .Refused ∧ ¬ IsLayout ℓ G ⦄

/-- The calls on a pool, on any replies. coins passes the replies to the relay, and keeps what it gives. -/
def Pools : Prop := ∀ [Dealing], Words64 → ∀ co G D (x : Slice (alloc.vec.Vec U8)), IsDesk co G D → let m := owned x.val
  Coordinator.named co x ⦃ Did Same (Kept co G) (G.listed m) D ⦄ ∧ Coordinator.rooted co x ⦃ Did AllSame (Kept co G) (G.rooted m) D ⦄ ∧
  Coordinator.tossed co x ⦃ Did Same (Kept co G) (Group.tossed m) D ⦄ ∧ Coordinator.impl.linked co x ⦃ Did AllSame (Kept co G) (G.linked m) D ⦄ ∧
  (∀ r y r', co.relay.elim (Relay.new co.group.val.d co.group.val.plan.receivers co.pid co.layout) .ok = .ok r → Relay.impl.round r x = .ok (y, r') →
    Coordinator.impl.coins co x = .ok (match y with
      | .Ok (.Each a) => (.Ok (.Coins a), { co with relay := some r' })
      | .Ok (.Last a c) => (.Ok (.Roots a), { co with relay := some r', coins := c })
      | .Err e => (.Err e, { co with relay := some r' }))) ∧
  ∀ b, Coordinator.commit co b ⦃ r => bytes r.val = two b.val ⦄ ∧ Coordinator.committed co b x ⦃ r => Res (IsSummed G) r (G.committed m D b.val) ⦄

/-- The calls on a block, on any replies. scored is claimed for a coordinator that holds its coins, as committed asks. -/
def Blocks : Prop := ∀ [Dealing], Words64 → ∀ co G D, IsDesk co G D →
  (∀ c y V ctx msg, IsSummed G c y → Coordinator.reveal co c V ctx msg ⦃ r => Res (fun a b => IsAsked G a.1 b.1 ∧ owned a.2.val = b.2) r
    (G.asks D y V.val (bytes ctx.val) (bytes msg.val)) ⦄) ∧
  ∀ s y (x : Slice (alloc.vec.Vec U8)), IsAsked G s y → let m := owned x.val
    Coordinator.revealed co s x ⦃ Did Same (IsAsked G) (G.revealed m D) y ⦄ ∧
    Coordinator.proved co s x ⦃ Did AllSame (IsAsked G) (G.proved m D) y ⦄ ∧
    ∀ steer k, D.coins.length = G.blocks * G.size → Steers co.steering steer → Coordinator.scored co s x k ⦃
      Did (fun a b => a.map (fun c => (c.1.val, bytes c.2.val)) = b) (IsAsked G) (G.scored m D steer k.val) y ⦄

/-- answered refuses a block of another pool and a session with no call. Else, on any replies, it refuses them or assembles on the offset,
plus the responses less the locks, less c u, and FIPS 204 accepts each signature that it gives on the mu of the session, if A is the
matrix of the key and the challenge has its full weight. -/
def Combines : Prop := ∀ [Dealing], Words64 → ∀ co G D s y A u (x : Slice (alloc.vec.Vec U8)), let pk := bytes co.group.val.public.pk.val
  IsDesk co G D → IsAsked G s y → Verifies co.group.val A u →
  (¬ G.Owns D y.block ∨ y.call = none → Coordinator.answered co s x = .ok (.Err .Refused)) ∧
  ∀ pick call (o : ZMod 512 × Fin 8), G.Owns D y.block → y.call = some (pick, call) →
    (pick.offset.1.val, pick.offset.2.val) = (o.1.val, o.2.val) → let ct := (bytes pick.c_tilde.val).take 48
    let c := Common.sampleInBall (shake ct)
    Runs (Coordinator.answered co s x) (unlocked (owned x.val) y.view []).run (Res fun a z =>
      a.map Glaze.text = Mldsa.assembleOn ml65 A (.ofFn c) pk ct (polys (Common.modq (offsetVec o) + z.1 - Common.scale c u))
        (Mldsa.vi pick.w1.val 6) ∧
      ∀ σ ∈ a, A ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1 → ∑ k, c k ^ 2 = 49 →
        Fips204.verifyMu ml65 real used pk y.mu (Glaze.text σ) = some true)

/-- After coins the coordinator stands for the same names and for the coins of the relay's last reply, if these are at most 2^16. reveal
forms mu from context and message, and the later calls keep it. -/
def Keeps : Prop := (∀ co G D r, IsDesk co G D → IsDesk { co with relay := r } G D ∧ ∀ c : pingo.engine.Coins, c.masked.length ≤ 2 ^ 16 →
    IsDesk { co with relay := r, coins := c } G { D with digest := bytes c.digest.val, coins := nats c.masked.val }) ∧
  ∀ (G : Group) D m, (∀ x V ctx msg y, G.asks D x V ctx msg = .ok y → muOf G.tr ctx msg = some y.1.mu) ∧ ∀ y steer k,
    ((G.revealed m D).run.run y).2.mu = y.mu ∧ ((G.scored m D steer k).run.run y).2.mu = y.mu ∧ ((G.proved m D).run.run y).2.mu = y.mu

/-- For a public part in the ranges of Refine.Glaze.Steers, the table of the row exists, and some steer meets Steers and computes the
Lean text of Steer in Refine.Glaze on cells of the row's width. -/
def OwnSteers : Prop := ∀ g G (A : Vector (Vector Rq 5) 6), IsGroup g G → g.public.format = .MlDsa65 → Mldsa.IsMatrix g.public.a A →
  6 ≤ g.public.t0.length → (∀ x ∈ g.public.t0.val, Glaze.Small 40 (Glaze.ip x)) → key.dealt.steering g ⦃ T => ∃ steer, Steers T steer ∧
    ∀ (mu : Digest) (x : Slice (Std.Array U16 256#usize)), (steer (bytes mu.val) (Glaze.cellsOf x.val)).map Glaze.pickOf = Glaze.Steering.steer
      (Glaze.Steering.keyOf .MlDsa65 A (g.public.t0.val.map Glaze.ip) G.row.dev2 ((Common.q - 1) / 2 ^ G.cell)) (bytes mu.val) (Glaze.cellsOf x.val) 25 ⦄

end Refine.PingoHelped.Dealt
