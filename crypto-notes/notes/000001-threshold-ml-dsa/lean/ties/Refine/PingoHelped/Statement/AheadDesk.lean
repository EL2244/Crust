import Refine.PingoHelped.Statement.AheadParts
import Refine.PingoHelped.Statement.Desk
/-! # Helpers ahead: the coordinator on bytes

The coordinator of section 7 of specs/glaze-helped-ahead.md, on lists of replies. It reads the public fields of H alone: parties, names,
form and the second field. No game has this form. -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open Refine.PingoHelped.Signer (scoreBytes Scores)
open ahead.coordinator (Coordinator Committed Session)
open Glaze (Runs)
open Fips204 (real ml65)
open Mldsa (used)
variable {Γ : Family}

/-- The state of a pool, with the sums of the deposits. -/
structure Desk (τ : Tower) where
  (pid lst tr digest : Bytes) (coins : List ℕ) (round : ℕ) (relay : Option Relayed) (roots : List (List ℤ × List Bytes))
  (one : F) (kappa prime : List F) (binary : List τ.E)
structure Asked where
  (block : Summed) (mu ct : Bytes) (sds : List Bytes) (call : Option (glaze.steer.Pick × Call × Bytes)) (proofs : List Proof)
  (first : Bytes) (z : F) (second : List (List F)) (view : Bytes) (weights : List F)
/-- Reads all of b by p, or the start of b. -/
def whole {σ β : Type} (b : Bytes) (p : P β) : Q σ β := liftExcept (((within b p []).run.getD (.error .Malformed)).map (·.1))
def front {β : Type} (b : Bytes) (p : P β) : Except Abort β := ((p b).run.getD (.error .Malformed)).map (·.1)
/-- For each signer a head, then the replies of the others. -/
def others (head : Bytes) (m : List Bytes) : List Bytes := (range m.length).map fun p => head ++ (m.eraseIdx p).flatten
/-- n values modulo P and then n' values of the second field. -/
def pair (τ : Tower) (n n' : ℕ) : P (List F × List τ.E) := do
  pure (← sure' (getAll n (← take (32 * n))), (cut n' 32 (← take (32 * n'))).map τ.get)
def sums {R : Type} [AddCommMonoid R] (n : ℕ) (l : List (List R)) : List R := (range n).map fun i => (l.map (·.getD i 0)).sum

namespace Holder
variable (H : Holder Γ) (m : List Bytes)

def named : Q (Desk H.τ) Bytes := do
  must (Counted m Γ.row.T 32) .Malformed
  let pid := poolName H.K.kid (request H.K.signers H.K.active H.Z) m.flatten
  modify fun D => { D with pid, relay := some ⟨1, pid, []⟩ }
  pure m.flatten
/-- A joint round: the replies by place, and whether Roots follows. -/
def relays : Q (Desk H.τ) (List Bytes × Bool) := do
  let D ← get
  let R ← orFail .Refused D.relay
  must (D.round ≤ H.Z.rounds Γ) .Refused
  let n := (H.Z.ofCoins Γ D.round).1; let n' := (H.Z.ofPowers Γ D.round).1
  must (Counted m Γ.row.T (n + n')) .Malformed
  let x ← if n = 0 then pure (.replicate Γ.row.T []) else do
    let (y, R) := (relayed Γ H.Z.count (m.map (·.take n))).run.run R
    set { D with relay := some R }
    match ← liftExcept y with
    | .inl x => pure (.replicate Γ.row.T x)
    | .inr x => do set { D with relay := some R, coins := x.2.1, digest := x.2.2 }; pure x.1
  let y ← if n' = 0 then pure (.replicate Γ.row.T []) else liftExcept (relayPowers Γ.row.T H.Z.series D.round (m.map (·.drop n)))
  modify fun D => { D with round := D.round + 1 }
  pure (List.zipWith (· ++ ·) x y, D.round = H.Z.rounds Γ)
def rooted : Q (Desk H.τ) (List Bytes) := do
  must ((← get).coins.length = H.Z.count) .Refused
  must (Counted m Γ.row.active (H.Z.rootsLength Γ)) .Malformed
  modify fun D => { D with roots := [] }
  for x in m do
    let y ← whole x (H.Z.readRoots Γ)
    modify fun D => { D with roots := D.roots ++ [y] }
  let dg := digest cshake "pingo/list" ((← get).pid :: m)
  modify fun D => { D with lst := listName D.pid dg }
  pure (others [] m ++ .replicate (Γ.row.T - Γ.row.active) dg)
def tossed : Q (Desk H.τ) Bytes := do
  must (Counted m Γ.row.T 32) .Malformed
  let y ← orFail .Malformed ((m.take Γ.row.active).mapM getF)
  let c := Lagrange.interpolate (Finset.range Γ.row.active) (fun i => (i + 1 : F)) (y[·]!)
  let out := (range Γ.row.active).flatMap fun i => putF (c.coeff i)
  modify fun D => { D with tr := turnName D.lst D.digest D.coins out }
  pure out
/-- The deposits of a helper: for the pool modulo P, for each series modulo P, and all in the second field. -/
def deposit : P (List F × List F × List H.τ.E) := do
  let _ ← take (32 * Γ.row.active)
  let a ← pair H.τ (1 + 128 * Γ.row.active) 1
  let s ← many H.Z.series (pair H.τ (H.Z.ofSeries Γ) (1 + Γ.row.active))
  let b ← pair H.τ 0 H.Z.count
  pure (a.1, s.flatMap (·.1), a.2 ++ s.flatMap (·.2) ++ b.2)
def echoed : Q (Desk H.τ) (List Bytes) := do
  let D : Desk H.τ ← get; let n := Γ.row.active
  must (m.length = Γ.row.T ∧ D.roots.length = n) .Refused
  must (Counted (m.take n) n (32 * (n - 1)) ∧ Counted (m.drop n) (Γ.row.T - n) (32 * n + H.Z.deposits Γ)) .Malformed
  let y : List (List F × List F × List H.τ.E) ← liftExcept ((m.drop n).mapM (front · H.deposit))
  let pool := sums (1 + 128 * n) (y.map (·.1)); let prime := sums (H.Z.series * H.Z.ofSeries Γ) (y.map (·.2.1))
  let binary := sums (1 + H.Z.series * (1 + n) + H.Z.count) (y.map (·.2.2))
  set { D with one := pool[0]!, kappa := kappas (D.roots.map Prod.fst) pool, prime, binary }
  pure ((range n).map fun a => ((range Γ.row.T).filter (· ≠ a)).flatMap fun p => (m[p]!.drop (32 * if a < p then a else a - 1)).take 32)

variable (D : Desk H.τ)
def committed (b : ℕ) : Except Abort Summed :=
  if ¬ (b < H.key.blocks ∧ D.prime ≠ []) then .error .Refused
  else if ¬ Counted m Γ.row.active (64 + H.Z.attempts * 1920) then .error .Malformed
  else .ok ⟨D.pid, b, m.flatMap (·.take 64), putBits (.replicate (H.Z.attempts * 1536) 10) ((range (H.Z.attempts * 1536)).map fun x =>
    (m.map fun r => number (r.drop 64) / 2 ^ (10 * x) % 1024).sum % 1024)⟩
def asks (x : Summed) (ctx msg : Bytes) : Except Abort (Asked × Bytes) :=
  match muOf H.K.tr ctx msg with
  | some mu => if x.pid = D.pid then .ok (⟨x, mu, Refine.Pingo.content D.tr x.b mu x.cms (sumName D.pid x.b x.padded), [], none, [],
      .replicate 64 0, 0, [], .replicate 64 0, []⟩, two x.b ++ x.cms ++ x.padded) else .error .Refused
  | none => .error .Refused
/-- Each call on a session refuses a block of another pool, and then replies that have not this length. -/
def opens' (len : ℕ) : Q Asked Asked := do
  let s ← get
  must (s.block.pid = D.pid) .Refused
  must (Counted m Γ.row.active len) .Malformed
  pure s
def revealed : Q Asked Bytes := do
  let s ← H.opens' m D 48
  set { s with sds := m }
  pure (two s.block.b ++ m.flatten)
/-- The first attempt of a list that passes and has a pick. -/
def firstPick (steer : Bytes → List ℕ → Option glaze.steer.Pick) (s : Asked) (cells : List ℕ) : List ℕ → Except Abort (Option (ℕ × glaze.steer.Pick))
  | [] => .ok none
  | k :: l => if ¬ Scores m k then .error .Malformed else
    match if H.key.Window ⟨D.pid, D.digest, D.coins, [], []⟩ s.block.b k ((scoreBytes m k).map number) then
      steer s.mu ((cells.drop (1536 * k)).take 1536) else none with
    | some c => .ok (some (k, c))
    | none => firstPick steer s cells l
def scored (steer : Bytes → List ℕ → Option glaze.steer.Pick) (start : ℕ) : Q Asked (Option (ℕ × Bytes)) := do
  let s ← H.opens' m D (2 * H.Z.attempts)
  must (s.sds.length = Γ.row.active) .Refused
  let cells ← liftExcept (opened D.pid s.block.b H.K.active s.block.cms s.block.padded s.sds)
  match ← liftExcept (H.firstPick m D steer s cells ((range H.Z.attempts).drop start)) with
  | none => pure none
  | some (k, c) => do
    let ct := (bytes c.c_tilde.val).take 48; let o := scoreBytes m k
    set { s with call := some (c, ⟨s.block.b, k, s.ct, ct, fun i => (c.c.val[i.val]!).val, o.map number⟩, two k ++ ct ++ o.flatten) }
    pure (some (k, two s.block.b ++ two k ++ o.flatten))
def proved : Q Asked (List Bytes) := do
  let s ← H.opens' m D (H.Z.proofLength Γ)
  let c ← orFail .Refused s.call
  set { s with proofs := [] }
  for x in m do
    let y ← whole x (readProof H.Z Γ)
    modify fun s => { s with proofs := s.proofs ++ [y] }
  let v := plainView s.ct c.2.2 m
  modify fun s => if H.Z.coin then { s with first := firstView s.ct c.2.2 m } else { s with view := v.1, weights := v.2 }
  pure (others (two s.block.b ++ c.2.2) m)
def coined : Q Asked Bytes := do
  let s ← H.opens' m D 32
  let y ← orFail .Malformed (m.mapM getF)
  set { s with z := y.sum }
  pure (two s.block.b ++ putF y.sum)
def folded : Q Asked (List Bytes) := do
  let s ← H.opens' m D 352
  let y ← liftExcept (m.mapM (getAll 11))
  let v := secondView s.first s.z m
  set { s with second := y, view := v.1, weights := v.2 }
  pure (others (two s.block.b) m)
/-- e and e', on the rotations w of the call. -/
def summed (O : Outside) (w : List pingo.latent.Twist) : Q Asked Bytes := do
  let s ← H.opens' m D 64
  let c ← orFail .Refused s.call
  let n := Γ.row.active; let x := c.2.1; let i := x.b / H.Z.blocks
  must (s.proofs.length = n ∧ n ≤ s.weights.length ∧ s.second.length = if H.Z.coin then n else 0) .Refused
  let y ← liftExcept (m.mapM (front · (pair H.τ 1 1)))
  let e := applied Γ H.Z O D.pid x H.K.active s.proofs w s.weights (s.first, s.z, s.second)
    ((D.prime.drop (i * H.Z.ofSeries Γ)).take (H.Z.ofSeries Γ)) D.kappa D.one + (y.map (·.1[0]!)).sum
  let e' := D.binary.getD (1 + H.Z.series * (1 + n) + x.b * H.Z.attempts + x.k) 0 + D.binary.getD (1 + i * (1 + n)) 0 +
    bitsIn H.τ (s.proofs.map (·.chi)) * D.binary.headD 0 + (y.map (·.2.headD 0)).sum
  set { s with view := lastView s.view (putF e ++ H.τ.put e'), weights := [] }
  pure (two x.b ++ putF e ++ H.τ.put e')
/-- The responses less the locks. -/
def unlocked (b : ℕ) (vw : Bytes) : Except Abort (Common.Vec 5 Fq) := do
  let n := Γ.row.active; let i := b / H.Z.blocks
  if ¬ Counted m n (64 * n + 3680) then throw .Malformed
  let r ← m.mapM (front · do
    let keys ← pair H.τ n n
    let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
    need (∀ x ∈ v, x < Common.q) .Malformed
    pure (keys, fun i : Fin (5 * 256) => (v[i.val]! : Fq)))
  pure ((r.map (·.2)).sum - ∑ a ∈ Finset.range n, vector (lockOf H.τ vw H.K.active[a]!
    (D.prime[(i + 1) * H.Z.ofSeries Γ - n + a]! + (r.map (·.1.1[a]!)).sum) (D.binary.getD (2 + i * (1 + n) + a) 0 + (r.map (·.1.2.getD a 0)).sum)) 0)
end Holder

/-! ## The code holds these states -/

/-- The coordinator holds coins and sums, as it does from Echo on. -/
def Full (H : Holder Γ) (D : Desk H.τ) : Prop := let n := Γ.row.active
  D.coins.length = H.Z.count ∧ D.kappa.length = 128 * n ∧ D.prime.length = H.Z.series * H.Z.ofSeries Γ ∧
  D.binary.length = 1 + H.Z.series * (1 + n) + H.Z.count
/-- The coordinator serves the pool of H, and holds D. B says that a basis holds the polynomials of the first level. -/
structure IsDesk (B : ahead.fold.Basis → Prop) (co : Coordinator) (H : Holder Γ) (D : Desk H.τ) : Prop where
  group : IsGroup co.group.val H.K ∧ H.K.named = true ∧ nats co.order.val = ofFn H.K.party ∧ bytes co.request.val = request H.K.signers H.K.active H.Z
  sizes : IsSizes co.z Γ H.Z ∧ (H.Z.coin = true → B co.basis)
  names : bytes co.pid.val = D.pid ∧ bytes co.lst.val = D.lst ∧ bytes co.tr.val = D.tr ∧ bytes co.coins.digest.val = D.digest
  engines : nats co.coins.masked.val = D.coins ∧ co.round.val = D.round ∧ 1 ≤ D.round ∧ D.round ≤ H.Z.rounds Γ + 1 ∧
    ∀ ℓ, ahead.Sizes.layout co.z = .ok ℓ → Option.Rel (IsRelay co.group.val ℓ) co.relay D.relay
  sums : List.Forall₂ (IsRoots H.Z) co.roots.val D.roots ∧ Is co.one D.one ∧ Holds co.kappa.val D.kappa ∧ Holds co.prime.val D.prime ∧
    HoldsL H.τ co.binary.val D.binary
  kept : (D.coins = [] ∨ D.coins.length = H.Z.count) ∧ D.roots.length ≤ Γ.row.active ∧ (D.roots ≠ [] → D.coins ≠ []) ∧ (D.prime ≠ [] → Full H D)
/-- A block of the pool, with the lengths that committed gives. -/
def IsSummed (H : Holder Γ) (c : Committed) (x : Summed) : Prop := bytes c.pid.val = x.pid ∧ c.b.val = x.b ∧ bytes c.cms.val = x.cms ∧
  bytes c.padded.val = x.padded ∧ x.b < H.key.blocks ∧ x.cms.length = 64 * Γ.row.active ∧ x.padded.length = H.Z.attempts * 1920
def IsAsked (H : Holder Γ) (s : Session) (y : Asked) : Prop := IsSummed H s.block y.block ∧ bytes s.mu.val = y.mu ∧ bytes s.ct.val = y.ct ∧
  s.sds.val.map (bytes ·.val) = y.sds ∧ Option.Rel (fun a b => a.1 = b.1 ∧ IsCall Γ a.2.1 b.2.1 ∧ bytes a.2.2.val = b.2.2 ∧ Formed y.mu b.1 ∧
    b.2.1.b = y.block.b ∧ b.2.1.k < H.Z.attempts ∧ b.2.2.length < 2 ^ 16) s.call y.call ∧
  List.Forall₂ (IsProof H.Z) s.proofs.val y.proofs ∧ bytes s.first.val = y.first ∧ Is s.coin y.z ∧
  List.Forall₂ (fun a b => Holds a.val b ∧ b.length = 11) s.second.val y.second ∧ bytes s.view.val = y.view ∧ Holds s.weights.val y.weights
/-- w lists the rotations of the call, and their matrices are those of O, in range. The laws on floats give this where the rotations end and none is void. -/
def Turned [Ext] (H : Holder Γ) (O : Outside) (D : Desk H.τ) (y : Asked) (w : List pingo.latent.Twist) : Prop := ∀ c ∈ y.call,
  w.length = Γ.row.active ∧ ∀ a < Γ.row.active, ∀ t ∈ w[a]?, ∀ (tr : Digest) (b k i : Usize), bytes tr.val = D.tr → b.val = c.2.1.b → k.val = c.2.1.k →
    i.val = H.K.active[a]! → pingo.latent.twist tr b k i = .ok t ∧ pingo.latent.Twist.matrix t ⦃ m =>
      ints m.val = (ofFn fun i => ofFn (O.matrix t i)).flatten ∧ ∀ i j, |O.matrix t i j| < 2 ^ 25 ⦄

/-! ## Claims -/

/-- new refuses a form that the key does not name and counts out of range, then what places refuses, and else opens an empty pool. -/
def Opens (B : ahead.fold.Basis → Prop) : Prop := ∀ (Γ : Family) (H : Holder Γ) (g : alloc.sync.Arc key.Group) set signers (s : ahead.Shape) y,
  IsGroup g.val H.K → H.Z = ⟨s.coin, s.series.val, s.blocks.val, s.attempts.val⟩ → key.Group.places g.val set signers = .ok y →
  (∀ o, y = .Ok o → nats o.val = ofFn H.K.party ∧ nats set.val = H.K.signers ∧ nats signers.val = H.K.active) →
  let Named := g.val.plan.forms.val &&& (if s.coin then 2 else 1) ≠ 0 ∧ H.Z.Fine; let zero : Bytes := .replicate 64 0
  Coordinator.new g set signers s ⦃ r => match r with
    | .Ok a => Named ∧ (∃ o, y = .Ok o) ∧ IsDesk B a.1 H ⟨zero, zero, zero, zero, [], 1, none, [], 0, [], [], []⟩ ∧ a.1.group = g ∧
        bytes a.2.val = request H.K.signers H.K.active H.Z
    | .Err e => if Named then y = .Err e else e = .Refused ⦄
/-- The calls of the coordinator, on any replies. Calls that read coins or sums are claimed for a coordinator that holds them, as committed
asks, and opened for rotations as in Turned. answered assembles on the offset, plus the responses less the locks, less c u, and Algorithm 8
of FIPS 204, from the mu of the session, accepts each signature that it gives if A is the matrix of the key. No clause says that honest replies give one. -/
def Coordinates : Prop := ∀ [Ext], Words64 → ∃ B, ahead.fold.Basis.new true ⦃ B ⦄ ∧ Opens B ∧
  ∀ (Γ : Family) co (H : Holder Γ) D (x : Slice (alloc.vec.Vec U8)), IsDesk B co H D → let m := owned x.val
  let Next (c : Coordinator) (D : Desk H.τ) := IsDesk B c H D ∧ c.group = co.group
  Coordinator.named co x ⦃ Did Same Next (H.named m) D ⦄ ∧
  Coordinator.engines co x ⦃ Did (fun
    | .Engines a, b => owned a.val = b.1 ∧ b.2 = false
    | .Roots a, b => owned a.val = b.1 ∧ b.2 = true) Next (H.relays m) D ⦄ ∧
  Coordinator.rooted co x ⦃ Did AllSame Next (H.rooted m) D ⦄ ∧ Coordinator.tossed co x ⦃ Did Same Next (H.tossed m) D ⦄ ∧
  Coordinator.echoed co x ⦃ Did AllSame Next (H.echoed m) D ⦄ ∧
  (∀ b, Coordinator.commit co b ⦃ r => bytes r.val = two b.val ⦄ ∧ Coordinator.committed co b x ⦃ r => Res (IsSummed H) r (H.committed m D b.val) ⦄) ∧
  (∀ c y ctx msg, IsSummed H c y → Coordinator.reveal co c ctx msg ⦃ r => Res (fun a b => IsAsked H a.1 b.1 ∧ bytes a.2.val = b.2) r
    (H.asks D y (bytes ctx.val) (bytes msg.val)) ⦄) ∧
  ∀ s y, IsAsked H s y → Coordinator.revealed co s x ⦃ Did Same (IsAsked H) (H.revealed m D) y ⦄ ∧
    Coordinator.proved co s x ⦃ Did AllSame (IsAsked H) (H.proved m D) y ⦄ ∧ Coordinator.coined co s x ⦃ Did Same (IsAsked H) (H.coined m D) y ⦄ ∧
    Coordinator.folded co s x ⦃ Did AllSame (IsAsked H) (H.folded m D) y ⦄ ∧ (D.prime ≠ [] →
      (∀ steer k, Picks co.group.val steer → (∀ mu l, ∀ c ∈ steer mu l, ∀ v ∈ c.c.val, |v.val| ≤ 1) → Coordinator.scored co s x k ⦃
        Did (fun a b => a.map (fun c => (c.1.val, bytes c.2.val)) = b) (IsAsked H) (H.scored m D steer k.val) y ⦄) ∧
      (∀ O w, Turned H O D y w → Coordinator.opened co s x ⦃ Did Same (IsAsked H) (H.summed m D O w) y ⦄) ∧
      ∀ A u, Verifies co.group.val A u → let pk := bytes co.group.val.public.pk.val
        (y.block.pid ≠ D.pid ∨ y.call = none → Coordinator.answered co s x = .ok (.Err .Refused)) ∧
        ∀ c ∈ y.call, y.block.pid = D.pid → let ct := (bytes c.1.c_tilde.val).take 48
          let o := JointTest.offsetVec (c.1.offset.1.val, .ofNat 8 c.1.offset.2.val)
          Coordinator.answered co s x ⦃ r => Res (fun a z => a.map Glaze.text = Mldsa.assembleOn ml65 A (.ofFn (Common.sampleInBall (shake ct))) pk ct
              (polys (Common.modq o + z - Common.scale (Common.sampleInBall (shake ct)) u)) (Mldsa.vi c.1.w1.val 6) ∧
            ∀ σ ∈ a, A ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1 →
              Fips204.verifyMu ml65 real used pk y.mu (Glaze.text σ) = some true) r (H.unlocked m D y.block.b y.view) ⦄)
/-- A session holds the mu of the context and message that it was asked for, and no later step changes it. -/
def KeepsMu : Prop := ∀ (Γ : Family) (H : Holder Γ) D m, (∀ x ctx msg y, H.asks D x ctx msg = .ok y → muOf H.K.tr ctx msg = some y.1.mu) ∧
  ∀ y steer k O w, ((H.revealed m D).run.run y).2.mu = y.mu ∧ ((H.scored m D steer k).run.run y).2.mu = y.mu ∧ ((H.proved m D).run.run y).2.mu = y.mu ∧
    ((H.coined m D).run.run y).2.mu = y.mu ∧ ((H.folded m D).run.run y).2.mu = y.mu ∧ ((H.summed m D O w).run.run y).2.mu = y.mu
/-- The code's own steering meets both premises of scored. -/
def OwnPicks : Prop := Words64 → ∀ (g : key.Group) r k, OnRow g.d r → IsPublicKey g.public k →
  pingo.steer.Table.new g.public g.d.row.dev2 = .ok g.steering → ∃ steer, Picks g steer ∧ ∀ mu l, ∀ c ∈ steer mu l, ∀ v ∈ c.c.val, |v.val| ≤ 1

end Refine.PingoHelped.Ahead
