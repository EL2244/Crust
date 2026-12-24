import Refine.PingoHelped.Statement.DealtDeals
import Refine.PingoHelped.Statement.Steps
/-! # The steps of a signer on dealt masks

Section 9 of specs/glaze-helped-dealt.md, on requests and replies as bytes. The engine, the secret side of deals, the draws of an
attempt, the rotation, the steering and the score are functions of Outside. No game has this form. -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open AdjoinRoot (of)
open List (range)
open glaze.latent (Latent)
open dealt.engine (Engine)
open dealt.attempt (Twist)

structure Passed where (coins : List ℕ) (digest : Bytes) (own : List ℕ) (points : List (List ℕ))
structure Made where (listing root : Bytes) (zero own : List Fp) (small : List ℕ)
abbrev Drafts := List Fp × List ℕ
/-- The calls that this text does not define. none stands for a call that does not end, except in steer, where it stands for an attempt with no pick, and in the
value that score returns, where it stands for a pad with no room. -/
structure Outside where
  start : Bytes → ℕ → ℕ → Option (Engine × Bytes)
  step : Engine → Bytes → Bytes → Option (Except Abort (Engine × Bytes ⊕ Passed))
  last : Engine → Bool
  make : Deal → Option Made
  drafts : Deal → Option Drafts
  fix : Flow → Dr dealt.attempt.Fixed
  twist : Bytes → ℕ → ℕ → ℕ → Option Twist
  void : Twist → Bool
  matrix : Twist → Fin 257 → Fin 257 → ℤ
  latent : dealt.attempt.Fixed → Twist → Flow → Dr (Latent × dealt.attempt.Fixed)
  nonce : Latent → Flow → Dr (Common.Vec 5 Fq × List ℕ)
  steer : Bytes → List ℕ → Option glaze.steer.Pick
  score : glaze.steer.Pick → Latent → Flow → Dr (Option ℤ)
/-- What the signer j holds: pair keys by place, with its own seed at j, the first part of its piece, and kappa. -/
structure Signer extends Group where
  j : ℕ
  pair : ℕ → Bytes
  share : Common.Vec 5 Fq
  κ : Fin 128 → ℤ

/-! ## States -/

structure Early where (seed : Bytes) (made : Made) (leaves : List Dig)
structure Try where (fixed : dealt.attempt.Fixed) (salt : Bytes) (void : Bool) (latent : Latent) (nonce : Common.Vec 5 Fq)
structure Proved where (ct : Bytes) (k : ℕ) (pick : glaze.steer.Pick) (sent : ℕ) (proof : Bytes) (twist : Twist) (made : Made) (nonce : Common.Vec 5 Fq)
inductive Block
  | rooted (e : Early) | committed (e : Early) (a : List Try) (sd cm : Bytes) | bound (e : Early) (a : List Try) (ct mu cms padded : Bytes)
  | scored (e : Early) (a : List Try) (ct : Bytes) (picks : List (Option (glaze.steer.Pick × ℤ))) (sent : List ℕ) | proved (p : Proved) | used
instance : Inhabited Block := ⟨.used⟩
/-- common and pooled hold the common parts of Roots and the points of kappa and twins, by place from the toss on. ahead marks the
blocks whose drafts were formed ahead. -/
structure Pool where (pid : Bytes) (passed : Passed) (blocks : List Block) (common : List Bytes) (pooled : List (List Fp)) (ahead : List Bool)
inductive Stage
  | named (request fresh : Bytes) | coins (pid : Bytes) (e : Engine) | rooted (x : Pool) (opening : Bytes) | tossed (x : Pool) (lst : Bytes)
  | linked (x : Pool) (tr message : Bytes) (points : List Fp) | ready (x : Pool) (tr linked : Bytes) (values : K × L) | ended

def lifted {β : Type} (x : Except Abort β) : P β := fun s => match x with | .ok v => pure (v, s) | .error e => throw e
/-- Zeros at the places from i on, n of them. -/
def wiped {R : Type} [Zero R] (i n : ℕ) (l : List R) : List R := l.mapIdx fun k v => if i ≤ k ∧ k < i + n then 0 else v
def thirteen (bits : List ℕ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range 13, bits[i + l]! * 2 ^ l
def added (x y : List Fp) : List Fp := List.zipWith (· + ·) x y
def shiftsOf (w : Twist) (t : Fin 2) : ℕ := (w.shifts.val[t.val]!).val
def challengeOf (c : glaze.steer.Pick) (t : Fin 256) : ℤ := (c.c.val[t.val]!).val
def hashOf (c : glaze.steer.Pick) : Bytes := (bytes c.c_tilde.val).take 48

namespace Signer
variable (S : Signer) (O : Outside)
def draws (pid : Bytes) (b : ℕ) (step : Fin 256) (x : Bytes) : Flow := stream cshake "pingo/draw" [S.pair S.j, pid, two b, two S.j, [step], x]
def draws' (pid : Bytes) (step : Fin 256) (x : Bytes) : Flow := stream cshake "pingo/draw" [S.pair S.j, pid, two S.j, [step], x]
def ofPair (l : String) (x : Bytes) (q : ℕ) : Flow := seeded l (S.pair q) (2 ^ S.j ||| 2 ^ q) x
def fixes (pid : Bytes) (b : ℕ) (seed : Bytes) : Option (List (dealt.attempt.Fixed × Bytes)) := let f := S.draws pid b 4 seed
  (Glaze.draws (fun i => (O.fix f i).map fun x => ((x.1, read f x.2 32), x.2 + 32)) S.size 0).map (·.1)
def depth : ℕ := Nat.clog 2 S.size
/-- The place of the first twin among the owned bits. -/
def first : ℕ := 13 * (S.blocks * S.size)
def leafValues (x : dealt.attempt.Fixed) : List Fp := (ints x.base.a.val).map Int.cast ++ (nats x.u.val).map Nat.cast
/-- Reads the common part of another signer, and the part of its deal. -/
def dealt (D : Deal) (len : ℕ) : P (Bytes × Bytes) := do pure (← take len, ← take (D.partLength S.j))
/-- Its points in a deal of another signer. -/
def pointsIn (D : Deal) (root part : Bytes) : P Drafts := do D.points S.j (← ends (O.drafts D)) root part
def pooledBytes (common : Bytes) : Bytes := (common.drop (64 * S.blocks + 64)).take (10 * S.pooled)

/-! ## The steps of a pool -/

def opens (most : ℕ × ℕ) (fresh : Bytes) : P (Bytes × (ℕ × ℕ) × Stage) := do
  let request ← get
  let _ ← take 50
  let blocks ← num
  let size ← num
  done
  need (request = Refine.Pingo.request (range 25) blocks size ∧ 0 < blocks * size ∧ blocks * size ≤ 2 ^ 16 ∧ blocks ≤ most.1 ∧ size ≤ most.2) .Refused
  let x := read (stream cshake "pingo/fresh" [fresh]) 0 32
  pure (x, (blocks, size), .named request x)
def start : Stage → P (Bytes × Stage)
  | .named request fresh => do
    let list ← get
    need (list.length = 32 * 25) .Malformed
    need ((list.drop (32 * S.j)).take 32 = fresh) .Refused
    let pid := poolName S.kid request list
    let e ← ends (O.start pid S.blocks S.size)
    pure (e.2, .coins pid e.1)
  | _ => throw .Refused
def coins (fresh : Bytes) : Stage → P (Bytes × Stage)
  | .coins pid e => do
    need (O.last e = false) .Refused
    match ← ends (O.step e (← get) (read (S.draws' pid 11 fresh) 0 32)) with
    | .ok (.inl y) => pure (y.2, .coins pid y.1)
    | .ok (.inr _) => throw .Refused
    | .error a => throw a
  | _ => throw .Refused
/-- Lines 3 and 4. -/
def plant (pid : Bytes) (c : Passed) (fresh opening : Bytes) : P (Bytes × Stage) := do
  let s := read (S.draws' pid 10 opening) 0 32
  let y ← (range S.blocks).mapM fun b => do
    let nm := input pid [b, S.j]
    let made ← ends (O.make (S.blockDeal pid b S.j))
    let seed := read (S.draws pid b 3 fresh) 0 32
    let leaves := (← ends (S.fixes O pid b seed)).mapIdx fun k x => fix 64 (leafOf nm k x.2 (List.zipWith (· - ·) (leafValues x.1) made.zero))
    pure (blockRoot nm (List.ofFn (sure (Common.fixed (fun _ => ()) (tree (nodeOf nm) (leavesAt leaves S.depth) S.depth 1)))) made.root,
      Block.rooted ⟨seed, made, leaves⟩)
  let made ← ends (O.make (S.poolDeal pid S.j))
  let masked := List.zipWith (· - ·) ((List.ofFn fun t => (S.κ t : Fp)) ++ (c.own.drop S.first).map Nat.cast) made.zero
  let common := (y.map (·.1)).flatten ++ made.root ++ masked.flatMap putFp ++ sealed pid S.j s
  pure (common ++ made.listing, .rooted ⟨pid, c, y.map (·.2), [common], [added masked made.own], .replicate S.blocks false⟩ s)
def roots (fresh opening : Bytes) : Stage → P (Bytes × Stage)
  | .coins pid e => do
    need (O.last e = true) .Refused
    match ← ends (O.step e (← get) (.replicate 32 0)) with
    | .ok (.inr c) => S.plant O pid c fresh opening
    | .ok (.inl _) => throw .Refused
    | .error a => throw a
  | _ => throw .Refused
def toss : Stage → P (Bytes × Stage)
  | .rooted x opening => do
    let m ← (range 25).mapM fun q => if q = S.j then pure (x.common[0]!, x.pooled[0]!) else do
      let r ← S.dealt (S.poolDeal x.pid q) S.rootedLength
      let masked ← orElse .Malformed (getAll S.pooled (S.pooledBytes r.1))
      pure (r.1, added masked (← S.pointsIn O (S.poolDeal x.pid q) ((r.1.drop (64 * S.blocks)).take 64) r.2).1)
    done
    pure (opening, .tossed { x with common := m.map (·.1), pooled := m.map (·.2) } (digest cshake "pingo/list" (x.pid :: m.map (·.1))))
  | _ => throw .Refused
def linkOf (x : Pool) (tr : Bytes) (q : ℕ) (root : Bytes) : Link := ⟨tr, q, root, S.pooledBytes x.common[q]!⟩
def link (fresh : Bytes) : Stage → P (Bytes × Stage)
  | .tossed x lst => do
    let s ← get
    need (s.length = 32 * 25) .Malformed
    need (∀ q < 25, sealed x.pid q ((s.drop (32 * q)).take 32) = x.common[q]!.drop (S.rootedLength - 64)) .Test
    let tr := turnOf lst x.passed.digest x.passed.coins s
    let made ← ends (O.make (S.linkDeal x.pid S.j))
    let body ← lifted (← ends (linkProve (S.linkOf x tr S.j made.root) S.twins S.κ (x.passed.own.drop S.first) made.zero (S.draws' x.pid 9 fresh) 0)).1
    pure (made.root ++ body ++ made.listing, .linked x tr (made.root ++ body) made.own)
  | _ => throw .Refused
/-- Line 7. The twins nu are then wiped, and the common parts cut to the roots of blocks. -/
def ready : Stage → P (Bytes × Stage)
  | .linked x tr message own => do
    let m ← (range 25).mapM fun q => if q = S.j then pure (message, []) else S.dealt (S.linkDeal x.pid q) S.linkedLength
    done
    let f := linkedOf tr (m.map (·.1))
    let y ← m.zipIdx.foldlM (fun (y : K × List Body × ℕ) r => do
      let body ← within (r.1.1.drop 64) (linkBody S.twins)
      let w ← ends (drawK f y.2.2)
      let μ ← if r.2 = S.j then pure own else (·.1) <$> S.pointsIn O (S.linkDeal x.pid r.2) (r.1.1.take 64) r.1.2
      let v ← ends (linkPoint (S.linkOf x tr r.2 (r.1.1.take 64)) S.twins body μ (x.pooled[r.2]!.take 128) (x.pooled[r.2]!.drop 128))
      pure (y.1 + w.1 * v, y.2.1 ++ [body], w.2)) (0, [], 64)
    let z ← ends ((y.2.1.zipIdx.foldlM (fun a r => do
      pure (a + (← linkSmall tr r.2 S.twins r.1 (x.passed.points[r.2]!.drop S.first) f))) 0 : Dr L) y.2.2)
    let w := wiped (R := ℕ) (S.first + S.twins) 160
    pure ([], .ready { x with
      passed := { x.passed with own := w x.passed.own, points := x.passed.points.map w }
      common := x.common.map (·.take (64 * S.blocks)), pooled := x.pooled.map (wiped (128 + S.twins) 160) } tr (read f 0 64) (y.1, z.1))
  | _ => throw .Refused
/-- A step that fails or comes out of turn ends the pool. -/
def pooling (f : Stage → P (Bytes × Stage)) (request : Bytes) (s : Stage) : Option (Except Abort Bytes × Stage) :=
  (f s request).run.map fun | .ok r => (.ok r.1.1, r.1.2) | .error e => (.error e, .ended)
/-- The masks and twins of block b are wiped, with the points of those of all signers. -/
def forget (x : Pool) (b : ℕ) : Pool := let w (l : List ℕ) := wiped (S.first + 13 * b) 13 (wiped (13 * S.size * b) (13 * S.size) l)
  { x with passed := { x.passed with own := w x.passed.own, points := x.passed.points.map w }, pooled := x.pooled.map (wiped (128 + 13 * b) 13) }
def ahead (b : ℕ) : Stage → Option (Except Abort Unit × Stage)
  | .ready x tr linked v => if b < x.blocks.length ∧ x.blocks[b]! ≠ .used ∧ x.ahead[b]! = false then
      (((range 25).filter (· ≠ S.j)).mapM fun q => O.drafts (S.blockDeal x.pid b q)).map fun _ =>
        (.ok (), .ready { x with ahead := x.ahead.set b true } tr linked v)
    else some (.error .Refused, .ready x tr linked v)
  | s => some (.error .Refused, s)
def close (b : ℕ) : Stage → Stage
  | .ready x tr linked v => if b < x.blocks.length then .ready (S.forget { x with blocks := x.blocks.set b .used } b) tr linked v else .ready x tr linked v
  | s => s

/-! ## The steps of a block -/
variable (x : Pool) (tr linked : Bytes) (values : K × L) (b : ℕ)

def commit (fresh : Bytes) : Block → P (Bytes × Block)
  | .rooted e => do
    done
    let fixed ← ends (S.fixes O x.pid b e.seed)
    let f := S.draws x.pid b 5 fresh
    let sd := read f 0 48
    let nm := input x.pid [b, S.j]
    let y ← ends (fixed.zipIdx.mapM (fun z => do
      let w ← StateT.lift (O.twist tr b z.2 S.j)
      let l ← O.latent z.1.1 w f
      let n ← O.nonce l.1 f
      pure ((⟨l.2, z.1.2, O.void w, l.1, n.1⟩ : Try), n.2) : _ → Dr _) 48)
    let cells := (y.1.flatMap (·.2)).mapIdx fun i c => (S.pad nm sd i + c) % 2 ^ S.cell
    pure (commitment nm sd ++ putBits S.cellWidths cells, .committed e (y.1.map (·.1)) sd (commitment nm sd))
  | _ => throw .Refused
/-- Reveal. An approver brings its own mu, and a helper reads it last. -/
def reveal (approves : Bool) (own : Option Bytes) (y : Block) : P (Bytes × Block) := do
  let V ← number <$> take 8
  need (S.Admits V ∧ V.testBit S.j = approves) .Refused
  let own ← if approves then orElse .Refused own else pure []
  let cms ← take (64 * 25)
  let padded ← take S.cellsLength
  let mu ← if approves then pure own else take 64
  done
  let .committed e a sd cm := y | throw .Refused
  need ((cms.drop (64 * S.j)).take 64 = cm) .Refused
  pure (sd, .bound e a (content linked b mu V cms (sumName x.pid b padded)) mu cms padded)
def score (fresh : Bytes) : Block → P (Bytes × Block)
  | .bound e a ct mu cms padded => do
    let sds ← many 25 (take 48)
    done
    let cells ← lifted (S.opened x.pid b cms padded sds)
    let f := S.draws x.pid b 7 fresh
    let y ← a.zipIdx.foldlM (fun (y : List (Option (glaze.steer.Pick × ℤ) × ℕ) × ℕ) z =>
      match if z.1.void then none else O.steer mu ((cells.drop (1536 * z.2)).take 1536) with
      | none => pure (y.1 ++ [(none, 0)], y.2)
      | some c => do
        let r ← ends (O.score c z.1.latent f y.2)
        let n ← orElse .Own r.1
        pure (y.1 ++ [(some (c, n), ((n + 2 ^ 12 - thirteen x.passed.own (13 * (b * S.size + z.2))) % 2 ^ 13).toNat)], r.2)) ([], 0)
    pure (y.1.flatMap (two ·.2), .scored e a ct (y.1.map (·.1)) (y.1.map (·.2)))
  | _ => throw .Refused
def attempt : P ℕ := do let k ← num; need (k < S.size) .Refused; pure k
def publicOf (ct : Bytes) (k q : ℕ) (c : glaze.steer.Pick) (w : Twist) (sent chi : ℕ) : Public :=
  ⟨statement (input x.pid [b, q]) ct k (hashOf c), challengeOf c, O.matrix w, shiftsOf w, sent, chi⟩
def prove (fresh : Bytes) : Block → P (Bytes × Block)
  | .scored e a ct picks sent => do
    let k ← S.attempt
    let o ← many 25 score'
    done
    let c ← orElse .Refused picks[k]!
    need (o[S.j]! = sent[k]! ∧ S.Passes x.passed.coins[b * S.size + k]! o) .Refused
    let z ← orElse .Refused a[k]?
    let w ← ends (O.twist tr b k S.j)
    let (mask, twins) := (thirteen x.passed.own (13 * (b * S.size + k)), thirteen x.passed.own (S.first + 13 * b))
    let body ← lifted (← ends (proveOf S.numbers (publicOf O x b ct k S.j c.1 w sent[k]! (mask ^^^ twins))
      ⟨fun t => (ints z.fixed.base.a.val)[t.val]!, fun t => (nats z.fixed.u.val)[t.val]!, z.latent.shell.val, (z.latent.rho.val + 2 ^ 99) / 2 ^ 100,
        S.κ, c.2, mask, twins⟩ (e.made.zero.take 462) (S.draws x.pid b 8 fresh) 0)).1
    let path := sure (Common.fixed (fun _ => ()) (path (nodeOf (input x.pid [b, S.j])) (leavesAt e.leaves S.depth) S.depth 0 (2 ^ S.depth + k)))
    let proof := z.salt ++ path.flatMap List.ofFn ++ e.made.root ++ two (mask ^^^ twins) ++ body
    pure (proof ++ e.made.listing, .proved ⟨ct, k, c.1, sent[k]!, proof, w, e.made, z.nonce⟩)
  | _ => throw .Refused
/-- The point of the check value of the proof at place q, after (D6) to (D8), with chi and the points in the deal of q. -/
def check (y : Proved) (q sent : ℕ) (proof part : Bytes) : P (K × ℕ × Drafts) := do
  let r ← within proof do pure (← take 32, ← many S.depth (take 64), ← take 64, ← score', ← within (← take 4980) proofBody)
  let nm := input x.pid [b, q]
  let top := sure (Common.fixed (fun _ => ()) (climb (nodeOf nm) (2 ^ S.depth + y.k) (fix 64 (leafOf nm y.k r.1 (r.2.2.2.2.masked.take 259))) (r.2.1.map (fix 64))))
  need (blockRoot nm (List.ofFn top) r.2.2.1 = (x.common[q]!.drop (64 * b)).take 64) .Test
  let w ← if q = S.j then pure (y.twist, y.made.own, y.made.small) else do
    let w ← ends (O.twist tr b y.k q)
    need (O.void w = false) .Test
    pure (w, ← S.pointsIn O (S.blockDeal x.pid b q) r.2.2.1 part)
  let v ← ends (pointOf S.numbers (publicOf O x b y.ct y.k q y.pick w.1 sent r.2.2.2.1) r.2.2.2.2 (w.2.1.take 462) (x.pooled[q]!.take 128)
    ((x.pooled[q]!.drop (128 + 13 * b)).take 13))
  pure (v, r.2.2.2.1, w.2)
/-- The parts of both keys of a keeper that it shares with another signer. -/
def shared (vw : Bytes) (keeper signer other : ℕ) : Option (K × L) := do
  pure ((← drawK (S.ofPair "pingo/dealt-key-prime" (input vw [keeper, signer]) other) 0).1,
    (← drawL (S.ofPair "pingo/dealt-key-binary" (input vw [keeper, signer]) other) 0).1)
def others : List ℕ := (range 25).filter (· ≠ S.j)
/-- Line 16, from the points of the blinds and of both check values. -/
def toward (vw : Bytes) (blinds : List (K × L)) (Δ : K × L) : Option (List (K × L)) := do
  let v ← blinds.zipIdx.mapM fun r => do
    pure ((r.1.1 * (Δ.1 * of _ (lagrangeP 25 S.j)), r.1.2 * (Δ.2 * of _ (lagrangeB 25 S.j))) + (← if r.2 = S.j then pure 0 else S.shared vw r.2 S.j r.2))
  S.others.foldlM (fun v q => do
    let one ← v.mapM (fun _ => drawK (S.ofPair "pingo/dealt-pad-prime" vw q)) 0
    let two ← v.mapM (fun _ => drawL (S.ofPair "pingo/dealt-pad-binary" vw q)) 0
    pure (v.mapIdx fun i u => u + (if S.j < q then one.1[i]! else -one.1[i]!, two.1[i]!))) v
/-- Line 17. -/
def respond (y : Proved) (vw : Bytes) : Option (Common.Vec 5 Fq) := do
  let z := y.nonce + Common.scale (Common.sampleInBall fun i => Fips204.real.H (hashOf y.pick) i.val) S.share +
    (S.others.map fun q => let m := vector (S.ofPair "pingo/mask" vw q) 0; if S.j < q then m else -m).sum
  if S.j ≤ 12 then pure (z + vector (lockOf vw S.j (← S.others.mapM fun q => S.shared vw S.j q q).sum) 0) else pure z
def answer : Block → P (Bytes × Block)
  | .proved y => do
    let k ← S.attempt
    let hash ← take 48
    let o ← many 25 score'
    need (k = y.k ∧ hash = hashOf y.pick ∧ o[S.j]! = y.sent) .Refused
    let m ← (range 25).mapM fun q => if q = S.j then pure (y.proof, []) else S.dealt (S.blockDeal x.pid b q) S.proofLength
    done
    need (S.Passes x.passed.coins[b * S.size + k]! o) .Refused
    let f := viewOf y.ct (two k ++ hash ++ o.flatMap two) (m.map (·.1))
    let g ← ends ((do pure ((← drawK f) * values.1, (← drawL f) * values.2) : Dr (K × L)) 64)
    let r ← m.zipIdx.foldlM (fun (a : (K × L) × List (K × L) × ℕ) r => do
      let c ← S.check O x tr b y r.2 o[r.2]! r.1.1 r.1.2
      let w ← ends (drawK f a.2.2)
      let s ← ends (smallOf c.2.1 (x.passed.points[r.2]!.drop (13 * (b * S.size + k))) (x.passed.points[r.2]!.drop (S.first + 13 * b)) f w.2)
      pure (a.1 + (w.1 * c.1, s.1), a.2.1 ++ (if r.2 ≤ 12 then [(kAt c.2.2.1 462, lOf c.2.2.2)] else []), s.2)) (g.1, [], g.2)
    let parts ← ends (S.toward (read f 0 64) r.2.1 r.1)
    let z ← ends (S.respond y (read f 0 64))
    pure (parts.flatMap (fun v => putK v.1 ++ putL v.2) ++ putBits (.replicate 1280 23) (List.ofFn fun i => (z i).val), .used)
  | _ => throw .Refused
/-- A step of a block reads its number and uses the block up if it fails. A reply that leaves the block used up also wipes it. -/
def blocking (f : Pool → Bytes → Bytes → K × L → ℕ → Block → P (Bytes × Block)) (request : Bytes) : Stage → Option (Except Abort Bytes × Stage)
  | .ready x tr linked v => let b := number (request.take 2)
    if request.length < 2 then some (.error .Malformed, .ready x tr linked v)
    else if x.blocks.length ≤ b then some (.error .Refused, .ready x tr linked v)
    else (f x tr linked v b x.blocks[b]! (request.drop 2)).run.map fun
      | .ok r => let x' := { x with blocks := x.blocks.set b r.1.2 }
        (.ok r.1.1, .ready (if r.1.2 = .used then S.forget x' b else x') tr linked v)
      | .error e => (.error e, .ready { x with blocks := x.blocks.set b .used } tr linked v)
  | s => some (.error .Refused, s)
/-- Reveal at an approver. An approval for another key, set or party is refused, and nothing changes. -/
def approve (kid : Bytes) (set : List ℕ) (party : ℕ) (ctx msg request : Bytes) (s : Stage) : Option (Except Abort Bytes × Stage) :=
  if kid = S.kid ∧ set = range 25 ∧ party = S.j then S.blocking (fun y _ l _ b => S.reveal y l b true (muOf S.tr ctx msg)) request s
  else some (.error .Refused, s)
end Signer

end Refine.PingoHelped.Dealt
