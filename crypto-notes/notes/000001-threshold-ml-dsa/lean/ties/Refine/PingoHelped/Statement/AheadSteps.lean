import Refine.PingoHelped.Statement.AheadValues
/-! # Helpers ahead: the steps of a holder on bytes

Section 7 of specs/glaze-helped-ahead.md, written on requests and replies as bytes, in the form of Refine.Pingo.Statement.Steps. The
engine for coins, the draws, the rotation and the steering are functions of Outside. A refusal has a kind. No game has this form. -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths scoreOf publicOf)
open Folding (Triple)
open pingo (engine.Engine latent.Twist)
variable {Γ : Family}

/-! ## Names and messages -/

def request (set signers : List ℕ) (Z : Form) : Bytes :=
  set.flatMap two ++ signers.flatMap two ++ [if Z.coin then 2 else 1] ++ two Z.series ++ two Z.blocks ++ two Z.attempts
def listName (pid dg : Bytes) : Bytes := digest cshake "pingo/helped-list" [pid, dg]
def firstView (ct call : Bytes) (parts : List Bytes) : Bytes := digest cshake "pingo/helped-first" (ct :: call :: parts)
/-- A view, and its weights. -/
def plainView (ct call : Bytes) (proofs : List Bytes) : Bytes × List F :=
  let a := folds proofs.length (.view (ct :: call :: proofs)); (ofFn a.1, ofFn a.2)
def secondView (first : Bytes) (z : F) (parts : List Bytes) : Bytes × List F :=
  let f := stream cshake "pingo/helped-second" (first :: putF z :: parts)
  (read f 0 64, (range (parts.length + 1)).map fun i => drawF f (64 + 32 * i))
def lastView (vw sums : Bytes) : Bytes := digest cshake "pingo/helped-sums" [vw, sums.take 32, sums.drop 32]
def lockOf (τ : Tower) (vw : Bytes) (party : ℕ) (key : F) (other : τ.E) : Flow := stream cshake "pingo/helped-lock" [vw, two party, putF key, τ.put other]
def sure' {β : Type} (x : Except Abort β) : P β := fun s => ExceptT.mk (some (x.map (·, s)))
def cut (n len : ℕ) (b : Bytes) : List Bytes := (range n).map fun i => (b.drop (len * i)).take len

namespace Form
variable (Z : Form) (Γ : Family)
/-- Rounds of the engine for coins and of both engines, and the bytes of each in a message and in a reply of round r. -/
def coinRounds : ℕ := 27 + Engine.levels (Rig.batch Γ Z.count)
def rounds : ℕ := if Z.coin then max (Z.coinRounds Γ) 32 else Z.coinRounds Γ
def ofCoins (r : ℕ) : ℕ × ℕ := if r < Z.coinRounds Γ then ((Rig.width Γ Z.count r + 7) / 8, (Rig.width Γ Z.count r + 7) / 8)
  else if r = Z.coinRounds Γ then (32 * (Γ.row.T - 1), 32) else (0, 0)
def ofPowers (r : ℕ) : ℕ × ℕ := if Z.coin ∧ r ≤ 32 then (sent Γ.row.T Z.series r, got Z.series r) else (0, 0)
def rootsLength : ℕ := ((kappaWidths Γ).sum + 7) / 8 + 64 * Z.series
def proofLength : ℕ := 32 + 64 * Z.depth + ((entryWidths Γ).sum + 7) / 8 + 2 + 32 * Z.shown
def deposits : ℕ := 32 * (2 + 128 * Γ.row.active + Z.series * (Z.ofSeries Γ + 1 + Γ.row.active + Z.blocks * Z.attempts))
/-- A message of Roots: masked kappa and a root for each series. -/
def readRoots : P (List ℤ × List Bytes) := do pure (← signed (kappaWidths Γ), cut Z.series 64 (← take (64 * Z.series)))
end Form
structure Proof where (salt : Bytes) (path : List Bytes) (masked : List ℤ) (chi : ℕ) (v : List F)
def readProof (Z : Form) (Γ : Family) : P Proof := do
  pure ⟨← take 32, cut Z.depth 64 (← take (64 * Z.depth)), ← signed (entryWidths Γ), ← score', ← sure' (getAll Z.shown (← take (32 * Z.shown)))⟩
/-- Each kappa times the value at the place of 1, less the values at the places of its masks. -/
def kappas (m : List (List ℤ)) (u : List F) : List F := (m.mapIdx fun a κ => (range 128).map fun t => ((κ[t]! : ℤ) : F) * u[0]! - u[1 + 128 * a + t]!).flatten
structure Call where (b k : ℕ) (ct hash : Bytes) (c : Fin 256 → ℤ) (scores : List ℕ)
/-- The weights w of a view, applied to the values u of a series, to kappa and to one. second holds vw_1, z' and the second parts. -/
def applied (Γ : Family) (Z : Form) (O : Outside) (pid : Bytes) (x : Call) (parties : List ℕ) (proofs : List Proof) (twists : List latent.Twist)
    (w : List F) (second : Bytes × F × List (List F)) (u κ : List F) (one : F) : F :=
  ((proofs.zip twists).mapIdx fun a p =>
    let s : Shown := ⟨publicOf O x.c p.2 x.scores[a]!, statement (input pid [x.b, parties[a]!]) x.ct x.k x.hash ++ two (x.b / Z.blocks) ++ two p.1.chi,
      p.1.masked, p.1.chi, p.1.v⟩
    let own := (u.drop (Z.places * a)).take Z.places; let κ := (κ.drop (128 * a)).take 128
    w[a]! * if Z.coin then applyCoin Γ.row s second.2.1 (secondStart second.1 second.2.1 parties[a]!) second.2.2[a]! own κ one
      else applyPlain Γ.row s own κ one).sum

/-! ## States -/

/-- A holder: its key K, the second field with its places, and the form Z of its pool. -/
structure Holder (Γ : Family) where
  (K : Signer Γ) (τ : Tower) (π : Places Γ.row.T τ.E) (counts : ∀ j, π.x j = τ.byte (j + 1)) (Z : Form)
/-- What a signer keeps from Prove on. rest holds the claim and the masks of a second part. -/
structure Kept where
  (ct : Bytes) (k : ℕ) (hash : Bytes) (sent : ℕ) (proof : Bytes) (twist : latent.Twist) (nonce : Common.Vec 5 Fq) (rest : Triple F × List F)
structure Seen where (call : Call) (proofs : List Proof) (first : Bytes) (z : F) (second : Bytes)
inductive Block
  | rooted (seed : Bytes) | committed (a : List Attempt) (sd cm : Bytes) | bound (a : List Attempt) (ct mu cms padded : Bytes)
  | scored (a : List Attempt) (ct : Bytes) (picks : List (Option (Refine.Pingo.Pick × ℤ))) (sent : List ℕ)
  | proved (p : Kept) | coined (p : Kept) (s : Seen) | folded (p : Kept) (s : Seen)
  | opened (vw hash : Bytes) (nonce : Common.Vec 5 Fq) | used
instance : Inhabited Block := ⟨.used⟩
/-- A series holds its leaves, and a mark if its values were computed ahead, until it is spent. -/
structure Pool where (pid digest : Bytes) (coins : List ℕ) (μ : List F) (series : List (Option (List Dig × Bool))) (blocks : List Block)
structure Ready where (x : Pool) (tr : Bytes) (roots : List (List ℤ × List Bytes))
inductive Stage
  | named (request fresh : Bytes)
  | engines (pid : Bytes) (round : ℕ) (coins : engine.Engine ⊕ List ℕ × Bytes) (powers : Powers ⊕ List F)
  | rooted (x : Pool) (own : Bytes) | tossed (x : Pool) (lst : Bytes) (y : F) (m : List (List ℤ × List Bytes))
  | echoed (r : Ready) | ready (r : Ready) | ended

namespace Holder
variable (H : Holder Γ) (O : Outside)
/-- The key on the layout of all blocks, and the rig. -/
abbrev key : Signer Γ := { H.K with blocks := H.Z.series * H.Z.blocks, size := H.Z.attempts }
abbrev rig : Rig Γ := ⟨H.key.toSigner, H.τ, H.π, H.counts⟩
def party : ℕ := H.K.party H.K.j
/-- The key on the layout of one tree. -/
abbrev grove : Signer Γ := { H.K with size := H.Z.blocks * H.Z.attempts }

/-! ## The steps of a pool -/

def opens (K : Signer Γ) (forms : ℕ) (most : ℕ × ℕ × ℕ) (fresh : Bytes) : P (Bytes × Form × Stage) := do
  let x ← get
  let _ ← take (2 * (Γ.row.T + Γ.row.active))
  let form ← number <$> take 1
  let Z : Form := ⟨form = 2, ← num, ← num, ← num⟩
  done
  need (x = request K.signers K.active Z ∧ forms &&& form ≠ 0 ∧ Z.Fine ∧ Z.series ≤ most.1 ∧ Z.blocks ≤ most.2.1 ∧ Z.attempts ≤ most.2.2) .Refused
  let y := read (stream cshake "pingo/fresh" [fresh]) 0 32
  pure (y, Z, .named x y)
def start : Stage → P (Bytes × Stage)
  | .named request fresh => do
    let list ← get
    need (list.length = 32 * Γ.row.T) .Malformed
    need ((list.drop (32 * H.K.j)).take 32 = fresh) .Refused
    let pid := poolName H.K.kid request list
    let e ← ends (O.start pid H.key.blocks H.key.size)
    let w := startPowers H.rig pid (blind H.rig pid) ((range H.Z.series).map (firstCoin H.rig pid))
    pure (if H.Z.coin then (e.2 ++ w.2, .engines pid 1 (.inl e.1) (.inl w.1)) else (e.2, .engines pid 1 (.inl e.1) (.inr [])))
  | _ => throw .Refused
/-- A joint round. An engine that has passed keeps its result. -/
def advance (last : Bool) : Stage → P (Bytes × Bytes × ℕ × (engine.Engine ⊕ List ℕ × Bytes) × (Powers ⊕ List F))
  | .engines pid r c w => do
    need (r = H.Z.rounds Γ ↔ last) .Refused
    let x ← take (H.Z.ofCoins Γ r).2
    let y ← take (H.Z.ofPowers Γ r).2
    done
    let c ← match c with
      | .inr v => pure ([], .inr v)
      | .inl e => do pure ((← sure' (← ends (O.step e x))).elim (fun v => (v.2, .inl v.1)) fun v => ([], .inr v))
    let w ← match w with
      | .inr v => pure ([], .inr v)
      | .inl e => do pure ((← sure' (stepPowers H.rig e y)).elim (fun v => (v.2, .inl v.1)) fun v => ([], .inr v))
    pure (c.1 ++ w.1, pid, r + 1, c.2, w.2)
  | _ => throw .Refused
def engines (s : Stage) : P (Bytes × Stage) := do
  let y ← H.advance O false s
  pure (y.1, .engines y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
def maskOf (pid : Bytes) (s e : ℕ) : ℤ := value (without H.K.j (entryPiece H.rig pid s H.K.j e))
/-- The seed and the leaves of block b. -/
def leaves (pid fresh : Bytes) (b : ℕ) : P (Bytes × List Dig) := do
  let seed := read (H.key.draws pid b 3 fresh) 0 32
  pure (seed, (← ends (H.key.fixes O pid b seed)).mapIdx fun k x => fix 64 (leafName (input pid [b, H.party]) k x.2
    ((order (Sum.elim (fun e => leafOf x.1 e - e.centre + H.maskOf pid (b / H.Z.blocks) e.index) 0)).take 258)))
def roots (fresh : Bytes) (s : Stage) : P (Bytes × Stage) := do
  match ← H.advance O true s with
  | (_, pid, _, .inr c, .inr μ) =>
    if Signs H.rig then do
      let part ← orElse .Refused (H.K.part 0)
      let v (t : Fin 128) := part.2 t + value (without H.K.j (H.K.kappaPieces pid 0 H.K.j t))
      need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) .Own
      let y ← (range H.Z.series).mapM fun s => (range H.Z.blocks).mapM fun i => H.leaves O pid fresh (s * H.Z.blocks + i)
      let out := putSigned (kappaWidths Γ) (ofFn v) ++ (y.mapIdx fun s l => ofFn (H.grove.root (input pid [s, H.party]) (l.flatMap (·.2)))).flatten
      pure (out, .rooted ⟨pid, c.2, c.1, μ, y.map fun l => some (l.flatMap (·.2), false), y.flatten.map (.rooted ·.1)⟩ out)
    else pure ([], .rooted ⟨pid, c.2, c.1, μ, [], []⟩ [])
  | _ => throw .Refused
/-- The strings of all signers, with the own one at its place. -/
def listed (own : Bytes) : P (List Bytes) := do
  pure ((cut (Γ.row.active - 1) own.length (← take (own.length * (Γ.row.active - 1)))).insertIdx H.K.j own)
def toss : Stage → P (Bytes × Stage)
  | .rooted x own => do
    let (dg, m) ← if Signs H.rig then do
        let all ← H.listed own
        done
        pure (digest cshake "pingo/list" (x.pid :: all), ← all.mapM (within · (H.Z.readRoots Γ)))
      else do let dg ← take 64; done; pure (dg, [])
    let lst := listName x.pid dg
    let y := Γ.places.point (fun U => drawF (H.K.ofSet "pingo/toss" lst U) 0) H.K.j
    pure (putF y, .tossed x lst y m)
  | _ => throw .Refused
/-- The tag of one place for another, under the pair key with q. -/
def tag (pid tr : Bytes) (q a b : Place Γ) : Bytes := read (H.K.ofPair "pingo/helped-echo" (input pid [H.K.party a, H.K.party b] ++ tr) q) 0 32
def both (v : List F × List H.τ.E) : Bytes := v.1.flatMap putF ++ v.2.flatMap H.τ.put
def echo : Stage → P (Bytes × Stage)
  | .tossed x lst y m => do
    let request ← get
    let c ← sure' (getAll Γ.row.active request)
    need ((c.mapIdx fun i a => a * (H.K.j.val + 1 : F) ^ i).sum = y) .Test
    let tr := turnName lst x.digest x.coins request
    let tags := ((signing Γ).filter (· ≠ H.K.j)).flatMap fun a => H.tag x.pid tr a H.K.j a
    if Signs H.rig then pure (tags, .echoed ⟨x, tr, m⟩) else
      pure (tags ++ H.both (ofPool H.rig x.pid) ++ (range H.Z.series).flatMap (fun s => H.both (ofSeries H.rig H.Z x.pid x.μ s)) ++
        (range H.key.blocks).flatMap fun b => (ofBlock H.rig x.pid b H.Z.attempts).flatMap H.τ.put, .ended)
  | _ => throw .Refused
def ready : Stage → P (Bytes × Stage)
  | .echoed r => do
    let tags ← get
    need (tags.length = 32 * (Γ.row.T - 1)) .Malformed
    need (tags = ((finRange _).filter (· ≠ H.K.j)).flatMap fun q => H.tag r.x.pid r.tr q q H.K.j) .Test
    pure ([], .ready r)
  | _ => throw .Refused

/-! ## The steps of a block -/
variable (r : Ready) (b : ℕ)

def bit (k : ℕ) (l : Fin 13) (U : Sets Γ.row.T Γ.row.f) : Bool := bitsOf (H.K.ofSet "pingo/bit" (input r.x.pid [b]) U) (16 * (k * Γ.row.active + H.K.j) + l)
def window (k : ℕ) (o : List ℕ) : Prop := H.key.Window ⟨r.x.pid, r.x.digest, r.x.coins, [], []⟩ b k o
def commit (fresh : Bytes) : Block → P (Bytes × Block)
  | .rooted seed => do
    done
    let _ ← orElse .Refused (H.K.part 0)
    let fixed ← ends (H.key.fixes O r.x.pid b seed)
    let f := H.key.draws r.x.pid b 5 fresh
    let sd := read f 0 48
    let nm := input r.x.pid [b, H.party]
    let y ← ends (fixed.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
      let w ← O.twist r.tr b z.2 H.party
      let l ← O.latent z.1.1 w f y.2
      let n ← O.nonce 0 l.1 f l.2
      pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, l.1, n.1.1⟩, n.1.2)], n.2)) ([], 48))
    let cells := (y.1.flatMap (·.2)).mapIdx fun i c => (cellPad nm sd i + c) % 1024
    pure (commitment nm sd ++ putBits (.replicate cells.length 10) cells, .committed (y.1.map (·.1)) sd (commitment nm sd))
  | _ => throw .Refused
def reveal (own : Option Bytes) : Block → P (Bytes × Block)
  | .committed a sd cm => do
    let mu ← orElse .Refused own
    let cms ← take (64 * Γ.row.active)
    let padded ← take (H.Z.attempts * 1920)
    done
    need ((cms.drop (64 * H.K.j)).take 64 = cm) .Refused
    pure (sd, .bound a (Refine.Pingo.content r.tr b mu cms (sumName r.x.pid b padded)) mu cms padded)
  | _ => throw .Refused
def score (fresh : Bytes) : Block → P (Bytes × Block)
  | .bound a ct mu cms padded => do
    let part ← orElse .Refused (H.K.part 0)
    let sds ← many Γ.row.active (take 48)
    done
    let cells ← sure' (opened r.x.pid b H.K.active cms padded sds)
    let f := H.key.draws r.x.pid b 7 fresh
    let y ← a.zipIdx.foldlM (fun (y : List (Option (Refine.Pingo.Pick × ℤ) × ℕ) × ℕ) z =>
      match if z.1.void then none else O.steer mu ((cells.drop (1536 * z.2)).take 1536) with
      | none => pure (y.1 ++ [(none, 0)], y.2)
      | some c => do
        let n ← ends (scoreOf Γ part.2 c z.1.latent f y.2)
        let v ← orElse .Own n.1
        pure (y.1 ++ [(some (c, v), (Coin.shown v (Coin.mask H.K.j (H.bit r b z.2) : ℕ)).val)], n.2)) ([], 0)
    pure (y.1.flatMap (two ·.2), .scored a ct (y.1.map (·.1)) (y.1.map (·.2)))
  | _ => throw .Refused
/-- Prove, once it has taken the series with these leaves. -/
def prove (leaves : Option (List Dig × Bool)) : Block → P (Bytes × Block)
  | .scored a ct picks sent => do
    let leaves ← orElse .Refused leaves
    let k ← H.key.attempt
    let o ← many Γ.row.active score'
    done
    let (c, n) ← orElse .Refused picks[k]!
    need (o[H.K.j.val]! = sent[k]! ∧ H.window r b k o) .Refused
    let w ← ends (O.twist r.tr b k H.party)
    let z ← orElse .Refused a[k]?
    let part ← orElse .Refused (H.K.part 0)
    let s := b / H.Z.blocks; let pid := r.x.pid; let hash := (bytes c.c_tilde.val).take 48
    let P := publicOf O (fun i => (c.c.val[i.val]!).val) w sent[k]!
    let val ← orElse .Own ((⟨part.2, fun t => leafOf z.fixed (.dir t), leafOf z.fixed .u, z.latent.rho.val, n,
      fun l => Coin.bitSum H.K.j (H.bit r b k l)⟩ : Squares.Secrets).entries Γ.row P)
    let sums (l : Fin 13) := Coin.bitSum H.K.j (seriesBit H.rig pid s H.K.j l)
    let chi := Coin.mask H.K.j (H.bit r b k) ^^^ Coin.mask H.K.j (seriesBit H.rig pid s H.K.j)
    let x : List ℤ := (order val.entry).mapIdx fun e y => if h : 278 ≤ e ∧ e < 291 then (sums ⟨e - 278, by omega⟩ / 2 : ℕ) else y
    let masked := x.mapIdx fun e y => y - (order Relation.Entry.centre)[e]! + H.maskOf pid s e
    need (∀ e < 311, Relation.Fits (entryWidths Γ)[e]! masked[e]!) .Own
    let μ := (range H.Z.folds).map fun m => value (without H.K.j (fieldPiece H.rig pid s H.K.j m))
    let first := Shown.first ⟨P, statement (input pid [b, H.party]) ct k hash ++ two s ++ two chi, masked, chi, []⟩
    let claim := claimed Γ.row P first.2 chi (x.map Int.cast) (ofFn fun t => (part.2 t : F)) (ofFn fun l => (sums l : F)) μ[H.Z.folds - 1]!
    let proof := z.salt ++ (H.grove.pathOf (input pid [s, H.party]) leaves.1 (b % H.Z.blocks * H.Z.attempts + k)).flatMap ofFn ++
      putSigned (entryWidths Γ) masked ++ two chi ++ (if H.Z.coin then firstPart claim μ else halved μ 9 0 claim.X claim.Y (ofFn first.1)).flatMap putF
    pure (proof, .proved ⟨ct, k, hash, sent[k]!, proof, w, z.nonce, claim, (μ.drop 30).take 10⟩)
  | _ => throw .Refused
/-- The tests on a call, with (D9) on each proof. -/
def called (p : Kept) : P (Seen × List Bytes) := do
  let k ← H.key.attempt
  let hash ← take 48
  let o ← many Γ.row.active score'
  let all ← H.listed p.proof
  done
  need (k = p.k ∧ hash = p.hash ∧ o[H.K.j.val]! = p.sent ∧ H.window r b k o) .Refused
  let proofs ← all.zipIdx.mapM fun (y, a) => do
    let q ← within y (readProof H.Z Γ)
    let i := H.K.active[a]!; let s := b / H.Z.blocks
    need (climb (nodeOf (input r.x.pid [s, i])) (2 ^ H.Z.depth + (b % H.Z.blocks * H.Z.attempts + k))
      (fix 64 (leafName (input r.x.pid [b, i]) k q.salt (q.masked.take 258))) (q.path.map (fix 64)) = pure (fix 64 (r.roots[a]!).2[s]!)) .Test
    if a ≠ H.K.j then do let w ← ends (O.twist r.tr b k i); need (O.void w = false) .Test
    pure q
  pure (⟨⟨b, k, p.ct, hash, Common.sampleInBall fun i => Fips204.real.H hash i.val, o⟩, proofs, .replicate 64 0, 0, []⟩, all)
/-- The weights of this signer's place among the signers. -/
def among : F := ∏ q : Place Γ with q.val < Γ.row.active ∧ q ≠ H.K.j, Γ.places.x q / (Γ.places.x q - Γ.places.x H.K.j)
def amongL : H.τ.E := ∏ q : Place Γ with q.val < Γ.row.active ∧ q ≠ H.K.j, H.π.x q / (H.π.x q - H.π.x H.K.j)
/-- Values under pads over the signers. -/
def covered (x : Bytes) (v : List F × List H.τ.E) : Bytes :=
  H.both (padded H.rig Γ.row.active "pingo/helped-pad-p" x v.1, paddedL H.rig Γ.row.active "pingo/helped-pad-l" x v.2)
def coin : Block → P (Bytes × Block)
  | .proved p => do
    need H.Z.coin .Refused
    let request ← get
    let (s, all) ← H.called O r b p
    let first := firstView p.ct (request.take (50 + 2 * Γ.row.active)) all
    pure (H.covered (first ++ [2]) ([H.among * firstCoin H.rig r.x.pid (b / H.Z.blocks)], []), .coined p { s with first })
  | _ => throw .Refused
def second : Block → P (Bytes × Block)
  | .coined p s => do
    let z ← element'
    done
    let out := (secondPart p.rest.1 z (secondStart s.first z H.party) p.rest.2).flatMap putF
    pure (out, .folded p { s with z, second := out })
  | _ => throw .Refused
def opening (y : Block) : P (Bytes × Block) := do
  let request ← get
  let (p, s, view, parts) ← match y with
    | .proved p => do
      need (H.Z.coin = false) .Refused
      let (s, all) ← H.called O r b p
      pure (p, s, plainView p.ct (request.take (50 + 2 * Γ.row.active)) all, [])
    | .folded p s => do
      let all ← H.listed s.second
      done
      pure (p, s, secondView s.first s.z all, ← sure' (all.mapM (getAll 11)))
    | _ => throw .Refused
  let twists ← H.K.active.zipIdx.mapM fun (i, a) => if a = H.K.j then pure p.twist else ends (O.twist r.tr b s.call.k i)
  let pid := r.x.pid; let n := b / H.Z.blocks
  let pool := ofPool H.rig pid; let u := ofSeries H.rig H.Z pid r.x.μ n; let a := screens H.rig pid n
  let e := applied Γ H.Z O pid s.call H.K.active s.proofs twists view.2 (s.first, s.z, parts) u.1 (kappas (r.roots.map (·.1)) pool.1) pool.1[0]! -
    H.among * a.1[0]! + if H.Z.coin then view.2[Γ.row.active]! * H.among * (r.x.μ[31 * n + 1]! - s.z * blind H.rig pid) else 0
  let e' := (ofBlock H.rig pid b (s.call.k + 1)).getLastD 0 + u.2.headD 0 + bitsIn H.τ (s.proofs.map (·.chi)) * pool.2.headD 0 + H.amongL * a.2.headD 0
  pure (H.covered (view.1 ++ [0]) ([e], [e']), .opened view.1 p.hash p.nonce)
def answer : Block → P (Bytes × Block)
  | .opened view ct nonce => do
    let request ← get
    let e ← element'
    let e' := H.τ.get (← take 32)
    done
    let part ← orElse .Refused (H.K.part 0)
    let vw := lastView view request; let n := b / H.Z.blocks
    let u := ofSeries H.rig H.Z r.x.pid r.x.μ n; let a := screens H.rig r.x.pid n
    let ξ := drawF (H.K.ofPair "pingo/helped-key-p" vw H.K.j) 0; let ξ' := H.τ.get (read (H.K.ofPair "pingo/helped-key-l" vw H.K.j) 0 32)
    let z := nonce + Common.scale (Common.sampleInBall fun i => Fips204.real.H ct i.val) part.1 + vector (lockOf H.τ vw H.party ξ ξ') 0 +
      ∑ q : Place Γ with q.val < Γ.row.active ∧ q ≠ H.K.j, (if H.K.j < q then 1 else -1) * vector (H.K.ofPair "pingo/mask" vw q) 0
    pure (H.covered (vw ++ [1]) ((range Γ.row.active).map fun i =>
        e * H.among * a.1[1 + i]! + u.1[Γ.row.active * H.Z.places + i]! + if i = H.K.j then ξ else 0,
      (range Γ.row.active).map fun i => H.amongL * (e' * a.2.getD (1 + i) 0) + u.2.getD (1 + i) 0 + if i = H.K.j then ξ' else 0) ++
      putBits (.replicate 1280 23) (ofFn fun i => (z i).val), .used)
  | _ => throw .Refused

/-- A step that fails or comes out of turn ends the pool. -/
def pooling (f : Stage → P (Bytes × Stage)) (request : Bytes) (s : Stage) : Option (Except Abort Bytes × Stage) :=
  (f s request).run.map fun | .ok y => (.ok y.1.1, y.1.2) | .error e => (.error e, .ended)
def put (r : Ready) (b : ℕ) (y : Block) : Ready := { r with x := { r.x with blocks := r.x.blocks.set b y } }
/-- A request names a block of a ready pool, or it changes nothing. The step uses the block's state up, whatever its result, and
first changes the pool by g. -/
def blocking (g : Ready → ℕ → Ready) (f : Ready → ℕ → Block → P (Bytes × Block)) (request : Bytes) : Stage → Option (Except Abort Bytes × Stage)
  | .ready r => let b := number (request.take 2)
    if request.length < 2 then some (.error .Malformed, .ready r) else if r.x.blocks.length ≤ b then some (.error .Refused, .ready r)
    else (f r b r.x.blocks[b]! (request.drop 2)).run.map fun
      | .ok y => (.ok y.1.1, .ready (put (g r b) b y.1.2))
      | .error e => (.error e, .ready (put (g r b) b .used))
  | s => some (.error .Refused, s)
/-- (D8): a block that is Scored takes its series. -/
def spend : Ready := match r.x.blocks[b]! with
  | .scored .. => let l := r.x.blocks.mapIdx fun i y => if i / H.Z.blocks = b / H.Z.blocks then .used else y
    { r with x := { r.x with series := r.x.series.set (b / H.Z.blocks) none, blocks := l } }
  | _ => r
def proving : Bytes → Stage → Option (Except Abort Bytes × Stage) := blocking H.spend fun r b => H.prove O r b r.x.series[b / H.Z.blocks]!
/-- (D7), past the test of the description: an approval for another key, set or party is refused, and nothing changes. -/
def approve (kid : Bytes) (set signers : List ℕ) (party : ℕ) (ctx msg request : Bytes) (s : Stage) : Option (Except Abort Bytes × Stage) :=
  if kid = H.K.kid ∧ set = H.K.signers ∧ signers = H.K.active ∧ party = H.party then
    blocking (fun r _ => r) (fun r b => H.reveal r b (muOf H.K.tr ctx msg)) request s else some (.error .Refused, s)
/-- Work ahead is refused on a spent series and the second time. close uses a block up, and with its last block a series. -/
def ahead (s : ℕ) : Stage → Except Abort Unit × Stage
  | .ready r => match r.x.series[s]! with
    | some (l, false) => (.ok (), .ready { r with x := { r.x with series := r.x.series.set s (some (l, true)) } })
    | _ => (.error .Refused, .ready r)
  | y => (.error .Refused, y)
def close (b : ℕ) : Stage → Stage
  | .ready r => let r' := put r b .used
    if b < r.x.blocks.length ∧ ∀ i, i / H.Z.blocks = b / H.Z.blocks → r'.x.blocks[i]! = .used then
      .ready { r' with x := { r'.x with series := r.x.series.set (b / H.Z.blocks) none } } else .ready r'
  | y => y
end Holder

end Refine.PingoHelped.Ahead
