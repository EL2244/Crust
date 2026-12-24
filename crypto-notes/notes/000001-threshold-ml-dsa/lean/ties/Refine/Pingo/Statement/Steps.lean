import Refine.Pingo.Statement.Relation
import Refine.Pingo.Statement.Wire
import Refine.Pingo.Statement.Score
import Pingo.Seeds.Statement.Responses
import Pingo.Seeds.Statement.Toss
/-! # The steps of a signer on bytes

The steps of Pingo.Statement.Protocol, written again on requests and replies as bytes, with streams of cSHAKE256 in the
place of oracles and tapes. Masks, points, entries, foldings, scores, parts and responses are the model's functions. Statement.Plays
joins the steps themselves to the model's party. These are the departures.

* Private values come from the caller's fresh bytes and the own seed, where the model draws them anew and uniformly.
* One stream gives commitment and pads, covers are exclusive or, keys, blinds, pads and bits are read by slot, and elements and
  masks are reductions of 255 and 80 bits.
* The name of a pool hashes the key's name, reveal takes the approval from its caller, and toss and answer put the own
  message in where the model tests it.
* Reveal first tests the digest of the description (described), kid, set (as the list in the key's order) and party of the approval,
  and a failure changes nothing, where the model tests the set alone and uses the block up.
* score refuses if the pad has no room, which the key check excludes. The lengths of kappa and the own rotation are tested once.
* A refusal has a kind, where the model sends nothing. ahead and close have no step in the model.
* The engine, the draws, the rotation and the steering are functions of Outside. Statement.Engine, Joined and Steering show the
  code's own in their place, and no claim ties them to the laws of the model's coins, draws or strings. The key is any one that meets IsKey. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Shared Sent)
open glaze.latent (Latent)
variable {Γ : Family}
abbrev Pick := glaze.steer.Pick

/-- What a signer holds for one signer set. part n is the share and kappa of turn n. -/
structure Signer (Γ : Family) where
  S : Place Γ ↪ Party Γ
  j : Place Γ
  (kid tr : Bytes)
  seed : Sets Γ.row.T Γ.row.f → Bytes
  pair : Place Γ → Bytes
  part : ℕ → Option (Common.Vec 5 Fq × (Fin 128 → ℤ))
  (blocks size : ℕ)

/-- The calls that this text does not define. A draw reads a stream from one place and gives the next, and none stands for a
call that does not end, except in steer, where it stands for an attempt with no pick. A nonce is its first part and the cells of its image. -/
structure Outside where
  start : Bytes → ℕ → ℕ → Option (engine.Engine × Bytes)
  step : engine.Engine → Bytes → Option (Except Abort (engine.Engine × Bytes ⊕ List ℕ × Bytes))
  verdict : engine.Engine → Bool
  fix : Flow → ℕ → Option (latent.Fixed × ℕ)
  twist : Bytes → ℕ → ℕ → ℕ → Option latent.Twist
  void : latent.Twist → Bool
  matrix : latent.Twist → Fin 257 → Fin 257 → ℤ
  latent : latent.Fixed → latent.Twist → Flow → ℕ → Option (Latent × ℕ)
  nonce : ℕ → Latent → Flow → ℕ → Option ((Common.Vec 5 Fq × List ℕ) × ℕ)
  steer : Bytes → List ℕ → Option Pick

/-! ## States -/

structure Attempt where
  (fixed : latent.Fixed) (salt : Bytes) (void : Bool) (latent : Latent) (nonce : Common.Vec 5 Fq)
structure Proved where
  (ct : Bytes) (k : ℕ) (hash : Bytes) (sent : ℕ) (proof : Bytes) (twist : latent.Twist) (nonce : Common.Vec 5 Fq)
inductive Block
  | idle | approved (ct : Bytes) | rooted (seed : Bytes) (leaves : List Dig)
  | committed (leaves : List Dig) (a : List Attempt) (sd cm : Bytes)
  | bound (leaves : List Dig) (a : List Attempt) (ct mu cms padded : Bytes)
  | scored (leaves : List Dig) (a : List Attempt) (ct : Bytes) (picks : List (Option (Pick × ℤ))) (sent : List ℕ)
  | proved (p : Proved) | used
/-- ahead marks the blocks whose points were computed ahead. -/
structure Pool where
  (pid digest : Bytes) (coins : List ℕ) (blocks : List Block) (ahead : List Bool)
/-- What a signer sent in Roots: the masked kappa by turn, and the root by block. -/
abbrev Roots := List (List ℤ) × List Bytes
inductive Stage
  | named (request fresh : Bytes) | coins (pid : Bytes) (e : engine.Engine) | rooted (x : Pool) (own : Bytes)
  | tossed (x : Pool) (lst : Bytes) (y : F) (m : List Roots) | ready (x : Pool) (tr : Bytes) (m : List Roots) | ended
instance : Inhabited Block := ⟨.used⟩

/-! ## Reading -/

/-- A step reads bytes, may refuse, and may not end. -/
abbrev P := StateT Bytes (ExceptT Abort Option)
def take (n : ℕ) : P Bytes := fun s => if n ≤ s.length then pure (s.take n, s.drop n) else throw .Malformed
def num : P ℕ := number <$> take 2
def done : P Unit := fun s => if s = [] then pure ((), s) else throw .Malformed
def need (c : Prop) (e : Abort) : P Unit := if c then pure () else throw e
def orElse {β : Type} (e : Abort) (x : Option β) : P β := x.elim (throw e) pure
def ends {β : Type} (x : Option β) : P β := fun s => ExceptT.lift (x.map (·, s))
def many {β : Type} (n : ℕ) (p : P β) : P (List β) := (List.range n).mapM fun _ => p
/-- Reads all of the bytes b by p. -/
def within {β : Type} (b : Bytes) (p : P β) : P β := fun s => (fun r => (r.1, s)) <$> (do let x ← p; done; pure x : P β) b
def element' : P F := do orElse .Malformed (getF (← take 32))
def signed (w : List ℕ) : P (List ℤ) := do orElse .Malformed (getSigned w (← take ((w.sum + 7) / 8)))
def score' : P ℕ := do let o ← num; need (o < 2 ^ 13) .Malformed; pure o

/-! ## Streams and masks -/
namespace Signer
variable (K : Signer Γ) (O : Outside)
def party (p : Place Γ) : ℕ := (K.S p).val
def ofSet (l : String) (x : Bytes) (U : Sets Γ.row.T Γ.row.f) : Flow := seeded l (K.seed U) (word (Seeds.group K.S U)) x
def ofPair (l : String) (x : Bytes) (p : Place Γ) : Flow := seeded l (K.pair p) (word {K.S K.j, K.S p}) x
def draws (pid : Bytes) (b : ℕ) (step : Fin 256) (fresh : Bytes) : Flow :=
  stream cshake "pingo/draw" [K.pair K.j, pid, two b, two (K.party K.j), [step], fresh]
def sizes : List ℕ := order Entry.size
def kappaPieces (pid : Bytes) (n : ℕ) (p : Place Γ) (t : ℕ) (U : Sets Γ.row.T Γ.row.f) : ℤ :=
  piece (K.ofSet "pingo/kappa" (input pid [n, K.party p]) U) (.replicate 128 Relation.kappaSize) t
def leafPieces (pid : Bytes) (b : ℕ) (p : Place Γ) (e : Leaf) (U : Sets Γ.row.T Γ.row.f) : ℤ :=
  piece (K.ofSet "pingo/early" (input pid [b, K.party p]) U) (sizes.take 258) e.index
def bit (pid : Bytes) (b k : ℕ) (a : Slot Γ) (l : Fin 13) (U : Sets Γ.row.T Γ.row.f) : Bool :=
  bitsOf (K.ofSet "pingo/bit" (input pid [b]) U) (16 * (k * Γ.row.active + a) + l)
/-- The model's masksOf and foldsOf, for the signer in slot a of block b. -/
def masks (pid : Bytes) (b : ℕ) (ct : Bytes) (k : ℕ) (a : Slot Γ) : Shared (Sets Γ.row.T Γ.row.f → ℤ) := let p := Γ.seat K.j b a
  ⟨fun t => K.kappaPieces pid (b % Γ.turns) p t, K.leafPieces pid b p,
    fun e U => piece (K.ofSet "pingo/late" (input ct [k, K.party p]) U) (sizes.drop 258) (e.index - 258),
    fun l U => (K.bit pid b k a l U).toNat⟩
def foldPieces (ct : Bytes) (k : ℕ) (p : Place Γ) (m : ℕ) (U : Sets Γ.row.T Γ.row.f) : F :=
  element (K.ofSet "pingo/late" (input ct [k, K.party p]) U) (sizes.drop 258) m
/-- The slot of this signer in block b. -/
def slot (b : ℕ) : Option (Slot Γ) := (List.finRange _).find? fun a => Γ.seat K.j b a = K.j
def fixes (pid : Bytes) (b : ℕ) (seed : Bytes) : Option (List (latent.Fixed × Bytes)) := let f := K.draws pid b 4 seed
  (Glaze.draws (fun i => (O.fix f i).map fun x => ((x.1, read f x.2 32), x.2 + 32)) K.size 0).map (·.1)
def leafOf (x : latent.Fixed) : Leaf → ℤ | .dir t => (x.a.val[t.val]!).val | .u => x.u.val
def kappaWidths (Γ : Family) : List ℕ := .replicate 128 (Relation.kappaSize + Γ.row.extra)
def entryWidths (Γ : Family) : List ℕ := sizes.map (· + Γ.row.extra)
def depth : ℕ := Nat.clog 2 K.size
/-- The root of the model's tree, and its path from leaf k. -/
def root (nm : Bytes) (l : List Dig) : Dig := sure (Common.fixed (fun _ => ()) (tree (nodeOf nm) (leavesAt l K.depth) K.depth 1))
def pathOf (nm : Bytes) (l : List Dig) (k : ℕ) : List Dig :=
  sure (Common.fixed (fun _ => ()) (path (nodeOf nm) (leavesAt l K.depth) K.depth 0 (2 ^ K.depth + k)))
def Window (x : Pool) (b k : ℕ) (o : List ℕ) : Prop :=
  Γ.row.InWindow (Coin.total (x.coins[b * K.size + k]! : Coin.Score) Finset.univ fun a : Slot Γ => (o[a.val]! : Coin.Score))

/-! ## The steps of a pool -/

def start : Stage → P (Bytes × Stage)
  | .named request fresh => do
    let list ← get
    need (list.length = 32 * Γ.row.T) .Malformed
    need ((list.drop (32 * K.j)).take 32 = fresh) .Refused
    let pid := poolName K.kid request list
    let e ← ends (O.start pid K.blocks K.size)
    pure (e.2, .coins pid e.1)
  | _ => throw .Refused
def coins : Stage → P (Bytes × Stage)
  | .coins pid e => do
    need (O.verdict e = false) .Refused
    match ← ends (O.step e (← get)) with
    | .ok (.inl y) => pure (y.2, .coins pid y.1)
    | .ok (.inr _) => throw .Refused
    | .error a => throw a
  | _ => throw .Refused
/-- The masked kappa of each own turn, and the root of each own block. -/
def plant (pid : Bytes) (coins : List ℕ × Bytes) (fresh : Bytes) : P (Bytes × Stage) := do
  let κ ← (List.range (min K.blocks Γ.turns)).mapM fun n => if Γ.Active n K.j then do
      let part ← orElse .Refused (K.part n)
      let v (t : Fin 128) := part.2 t + value (without K.j (K.kappaPieces pid n K.j t))
      need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) .Own
      pure (putSigned (kappaWidths Γ) (List.ofFn v))
    else pure []
  let y ← (List.range K.blocks).mapM fun b => if Γ.Active b K.j then do
      let nm := input pid [b, K.party K.j]
      let seed := read (K.draws pid b 3 fresh) 0 32
      let leaves := (← ends (K.fixes O pid b seed)).mapIdx fun k x => fix 64 (leafName nm k x.2
        ((order (Sum.elim (fun e => leafOf x.1 e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0)).take 258))
      pure (List.ofFn (K.root nm leaves), Block.rooted seed leaves)
    else pure ([], .idle)
  let out := κ.flatten ++ (y.map (·.1)).flatten
  pure (out, .rooted ⟨pid, coins.2, coins.1, y.map (·.2), .replicate K.blocks false⟩ out)
def roots (fresh : Bytes) : Stage → P (Bytes × Stage)
  | .coins pid e => do
    need (O.verdict e = true) .Refused
    match ← ends (O.step e (← get)) with
    | .ok (.inr c) => K.plant O pid c fresh
    | .ok (.inl _) => throw .Refused
    | .error a => throw a
  | _ => throw .Refused
def readRoots (p : Place Γ) : P Roots := do
  let κ ← (List.range (min K.blocks Γ.turns)).mapM fun n => if Γ.Active n p then signed (kappaWidths Γ) else pure []
  pure (κ, ← (List.range K.blocks).mapM fun b => if Γ.Active b p then take 64 else pure (.replicate 64 0))
def rootsLength (p : Place Γ) : ℕ := ((kappaWidths Γ).sum + 7) / 8 * ((List.range (min K.blocks Γ.turns)).filter (Γ.Active · p)).length +
  64 * ((List.range K.blocks).filter (Γ.Active · p)).length
def toss : Stage → P (Bytes × Stage)
  | .rooted x own => do
    let m ← (List.finRange _).mapM fun p => do
      let b ← if p = K.j then pure own else take (K.rootsLength p)
      pure (b, ← within b (K.readRoots p))
    done
    let lst := digest cshake "pingo/list" (x.pid :: m.map (·.1))
    let y := Γ.places.point (fun U => drawF (K.ofSet "pingo/toss" lst U) 0) K.j
    pure (putF y, .tossed x lst y (m.map (·.2)))
  | _ => throw .Refused
def ready : Stage → P (Bytes × Stage)
  | .tossed x lst y m => do
    let sent ← get
    let a ← many (Γ.row.f + 1) element'
    done
    need (Seeds.Passes (f := Γ.row.f) Γ.places (fun k => a[k.val]!) K.j y) .Test
    pure ([], .ready x (turnName lst x.digest x.coins sent) m)
  | _ => throw .Refused
/-- A step that fails or comes out of turn ends the pool. -/
def pooling (f : Stage → P (Bytes × Stage)) (request : Bytes) (s : Stage) : Option (Except Abort Bytes × Stage) :=
  (f s request).run.map fun | .ok r => (.ok r.1.1, r.1.2) | .error e => (.error e, .ended)

/-! ## The steps of a block -/
variable (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ)

def commit (fresh : Bytes) : Block → P (Bytes × Block)
  | .rooted seed leaves => do
    done
    let _ ← orElse .Refused (K.part (b % Γ.turns))
    let _ ← orElse .Refused (K.slot b)
    let fixed ← ends (K.fixes O x.pid b seed)
    let f := K.draws x.pid b 5 fresh
    let sd := read f 0 48
    let nm := input x.pid [b, K.party K.j]
    let y ← ends (fixed.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
      let w ← O.twist tr b z.2 (K.party K.j)
      let l ← O.latent z.1.1 w f y.2
      let n ← O.nonce (b % Γ.turns) l.1 f l.2
      pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, l.1, n.1.1⟩, n.1.2)], n.2)) ([], 48))
    let cells := (y.1.flatMap (·.2)).mapIdx fun i c => (cellPad nm sd i + c) % 1024
    pure (commitment nm sd ++ putBits (.replicate cells.length 10) cells, .committed leaves (y.1.map (·.1)) sd (commitment nm sd))
  | _ => throw .Refused
def gate (other : Place Γ) (ct : Bytes) (idle keeper : Place Γ) : Bytes :=
  read (K.ofPair "pingo/gate" (input ct [K.party idle, K.party keeper]) other) 0 32
def reveal (ctx msg : Bytes) (y : Block) : P (Bytes × Block) := do
  need (ctx.length ≤ 255) .Refused
  let mu := Fips204.real.h (K.tr ++ format (ctx, msg)) 64
  let cms ← take (64 * Γ.row.active)
  match y with
  | .idle => do
    let sum ← take 64
    done
    let ct := content tr b mu cms sum
    pure (((List.finRange _).filter fun a => Keeps a).flatMap fun a => K.gate (Γ.seat K.j b a) ct K.j (Γ.seat K.j b a), .approved ct)
  | .committed leaves a sd cm => do
    let padded ← take (K.size * 1920)
    done
    let s ← orElse .Refused (K.slot b)
    need ((cms.drop (64 * s)).take 64 = cm) .Refused
    let ct := content tr b mu cms (sumName x.pid b padded)
    pure (((List.finRange _).filter fun p => K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p).foldl
      (fun sd p => covered ct (K.party p) (K.party K.j) (K.gate p ct p K.j) sd) sd, .bound leaves a ct mu cms padded)
  | _ => throw .Refused
/-- The model's score on the first words that are kept, if the pad has room. -/
def scoreOf (Γ : Family) (κ : Fin 128 → ℤ) (c : Pick) (l : Latent) (f : Flow) (i : ℕ) : Option (Option ℤ × ℕ) :=
  let y (t : Fin 256) := (c.c.val[t.val]!).val
  if ∑ t, Relation.spin y (Relation.whole κ) t ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2 then (dither f i).map fun u =>
    (some (Squares.scored (Scores.unitsOf Γ.row κ y fun t => (l.g.val[t.val]!).val) u.1.1 u.1.2.1 u.1.2.2), u.2) else some (none, i)
def score (fresh : Bytes) : Block → P (Bytes × Block)
  | .bound leaves a ct mu cms padded => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    let sds ← many Γ.row.active (take 48)
    done
    let cells ← liftM (m := ExceptT Abort Option) (ExceptT.mk (some
      (opened x.pid b (List.ofFn fun s => K.party (Γ.seat K.j b s)) cms padded sds)))
    let s ← orElse .Refused (K.slot b)
    let f := K.draws x.pid b 7 fresh
    let y ← a.zipIdx.foldlM (fun (y : List (Option (Pick × ℤ) × ℕ) × ℕ) z =>
      match if z.1.void then none else O.steer mu ((cells.drop (1536 * z.2)).take 1536) with
      | none => pure (y.1 ++ [(none, 0)], y.2)
      | some c => do
        let n ← ends (scoreOf Γ part.2 c z.1.latent f y.2)
        let v ← orElse .Own n.1
        pure (y.1 ++ [(some (c, v), (Coin.shown v (Coin.mask K.j (K.bit x.pid b z.2 s) : ℕ)).val)], n.2)) ([], 0)
    pure (y.1.flatMap (two ·.2), .scored leaves a ct (y.1.map (·.1)) (y.1.map (·.2)))
  | _ => throw .Refused
def attempt : P ℕ := do let k ← num; need (k < K.size) .Refused; pure k
def publicOf (c : Fin 256 → ℤ) (w : latent.Twist) (o : ℕ) : Relation.Public := ⟨c, O.matrix w, w.shift.val, o⟩
def prove : Block → P (Bytes × Block)
  | .scored leaves a ct picks sent => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    let k ← K.attempt
    let o ← many Γ.row.active score'
    done
    let s ← orElse .Refused (K.slot b)
    let (c, n) ← orElse .Refused picks[k]!
    need (o[s.val]! = sent[k]! ∧ K.Window x b k o) .Refused
    let w ← ends (O.twist tr b k (K.party K.j))
    let z ← orElse .Refused a[k]?
    let hash := (bytes c.c_tilde.val).take 48
    let P := publicOf O (fun i => (c.c.val[i.val]!).val) w sent[k]!
    let r := Relation.masks K.j (K.masks x.pid b ct k s)
    let val ← orElse .Own ((⟨part.2, fun t => leafOf z.fixed (.dir t), leafOf z.fixed .u, z.latent.rho.val, n, r.sums⟩ :
      Squares.Secrets).entries Γ.row P)
    let v := val.masked r
    need ((∀ e, Relation.Fits (e.size + Γ.row.extra) (v.leaf e)) ∧ ∀ e, Relation.Fits (e.size + Γ.row.extra) (v.later e)) .Own
    let masked := order (Sum.elim v.leaf v.later)
    let nm := input x.pid [b, K.party K.j]
    let proof := z.salt ++ (K.pathOf nm leaves k).flatMap List.ofFn ++ putSigned (entryWidths Γ) masked ++
      (folding Γ.row P (statement nm ct k hash) (val.map Int.cast) masked
        ((List.range 19).map fun i => value (without K.j (K.foldPieces ct k K.j i)))).flatMap putF
    pure (proof, .proved ⟨ct, k, hash, sent[k]!, proof, w, z.nonce⟩)
  | _ => throw .Refused
/-- The tests on the proof of slot a, and this signer's point of its check value. -/
def check (own : Option Proved) (ct : Bytes) (k : ℕ) (hash : Bytes) (o : ℕ) (a : Slot Γ) (proof : Bytes) : P F := do
  let p := Γ.seat K.j b a
  let (salt, path, masked, v) ← within proof do
    pure (← take 32, ← many K.depth (take 64), ← signed (entryWidths Γ), ← many 19 element')
  let nm := input x.pid [b, K.party p]
  need (climb (nodeOf nm) (2 ^ K.depth + k) (fix 64 (leafName nm k salt (masked.take 258))) (path.map (fix 64)) =
    pure (fix 64 (m[p.val]!).2[b]!)) .Test
  let w ← match if p = K.j then own else none with
    | some y => pure y.twist
    | none => do let w ← ends (O.twist tr b k (K.party p)); need (O.void w = false) .Test; pure w
  let sent : Sent := ⟨fun t => ((m[p.val]!).1[b % Γ.turns]!)[t.val]!, fun e => masked[e.index]!, fun e => masked[e.index]!⟩
  pure (checkPoint Γ.row (publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o) (statement nm ct k hash)
    (Relation.points Γ.places p (K.masks x.pid b ct k a) sent K.j) masked v
    ((List.range 19).map fun i => Γ.places.point (without p (K.foldPieces ct k p i)) K.j))
def proofLength : ℕ := 32 + 64 * K.depth + ((entryWidths Γ).sum + 7) / 8 + 32 * 19
def answer (y : Block) : P (Bytes × Block) := do
  let (ct, own) ← match y with
    | .approved ct => pure (ct, none)
    | .proved p => pure (p.ct, some p)
    | _ => throw .Refused
  let request ← get
  let k ← K.attempt
  let hash ← take 48
  let o ← many Γ.row.active score'
  let proofs ← (List.finRange _).mapM fun a => match if Γ.seat K.j b a = K.j then own else none with
    | some p => do need (k = p.k ∧ hash = p.hash ∧ o[a.val]! = p.sent) .Refused; pure p.proof
    | none => take K.proofLength
  done
  need (K.Window x b k o) .Refused
  let view := folds Γ.row.active (.view (ct :: request.take (50 + 2 * Γ.row.active) :: proofs))
  let vw := List.ofFn view.1
  let Δ ← (List.finRange _).mapM fun a => K.check O x tr m b own ct k hash o[a.val]! a proofs[a.val]!
  let key (a : Slot Γ) (U : Sets Γ.row.T Γ.row.f) := drawF (K.ofSet "pingo/key" vw U) (32 * a)
  let parts := ((List.finRange _).filter fun a => Keeps a).flatMap fun a => putF (Seeds.part Γ.places (Γ.seat K.j b a) (key a)
    (fun U => drawF (K.ofSet "pingo/blind" vw U) (32 * a)) (across K.j fun p => drawF (K.ofPair "pingo/pad" vw p) (32 * a)) K.j
    (Folding.total view.2 fun a => Δ[a.val]!))
  match own with
  | none => pure (parts, .used)
  | some p => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    let lock := (K.slot b).elim 0 fun s => vector (lockOf vw (K.party K.j) (value (without K.j (key s)))) 0
    let z := Seeds.response (Γ.actives b) (Γ.keepers b) (across K.j fun l => vector (K.ofPair "pingo/mask" vw l) 0) lock
      (p.nonce + Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) part.1) K.j
    pure (parts ++ putBits (.replicate 1280 23) (List.ofFn fun i => (z i).val), .used)
end Signer

/-- A request names a block of a ready pool, or it changes nothing. The step uses the block's state up, whatever its result. -/
def blocking (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)) (request : Bytes) :
    Stage → Option (Except Abort Bytes × Stage)
  | .ready x tr m => let b := number (request.take 2)
    if request.length < 2 then some (.error .Malformed, .ready x tr m) else if x.blocks.length ≤ b then some (.error .Refused, .ready x tr m)
    else (f x tr m b x.blocks[b]! (request.drop 2)).run.map fun
      | .ok r => (.ok r.1.1, .ready { x with blocks := x.blocks.set b r.1.2 } tr m)
      | .error e => (.error e, .ready { x with blocks := x.blocks.set b .used } tr m)
  | s => some (.error .Refused, s)
/-- The approval names the key, the signer set in the key's order and the party of K. -/
def Signer.For (K : Signer Γ) (kid : Bytes) (set : List ℕ) (party : ℕ) : Prop := kid = K.kid ∧ set = List.ofFn K.party ∧ party = K.party K.j
/-- Reveal on an approval. One for another key, set or party is refused, and nothing changes. -/
def Signer.revealFor (K : Signer Γ) (kid : Bytes) (set : List ℕ) (party : ℕ) (ctx msg request : Bytes) (s : Stage) :
    Option (Except Abort Bytes × Stage) :=
  if K.For kid set party then blocking (fun y tr _ b => K.reveal y tr b ctx msg) request s else some (.error .Refused, s)
/-- The step on an approval that names a description by its digest did. own is the digest that the group of the key holds. Another digest is
refused, and nothing changes. -/
def described {σ : Type} (own did : Bytes) (step : σ → Option (Except Abort Bytes × σ)) (s : σ) : Option (Except Abort Bytes × σ) :=
  if did = own then step s else some (.error .Refused, s)
/-- Work ahead is refused on a used block and the second time, and close uses a block up. -/
def ahead (b : ℕ) : Stage → Except Abort Unit × Stage
  | .ready x tr m => if b < x.blocks.length ∧ x.blocks[b]! ≠ .used ∧ x.ahead[b]! = false then
      (.ok (), .ready { x with ahead := x.ahead.set b true } tr m) else (.error .Refused, .ready x tr m)
  | s => (.error .Refused, s)
def close (b : ℕ) : Stage → Stage
  | .ready x tr m => .ready { x with blocks := x.blocks.set b .used } tr m
  | s => s

end Refine.Pingo
