import Refine.Pingo.Statement.Steps
import Refine.PingoHelped.Statement.Rows
/-! # The steps of a signer on bytes

Section 6 of specs/glaze-helped.md, written on requests and replies as bytes, in the form of Refine.Pingo.Statement.Steps. Reading, streams,
masks of kappa and leaves, gates, the states and the steps start, coins and ready are taken from there. The steps that read turns, slots
or approvers stand here. The state approved is that of an idle signer in either role that has sent its gates. No game has this form, and
the departures listed there hold here too. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Shared Sent)
open glaze.latent (Latent)
open pingo (latent.Fixed)
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths scoreOf publicOf)
variable {Γ : Family}

/-- What a signer holds for one signer set. S lists the parties by place. named says that a pool has one named active set, which takes the
first places, online that the key is one for helpers online, and free that holders outside the signer set may approve. link holds the pair
keys by party. -/
structure Signer (Γ : Family) extends Refine.Pingo.Signer Γ where
  (named online free : Bool)
  approvers : ℕ
  link : Party Γ → Bytes

/-- The content of a block, which names the approvers V, and the approval key of one holder for another. -/
def content (tr : Bytes) (b : ℕ) (mu : Bytes) (V : ℕ) (cms sum : Bytes) : Bytes :=
  digest cshake "pingo/helped-content" [tr, two b, mu, le 8 V, cms, sum]
def approvalKey (pair kid mu : Bytes) (giver keeper : ℕ) : Bytes :=
  read (stream cshake "pingo/helped-approval" [pair, kid, mu, two giver, two keeper]) 0 32
/-- mu of pure ML-DSA, for a context of at most 255 bytes. -/
def muOf (tr ctx msg : Bytes) : Option Bytes := if ctx.length ≤ 255 then some (Fips204.real.h (tr ++ format (ctx, msg)) 64) else none

namespace Signer
variable (K : Signer Γ) (O : Outside)

/-! ## Sets, turns and slots -/

/-- The signer set in rising order, and the named active signers. -/
def signers : List ℕ := (List.range Γ.row.N).filter fun i => ∃ p, K.party p = i
def active : List ℕ := if K.named then (List.ofFn K.party).take Γ.row.active else []
def turns : ℕ := if K.named then 1 else Γ.turns
def turn (b : ℕ) : ℕ := b % K.turns
def seat (b : ℕ) (a : Slot Γ) : Place Γ := Γ.seat K.j (K.turn b) a
def Active (b : ℕ) (p : Place Γ) : Prop := Γ.Active (K.turn b) p
/-- The slot of this signer in block b. -/
def slot (b : ℕ) : Option (Slot Γ) := (List.finRange _).find? fun a => K.seat b a = K.j
/-- The model's masksOf and foldsOf, for the signer in slot a of block b. -/
def masks (pid : Bytes) (b : ℕ) (ct : Bytes) (k : ℕ) (a : Slot Γ) : Shared (Sets Γ.row.T Γ.row.f → ℤ) := let p := K.seat b a
  ⟨fun t => K.kappaPieces pid (K.turn b) p t, K.leafPieces pid b p,
    fun e U => piece (K.ofSet "pingo/late" (input ct [k, K.party p]) U) (sizes.drop 258) (e.index - 258),
    fun l U => (K.bit pid b k a l U).toNat⟩

/-! ## The steps of a pool -/

/-- The masked kappa of each own turn, and the root of each own block. -/
def plant (pid : Bytes) (coins : List ℕ × Bytes) (fresh : Bytes) : P (Bytes × Stage) := do
  let κ ← (List.range (min K.blocks K.turns)).mapM fun n => if K.Active n K.j then do
      let part ← orElse .Refused (K.part n)
      let v (t : Fin 128) := part.2 t + value (without K.j (K.kappaPieces pid n K.j t))
      need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) .Own
      pure (putSigned (kappaWidths Γ) (List.ofFn v))
    else pure []
  let y ← (List.range K.blocks).mapM fun b => if K.Active b K.j then do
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
  let κ ← (List.range (min K.blocks K.turns)).mapM fun n => if K.Active n p then signed (kappaWidths Γ) else pure []
  pure (κ, ← (List.range K.blocks).mapM fun b => if K.Active b p then take 64 else pure (.replicate 64 0))
def rootsLength (p : Place Γ) : ℕ := ((kappaWidths Γ).sum + 7) / 8 * ((List.range (min K.blocks K.turns)).filter (K.Active · p)).length +
  64 * ((List.range K.blocks).filter (K.Active · p)).length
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

/-! ## The steps of a block -/
variable (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ)

def commit (fresh : Bytes) : Block → P (Bytes × Block)
  | .rooted seed leaves => do
    done
    let _ ← orElse .Refused (K.part (K.turn b))
    let _ ← orElse .Refused (K.slot b)
    let fixed ← ends (K.fixes O x.pid b seed)
    let f := K.draws x.pid b 5 fresh
    let sd := read f 0 48
    let nm := input x.pid [b, K.party K.j]
    let y ← ends (fixed.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
      let w ← O.twist tr b z.2 (K.party K.j)
      let l ← O.latent z.1.1 w f y.2
      let n ← O.nonce (K.turn b) l.1 f l.2
      pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, l.1, n.1.1⟩, n.1.2)], n.2)) ([], 48))
    let cells := (y.1.flatMap (·.2)).mapIdx fun i c => (cellPad nm sd i + c) % 1024
    pure (commitment nm sd ++ putBits (.replicate cells.length 10) cells, .committed leaves (y.1.map (·.1)) sd (commitment nm sd))
  | _ => throw .Refused
/-- (A2): the word V names T_0 holders, all of them signers unless the key is open. -/
def Admits (V : ℕ) : Prop := (∀ i, V.testBit i → if K.free then i < Γ.row.N else i ∈ K.signers) ∧ ((List.range 64).filter V.testBit).length = K.approvers
/-- Party i is an idle signer, or an approver outside the signer set. -/
def Waits (V : ℕ) (i : Party Γ) : Prop := (V.testBit i ∨ i.val ∈ K.signers) ∧ ¬ ∃ a, K.S (K.seat b a) = i
/-- The gate of i for this keeper, or its approval key if it is no signer. -/
def opener (ct mu : Bytes) (i : Party Γ) : Bytes := match (List.finRange _).find? fun p => K.S p = i with
  | some p => K.gate p ct p K.j
  | none => approvalKey (K.link i) K.kid mu i (K.party K.j)
/-- mu is the own one at an approver, and the last 64 bytes at a helper. -/
def message (approves : Bool) (own : Option Bytes) : P Bytes := do
  let mu ← if approves then orElse .Refused own else take 64
  done
  pure mu
def reveal (approves : Bool) (own : Option Bytes) (y : Block) : P (Bytes × Block) := do
  let V ← number <$> take 8
  need (K.Admits V ∧ V.testBit (K.party K.j) = approves) .Refused
  let cms ← take (64 * Γ.row.active)
  match y with
  | .idle => do
    let sum ← take 64
    let mu ← message approves own
    let ct := content tr b mu V cms sum
    pure (((List.finRange _).filter fun a => Keeps a).flatMap fun a => K.gate (K.seat b a) ct K.j (K.seat b a), .approved ct)
  | .committed leaves a sd cm => do
    let padded ← take (K.size * 1920)
    let mu ← message approves own
    let s ← orElse .Refused (K.slot b)
    need ((cms.drop (64 * s)).take 64 = cm) .Refused
    let ct := content tr b mu V cms (sumName x.pid b padded)
    pure (((List.finRange _).filter fun i => Keeps s ∧ K.Waits b V i).foldl
      (fun sd i => covered ct i.val (K.party K.j) (K.opener ct mu i) sd) sd, .bound leaves a ct mu cms padded)
  | _ => throw .Refused
def score (fresh : Bytes) : Block → P (Bytes × Block)
  | .bound leaves a ct mu cms padded => do
    let part ← orElse .Refused (K.part (K.turn b))
    let sds ← many Γ.row.active (take 48)
    done
    let cells ← liftM (m := ExceptT Abort Option) (ExceptT.mk (some
      (opened x.pid b (List.ofFn fun s => K.party (K.seat b s)) cms padded sds)))
    let s ← orElse .Refused (K.slot b)
    let f := K.draws x.pid b 7 fresh
    let y ← a.zipIdx.foldlM (fun (y : List (Option (Refine.Pingo.Pick × ℤ) × ℕ) × ℕ) z =>
      match if z.1.void then none else O.steer mu ((cells.drop (1536 * z.2)).take 1536) with
      | none => pure (y.1 ++ [(none, 0)], y.2)
      | some c => do
        let n ← ends (scoreOf Γ part.2 c z.1.latent f y.2)
        let v ← orElse .Own n.1
        pure (y.1 ++ [(some (c, v), (Coin.shown v (Coin.mask K.j (K.bit x.pid b z.2 s) : ℕ)).val)], n.2)) ([], 0)
    pure (y.1.flatMap (two ·.2), .scored leaves a ct (y.1.map (·.1)) (y.1.map (·.2)))
  | _ => throw .Refused
def prove : Block → P (Bytes × Block)
  | .scored leaves a ct picks sent => do
    let part ← orElse .Refused (K.part (K.turn b))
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
  let p := K.seat b a
  let (salt, path, masked, v) ← within proof do
    pure (← take 32, ← many K.depth (take 64), ← signed (entryWidths Γ), ← many 19 element')
  let nm := input x.pid [b, K.party p]
  need (climb (nodeOf nm) (2 ^ K.depth + k) (fix 64 (leafName nm k salt (masked.take 258))) (path.map (fix 64)) =
    pure (fix 64 (m[p.val]!).2[b]!)) .Test
  let w ← match if p = K.j then own else none with
    | some y => pure y.twist
    | none => do let w ← ends (O.twist tr b k (K.party p)); need (O.void w = false) .Test; pure w
  let sent : Sent := ⟨fun t => ((m[p.val]!).1[K.turn b]!)[t.val]!, fun e => masked[e.index]!, fun e => masked[e.index]!⟩
  pure (checkPoint Γ.row (publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o) (statement nm ct k hash)
    (Relation.points Γ.places p (K.masks x.pid b ct k a) sent K.j) masked v
    ((List.range 19).map fun i => Γ.places.point (without p (K.foldPieces ct k p i)) K.j))
def answer (y : Block) : P (Bytes × Block) := do
  let (ct, own) ← match y with
    | .approved ct => pure (ct, none)
    | .proved p => pure (p.ct, some p)
    | _ => throw .Refused
  let request ← get
  let k ← K.attempt
  let hash ← take 48
  let o ← many Γ.row.active score'
  let proofs ← (List.finRange _).mapM fun a => match if K.seat b a = K.j then own else none with
    | some p => do need (k = p.k ∧ hash = p.hash ∧ o[a.val]! = p.sent) .Refused; pure p.proof
    | none => take K.proofLength
  done
  need (K.Window x b k o) .Refused
  let view := folds Γ.row.active (.view (ct :: request.take (50 + 2 * Γ.row.active) :: proofs))
  let vw := List.ofFn view.1
  let Δ ← (List.finRange _).mapM fun a => K.check O x tr m b own ct k hash o[a.val]! a proofs[a.val]!
  let key (a : Slot Γ) (U : Sets Γ.row.T Γ.row.f) := drawF (K.ofSet "pingo/key" vw U) (32 * a)
  let parts := ((List.finRange _).filter fun a => Keeps a).flatMap fun a => putF (Seeds.part Γ.places (K.seat b a) (key a)
    (fun U => drawF (K.ofSet "pingo/blind" vw U) (32 * a)) (across K.j fun p => drawF (K.ofPair "pingo/pad" vw p) (32 * a)) K.j
    (Folding.total view.2 fun a => Δ[a.val]!))
  match own with
  | none => pure (parts, .used)
  | some p => do
    let part ← orElse .Refused (K.part (K.turn b))
    let lock := (K.slot b).elim 0 fun s => vector (lockOf vw (K.party K.j) (value (without K.j (key s)))) 0
    let z := Seeds.response (Γ.actives (K.turn b)) (Γ.keepers (K.turn b)) (across K.j fun l => vector (K.ofPair "pingo/mask" vw l) 0) lock
      (p.nonce + Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) part.1) K.j
    pure (parts ++ putBits (.replicate 1280 23) (List.ofFn fun i => (z i).val), .used)

/-- The approval names the key, the signer set and the party of K. -/
def For (kid : Bytes) (set : List ℕ) (party : ℕ) : Prop := kid = K.kid ∧ set = K.signers ∧ party = K.party K.j
/-- Reveal at an approver. An approval for another key, set or party is refused, and nothing changes. -/
def approve (kid : Bytes) (set : List ℕ) (party : ℕ) (ctx msg request : Bytes) (s : Stage) : Option (Except Abort Bytes × Stage) :=
  if K.For kid set party then blocking (fun y tr _ b => K.reveal y tr b true (muOf K.tr ctx msg)) request s else some (.error .Refused, s)
/-- Reveal at a helper. -/
def help (request : Bytes) (s : Stage) : Option (Except Abort Bytes × Stage) := blocking (fun y tr _ b => K.reveal y tr b false none) request s
/-- The request of Name. -/
def request (blocks size : ℕ) : Bytes := Refine.Pingo.request K.signers blocks size ++ K.active.flatMap two
/-- Name reads the layout, and opens a pool if the request names the sets of the key and a layout that the caller allows. -/
def opens (most : ℕ × ℕ) (fresh : Bytes) : P (Bytes × (ℕ × ℕ) × Stage) := do
  let request ← get
  let _ ← take (2 * Γ.row.T)
  let blocks ← num
  let size ← num
  let _ ← take (2 * K.active.length)
  done
  need (request = K.request blocks size ∧ K.online ∧ 0 < blocks * size ∧ blocks * size ≤ 2 ^ 16 ∧ blocks ≤ most.1 ∧ size ≤ most.2) .Refused
  let x := read (stream cshake "pingo/fresh" [fresh]) 0 32
  pure (x, (blocks, size), .named request x)
end Signer

end Refine.PingoHelped
