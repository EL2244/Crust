import Nunatak.Engine.Statement.Real
import Common.Channels.Statement
/-! # The simulator and the claims of the engine

**The simulator.** A forger of `Statement.Protocol`'s game, with ideal preprocessing, that runs a forger of the real game once
(`sim`). It plays the honest parties with the engine's own code (`Statement.Real.engine`) over a *planted* hook
(`Hook.planted`), with its own random oracles, uniform seeds for the pairs whose keys the adversary lacks, and the named
keys of a corrupt party. The seed of the key that `P*` lacks is planted:

* If `P*` is a corrupt signer, when the name oracle first names a well-formed request in whose roles `P*` is a signer, the
  simulator asks the ideal
  preprocessing for a batch with these roles (with the keys that `P*` holds), a nonce for each fresh nonce (with `P*`'s
  pieces) and an attempt for each attempt (with `P*`'s pieces, `η` and keys). It then draws the hidden piece of each fresh
  nonce uniformly among those that give the rounding `g` that the ideal preprocessing showed, the hidden piece of each attempt
  uniformly, and the hidden `η` so that the masked high bits are the `ŵ₁` that it showed; and it sets the hidden seed's keys
  of the tags on `P*`'s values so that the honest dealer's tags are those that the ideal preprocessing gave `P*`. Every other
  value of the seed is uniform. The simulator plants at the oracle's first name for each well-formed request in whose roles
  `P*` is a signer, whoever hashes it, so it starts one ideal batch for each such request; it reads the forger's queries to
  the name oracle, so the claims are for classical queries.
* If `P*` is the dealer, or no party is corrupt, the seed is uniform, and the simulator asks the ideal preprocessing for the
  batch, its nonces and its attempts only when the batch joins signing, with `P*`'s values and, from a corrupt dealer, the
  tags that each honest signer took.

A step of signing goes to the ideal preprocessing's game under the number of its attempt there.

**The claims.** `Realizes`: a forger of the real game wins at most as often as the simulator wins `Statement.Protocol`'s game, up to
the PRF under the keys that the adversary lacks (`prfMany` of `Common.Channels`, whose solvers run the real game once with
those keys' seeds as calls), and the chance of a slip in the real game with random seeds (`Bad`): two honest runs' fresh bytes
meet; a name clashes; a key that the honest parties use of a hidden seed meets another or one of the forger's; a signer takes a
part of the honest dealer that it did not give, or a false coin of its own proof; or a run is delivered with a false relation
of a corrupt dealer's or signer's proof. The link between two honest signers is ideal in all these games (`Statement.Wire`
states that the design's link realizes it). `Statement.Bound.BadBound` bounds that chance by the counts of a forger's asks
and calls, kind by kind. `Unforgeable` and `StrongUnforgeable` join these with `Statement.Protocol`'s claims. A run in which
a slip came counts as won in the games (`Statement.Real.gameBody`), and the claims pay for it. `Statement.Closed` joins all
terms in one claim, under KMAC and by counts.

**The PRF term.** `prfMany` asks `Fpr` to look uniform as one record for each key and name. In the design some fields read one
stream (`halves` and `halvesB` the adder's; `padOne` and each `padTwo` the dealer's), so the design's `F` is not uniform as one
record. The step from the PRF of KMAC on labelled streams, with the code's readers, to this term for the games' reads is
`Statement.Labels`'s claim `Labelled` (proved): the term is at most KMAC's PRF term on labelled streams plus `N/2^304` for `N`
asks that read seeds, since the games read one reading of each stream at each key and name.

**Costs.** The simulator and the solvers draw whole records: a seed is about `2^35` bits (mostly the `padTwo` pads by counts), and
an answer of the coin or weights oracle `2^24` field elements. The simulator draws a seed and makes up to 129 asks of the
ideal game at each name that it plants. So the reductions cost up to about `2^35` times the forger's calls, if tables and
lists are read as indexed ones and a call tests only its new entries for slips; drawing fields as they are read would cut this, and is not done.

**What is not covered.** As in `Statement.Real`. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local bit)
open Common.Regularity
open scoped BigOperators

variable {F M}
/-- The simulator's state: its random oracles, the seeds of the hidden keys by pair and name, for each planted batch its index and those of its
fresh nonces and attempts in the ideal preprocessing, the count of ideal batches, nonces and attempts so far, the ideal number
of each attempt that joined signing, in order, and the hidden seeds read so far with their keys. -/
structure SimState (F : Field₂) (M : EtaMac) where
  (ro : (x : Call F M) → Option (Call.Reply F M x)) (seeds : Party × Sid → Option (Seed F M))
  (planted : List (Sid × ℕ × List ℕ × List ℕ)) (counts : ℕ × ℕ × ℕ) (attempts : List ℕ) (readSeeds : List (Party × Sid))
  (hiddenKeys : List B32)
/-- The empty state. -/
def SimState.init : SimState F M := ⟨fun _ => none, fun _ => none, [], (0, 0, 0), [], [], []⟩

/-- The ideal record of a planted batch. -/
def SimState.plantOf (z : SimState F M) (sd : Sid) : Option (ℕ × List ℕ × List ℕ) := (z.planted.find? (·.1 = sd)).map (·.2)

section Plant
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable (W : World) (c : Corruption) (a : Rho × Mat)
/-- A program of the simulator: it calls the world's oracles and asks the ideal game. -/
abbrev SimProg := Prog (W.Q ⊕ Protocol.Ask M) (Two W.R Protocol.Ask.Reply)
/-- One ask of the ideal game. -/
def askIdeal (x : Protocol.Ask M) : SimProg (M := M) W x.Reply := call (R := Two W.R Protocol.Ask.Reply) (Sum.inr x)
/-- The masks `K_k` of the key tags under the matrix `χ` that give the tags `U` on the piece `s` of the key. -/
def keyMasks (χ : Chi) (s : ModPair) (U : Fin 256 → Tag) : Fin 256 → Tag := fun k => U k - applyChi χ (keyPart (Pi.single k 1) s)
/-- The one-time key of an attempt, under `χ` and a given `Δ`, that gives the tags `T` on the values `v` and `η`. -/
def keyFor (χ : Chi) (v : ModPair) (η : Eta) (T : AttemptTags M) (Δ : M.F) : AttemptKey M :=
  (T.1 - applyChi χ (v.1, 0), T.2.1 - applyChi χ (0, v.2), Δ, T.2.2 - ∑ j, M.encode η j * Δ ^ (j.val + 1))
/-- The signer that `P*` is in the roles, if it is one. -/
def signerOf (c : Corruption) (roles : Roles) : Option Signer :=
  if c.role roles = 1 then some 0 else if c.role roles = 2 then some 1 else none
/-- **Planting** the hidden seed of a batch for its own request `rq` with name `sd`, when `P*` is a corrupt signer
(the file's doc). `known K` is the seed of piece `K` at a name, for the pieces that `P*` holds, and `hidden` that of the
hidden piece at earlier names (planted or uniform). -/
def plant (rq : Request) (sd : Sid) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) (pieceN : Party → ModPair)
    (z : SimState F M) : SimProg (M := M) W (Seed F M × SimState F M) := do
  let roles := rq.plan.roles
  let J := lackedBy (c.role roles)
  let i := (signerOf c roles).getD 0
  let K := pieceOf i
  let seedK (L : Piece) := known L sd
  let (nb, nn, na) := z.counts
  -- The batch, with the keys that P* holds, and the key tags that it shows P*.
  let keysP : Signer → BatchKey := fun j => (seedK (verifierPiece j)).batchKey
  let U := ((← askIdeal W (.batch roles keysP 0)) : Option (Fin 256 → Tag)).getD 0
  let χ ← sample (unif Chi)
  let base ← sample (unif (Seed F M))
  -- Fresh nonces: the hidden piece in the fiber of the rounding shown.
  let nonceVals ← (List.range rq.plan.fresh).mapM fun k => do
    let X : Piece → NoncePiece := fun L => if L = J then 0 else (seedK L).nonce (toCap k)
    let g := ((← askIdeal W (.nonce nb X)) : Option (Vec 5 (ZMod 8))).getD 0
    pure (← sample (given (unif NoncePiece) fun x => gOf (update X J x) = g))
  let nonceHid (k : Fin cap) : NoncePiece := nonceVals.getD k.val 0
  let pieces (j : ℕ) : Piece → NoncePiece := fun L =>
    if L = J then (if j < rq.plan.fresh then nonceHid (toCap j) else
      match rq.plan.oldAt j with | some x => (hidden x.1).nonce x.2 | none => 0)
    else noncePiece (known L) sd rq.plan j
  let gOfPlace (j : ℕ) : Vec 5 (ZMod 8) := gOf (pieces j)
  -- Attempts: the hidden piece uniform, the hidden η fitting the ŵ₁ shown, the key fitting P*'s tags.
  let attList ← (List.range rq.plan.attempts.length).foldlM (fun (acc : List (AttemptPiece × Eta × AttemptKey M × Option ℕ) × ℕ) t => do
    let j := rq.plan.placeOf t
    let nIdx : Option ℕ := if j < rq.plan.fresh then some (nn + j) else
      (rq.plan.oldAt j).bind fun x => (z.plantOf x.1).bind fun p => p.2.1[x.2.val]?
    let P : Piece → AttemptPiece := fun L => if L = J then 0 else (seedK L).attempt (toCap t)
    let eta : Signer → Eta := fun j' => if pieceOf j' = J then 0 else (seedK (pieceOf j')).eta (toCap t)
    let keys : Signer → AttemptKey M := fun j' => (seedK (verifierPiece j')).attemptKey (toCap t)
    let p ← sample (unif AttemptPiece)
    let Δ ← sample (unif M.F)
    let uniform := (acc.1 ++ [(p, base.eta (toCap t), base.attemptKey (toCap t), none)], acc.2)
    match nIdx with
    | none => pure uniform
    | some n => do
      -- The ideal game appends the attempt exactly when it answers, since P* is a corrupt signer.
      match ← askIdeal W (.prepare nb n P eta keys 0) with
      | none => pure uniform
      | some (w1h, T) =>
        let X := pieces j
        let P' := update P J p
        let w1 := w1Of (x's a.2 X (fun L => maskImage a.2 (P' L)) fun L => dither'Of (P' L))
        let other := if J = 0 then eta 1 else eta 0
        let v : ModPair := (xi (X K), xi' a.2 0 K (X K) (P K))
        pure (acc.1 ++ [(p, w1h - w1 - other, keyFor χ v (eta i) T Δ, some acc.2)], acc.2 + 1)) ([], na)
  let attVals := attList.1
  let s : Seed F M := { base with
    nonce := fun k => if k.val < rq.plan.fresh then nonceHid k else base.nonce k,
    attempt := fun t => if t.val < rq.plan.attempts.length then (attVals.getD t.val (0, 0, 0, none)).1 else base.attempt t,
    eta := fun t => if t.val < rq.plan.attempts.length then (attVals.getD t.val (0, 0, 0, none)).2.1 else base.eta t,
    batchKey := (χ, keyMasks χ (keyPieceAt pieceN roles K) U),
    attemptKey := fun t => if t.val < rq.plan.attempts.length then (attVals.getD t.val (0, 0, 0, none)).2.2.1 else base.attemptKey t }
  pure (s, { z with
    seeds := update z.seeds (c.party, sd) (some s)
    planted := z.planted ++ [(sd, nb, (List.range rq.plan.fresh).map (nn + ·), attVals.map fun v => v.2.2.2.getD 0)]
    counts := (nb + 1, nn + rq.plan.fresh, attList.2) })

/-- The ideal records of a batch that joins signing when `P*` is the dealer or no party is corrupt: the simulator asks now for
the batch, its nonces and its attempts, with `P*`'s values and, from a corrupt dealer, the tags that each honest signer took.
It answers the ideal indices of the fresh nonces and of the attempts. -/
def late (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (zr : RState F M) (z : SimState F M) :
    SimProg (M := M) W (SimState F M × List ℕ × List ℕ) := do
  let roles := rq.plan.roles
  let J := lackedBy (c.role roles)
  let seedK (L : Piece) := seedP L sd
  let runOf (i : Signer) := zr.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = roles (roleOf i)
  let partOf (i : Signer) := ((runOf i).bind (·.st.part)).bind (Part.tags F M)
  let (nb, nn, na) := z.counts
  let keysP : Signer → BatchKey := fun j => (seedK (verifierPiece j)).batchKey
  let _ ← askIdeal W (.batch roles keysP fun i => ((partOf i).map (·.1)).getD 0)
  let _ ← (List.range rq.plan.fresh).mapM fun k =>
    askIdeal W (.nonce nb fun L => if L = J then 0 else (seedK L).nonce (toCap k))
  let nonceIdx (j : ℕ) : ℕ := if j < rq.plan.fresh then nn + j else
    (((rq.plan.oldAt j).bind fun x => zr.indexOf (x.1, x.2.val))).getD 0
  let _ ← (List.range rq.plan.attempts.length).mapM fun t =>
    askIdeal W (.prepare nb (nonceIdx (rq.plan.placeOf t))
      (fun L => if L = J then 0 else (seedK L).attempt (toCap t))
      (fun j => if pieceOf j = J then 0 else (seedK (pieceOf j)).eta (toCap t))
      (fun j => (seedK (verifierPiece j)).attemptKey (toCap t))
      (fun i => ((partOf i).map fun tg => tg.2 (toCap t)).getD 0))
  pure ({ z with counts := (nb + 1, nn + rq.plan.fresh, na + rq.plan.attempts.length) },
    (List.range rq.plan.fresh).map (nn + ·), (List.range rq.plan.attempts.length).map (na + ·))
/-- The ideal form of a step of signing, under the ideal number of its attempt. -/
def toIdeal (n : ℕ → Option ℕ) : Protocol.Ask M → Option (Protocol.Ask M)
  | .step1 j m => (n j).map (.step1 · m) | .step2 j m x => (n j).map (.step2 · m x) | .step3 j x => (n j).map (.step3 · x)
  | .step4 j x => (n j).map (.step4 · x) | .step5 j x => (n j).map (.step5 · x) | .close j => (n j).map .close
  | .skip j x => (n j).map (.skip · x) | .abandon p => some (.abandon p)
  | _ => none
/-- An answer of the ideal game to the translated step, as an answer to the step. -/
def fromIdeal : (x : Protocol.Ask M) → (y : Protocol.Ask M) → y.Reply → Option x.Reply
  | .step1 .., .step1 .., r => some r | .step2 .., .step2 .., r => some r | .step3 .., .step3 .., r => some r
  | .step4 .., .step4 .., r => some r | .step5 .., .step5 .., r => some r | .close .., .close .., r => some r
  | .skip .., .skip .., r => some r | .abandon .., .abandon .., r => some r
  | _, _, _ => none
/-- A refusal, as an answer to any ask: what signing answers for an attempt that it does not hold. -/
def refuse : (x : Protocol.Ask M) → x.Reply
  | .batch .. | .nonce .. | .prepare .. | .step1 .. | .step2 .. | .step3 .. | .step4 .. | .step5 .. | .skip .. => none
  | .close .. | .abandon .. => ()
/-- Reads the seed of a hidden pair at a name, drawing it uniformly the first time if it was not planted; at the name of its
own request it notes the keys that the honest parties use. -/
def drawHidden (p : Party) (rq : Option Request) (sd : Sid) (z : SimState F M) :
    SimProg (M := M) W (Seed F M × SimState F M) := do
  let (v, z) ← match z.seeds (p, sd) with
    | some v => pure (v, z)
    | none => (fun v => (v, { z with seeds := update z.seeds (p, sd) (some v) })) <$> sample (unif (Seed F M))
  -- The keys that the honest parties use of a hidden seed count from its first read at its own name, planted or not.
  match rq with
  | some rq => pure (v, if (p, sd) ∈ z.readSeeds then z else
      { z with readSeeds := z.readSeeds ++ [(p, sd)], hiddenKeys := z.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v })
  | none => pure (v, z)
/-- An oracle call answered from a table, drawn as it is read. -/
def fromTable (T : (x : Call F M) → Option (Call.Reply F M x)) (q : Call F M) :
    SimProg (M := M) W (Call.Reply F M q × ((x : Call F M) → Option (Call.Reply F M x))) :=
  match T q with
  | some v => pure (v, T)
  | none => (fun v => (v, fun q' => if h : q' = q then some (h ▸ v) else T q')) <$> sample (ν F M q)
/-- **The planted hook** for corruption `c`, the public matrix, the named pieces `pieceN` and the named keys `key` (read
only for the pairs whose keys the adversary holds). The seeds of the hidden pairs are drawn as they are read; if `P*` is a
corrupt signer, the seed of the pair that it lacks is planted when the oracle first names a well-formed request in whose roles
`P*` is a signer, whoever asks. -/
def Hook.planted (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (pieceN : Party → ModPair) :
    Hook F M W (W.Q ⊕ Protocol.Ask M) (Two W.R Protocol.Ask.Reply) (SimState F M) where
  ora y z := match y with
    | .inl q => (·, z) <$> call (R := Two W.R Protocol.Ask.Reply) (Sum.inl q)
    | .inr q => do
      let (v, T) ← fromTable W z.ro q
      let z := { z with ro := T }
      match q, v with
      | .sid rq, sd =>
        if c.active ∧ (signerOf c rq.plan.roles).isSome ∧ rq.plan.Ok ∧ z.seeds (c.party, sd) = none then do
          let (_, z) ← plant W c a rq sd (fun L s' => Fpr (key (rq.plan.roles (lacking L))) s')
            (fun s' => (z.seeds (c.party, s')).getD (Classical.arbitrary _)) pieceN z
          pure (v, z)
        else pure (v, z)
      | _, _ => pure (v, z)
  hiddenKeys z := z.hiddenKeys
  src p rq sd z := if hiddenKey c p then drawHidden W p rq sd z else pure (Fpr (key p) sd, z)
  sign x z := match toIdeal (fun j => z.attempts[j]?) x with
    | some y => do let r ← askIdeal W y; pure ((fromIdeal x y r).getD (refuse x), z)
    | none => pure (refuse x, z)
  settle seedP rq sd zr z :=
    match z.plantOf sd with
    | some (_, nonces, atts) => pure ({ z with attempts := z.attempts ++ atts }, nonces)
    | none => do
      let (z, fresh, atts) ← late W c seedP rq sd zr z
      pure ({ z with attempts := z.attempts ++ atts }, fresh)
end Plant

/-! ## The simulator as a forger -/
section Forger
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (W : World) (c : Corruption)
/-- **The simulator**: a forger of `Statement.Protocol`'s game that runs the real game's forger once over the engine with the
planted hook. It keeps the public key from the first stage; the seeds of the pairs whose keys the adversary lacks are uniform
in it, as they are in the real game after the PRF. -/
def sim (Fpr : PairKey → Sid → Seed F M) (B : Forger F M W) : Protocol.Forger W M where
  σ := Key × (Party → ModPair) × (Party → PairKey) × B.σ
  first pk := do let (named, keys, x) ← B.first pk; pure (named, (pk, named, keys, x))
  rest y := do
    let ((m, σ), _) ← (B.rest y.2.2.2).serve (engine (Hook.planted W c y.1.1 Fpr y.2.2.1 y.2.1) y.1.1.2 c y.2.1)
      (RState.init F M, SimState.init)
    pure (m, σ)
end Forger

/-! ## The real game with the hidden keys' seeds left open, and with random seeds -/
section Open
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- The real hook with the seeds of the hidden keys left as calls. Its `hiddenKeys` is empty, as in the real hook. -/
def Hook.opened (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) :
    Hook F M W ((W.Q ⊕ Call F M) ⊕ Party × Sid) (Two (Two W.R (Call.Reply F M)) fun _ => Seed F M) (Protocol.State M) where
  ora y st := (·, st) <$> call (Sum.inl y)
  hiddenKeys _ := []
  src p _ sd st := if hiddenKey c p then (·, st) <$> call (R := Two (Two W.R (Call.Reply F M)) fun _ => Seed F M) (Sum.inr (p, sd))
    else pure (Fpr (key p) sd, st)
  sign x st := (Protocol.parties W c a s piece (.inr x) st).via fun y => call (Sum.inl (Sum.inl y))
  settle seedP rq sd z st := pure (records c a piece seedP rq sd z st)
/-- The calls of the opened engine, in the order of `openProg`'s program. -/
def reorder : (y : (W.Q ⊕ Call F M) ⊕ Party × Sid) →
    Prog ((W.Q ⊕ Party × Sid) ⊕ Call F M) (Two (Two W.R fun _ => Seed F M) (Call.Reply F M))
      (Two (Two W.R (Call.Reply F M)) (fun _ => Seed F M) y)
  | .inl (.inl y) => call (Sum.inl (Sum.inl y))
  | .inl (.inr y) => call (Sum.inr y)
  | .inr y => call (Sum.inl (Sum.inr y))
/-- A program of the world, in the opened game. -/
def liftO {α : Type} (p : W.Prog α) : Prog ((W.Q ⊕ Party × Sid) ⊕ Call F M) (Two (Two W.R fun _ => Seed F M) (Call.Reply F M)) α :=
  p.via fun y => call (Sum.inl (Sum.inl y))
/-- A program of the opened game, with the engine's oracles answered aside. -/
def openProg (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) :
    Prog (W.Q ⊕ Party × Sid) (Two W.R fun _ => Seed F M) Prop :=
  let body : Prog ((W.Q ⊕ Party × Sid) ⊕ Call F M) (Two (Two W.R fun _ => Seed F M) (Call.Reply F M)) Prop := do
    let a ← liftO W W.matrix; let s ← sample Stock.key
    let (named, keys, x) ← liftO W (B.first (a, image a.2 s))
    let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
    let key : Party → PairKey := keys
    let ((m, σ), (z, st)) ← ((B.rest x).serve (engine (Hook.opened W c a s piece Fpr key) a.2 c piece)
      (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M))).via (reorder W)
    let ok ← liftO W (accepts W.hash 55 (.of a (image a.2 s)) m σ)
    pure ((ok ∧ if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst) ∨ z.slips ≠ [])
  aside (ν F M) body
end Open

/-! ## Bad events, and the claims -/
section Bad
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- **The bad events**, as the slips that the engine notes (`SlipKind`): two honest runs draw the same fresh bytes; a name
clashes with another request's or with one that a plan read before; a key that the honest parties use of a hidden seed meets
another or one of the forger's; a signer takes a part of the honest dealer that the dealer did not give, or a coin of its own
proof that is not its seed's; or a run is delivered with a false relation of a corrupt dealer's or signer's proof. -/
def Bad (z : RState F M) : Prop := z.slips ≠ []
/-- The state of the real hook with random seeds: signing's state, the seeds of the hidden pairs, those read at their own name,
and the keys that the honest parties use of these. -/
structure RandState (F : Field₂) (M : EtaMac) where
  (proto : Protocol.State M) (seeds : Party × Sid → Option (Seed F M)) (readSeeds : List (Party × Sid)) (hiddenKeys : List B32)
/-- The empty state. -/
def RandState.init : RandState F M := ⟨⟨[], [], [], []⟩, fun _ => none, [], []⟩
/-- The real hook with the seeds of the hidden keys drawn uniformly as they are read. -/
def Hook.random (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) :
    Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M) where
  ora y st := (·, st) <$> call y
  hiddenKeys st := st.hiddenKeys
  src p rq sd st := if hiddenKey c p then do
      let (v, st) ← match st.seeds (p, sd) with
        | some v => pure (v, st)
        | none => (fun v => (v, { st with seeds := update st.seeds (p, sd) (some v) })) <$> sample (unif (Seed F M))
      match rq with
      | some rq => pure (v, if (p, sd) ∈ st.readSeeds then st else
          { st with readSeeds := st.readSeeds ++ [(p, sd)], hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v })
      | none => pure (v, st)
    else pure (Fpr (key p) sd, st)
  sign x st := (fun r => (r.1, { st with proto := r.2 })) <$> (Protocol.parties W c a s piece (.inr x) st.proto).via fun y => call (Sum.inl y)
  settle seedP rq sd z st := pure (let r := records c a piece seedP rq sd z st.proto; ({ st with proto := r.1 }, r.2))
/-- The real game with the seeds of the hidden keys random: it answers whether the forger won or a slip came, or, with `bad`,
whether a slip came. -/
def randGame (Fpr : PairKey → Sid → Seed F M) (strong bad : Bool) (B : Forger F M W) : W.Prog Prop := aside (ν F M) do
  let a ← (W.matrix).via fun y => call (Sum.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let ((m, σ), (z, st)) ← (B.rest x).serve (engine (Hook.random W c a s piece Fpr keys) a.2 c piece)
    (RState.init F M, RandState.init)
  if bad then pure (Bad z) else
  (do pure (((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧
    if strong then (m, some σ) ∉ st.proto.log else m ∉ st.proto.log.map Prod.fst) ∨ Bad z)).via fun y => call (Sum.inl y)
/-- **The bad game**: the real game with the seeds of the hidden keys random, which answers whether a slip came. -/
def badGame (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) : W.Prog Prop := randGame W c Fpr strong true B
end Bad
/-- **The core of the simulation.** For every function in place of FIPS 204's hash and ExpandA, every function `Fpr` in
place of the PRF, every corruption, the ordinary or the strong game, and every forger of the real game: in the real game with
the seeds of the keys that the adversary lacks drawn at random, the forger wins (or a slip comes) at most as often as the
simulator wins the game with ideal preprocessing, plus the chance that a slip comes in that game with random seeds. It says
nothing of the PRF itself, which the other two parts of the proof of `Realizes` pay for. -/
def Core : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (c : Corruption) (B : Forger F M (.plain H expandA)),
  let W : World := .plain H expandA
  W.Pr (randGame W c Fpr strong false B) ≤ W.Pr (Protocol.game W M strong c (sim W c Fpr B)) +
    W.Pr (randGame W c Fpr strong true B)
/-- **The engine realizes the ideal preprocessing.** For every function in place of FIPS 204's hash and ExpandA, every
function `Fpr` in place of the PRF, every corruption, ordinary or strong game, and every forger of the real game: it wins at most as
often as the simulator wins `Statement.Protocol`'s game with ideal preprocessing, up to the PRF under the keys that the
adversary lacks (`prfMany`, whose solvers run the real game once) and the chance of a slip with random seeds. The real game
takes the link between two honest signers as ideal (`Statement.Wire` states the step to the design's link). -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (c : Corruption) (B : Forger F M (.plain H expandA)),
  let W : World := .plain H expandA
  W.Pr (game W c Fpr strong B) ≤ W.Pr (Protocol.game W M strong c (sim W c Fpr B)) +
    Common.Channels.prfMany W.env Fpr (openProg W c Fpr strong B) + W.Pr (badGame W c Fpr strong B)

/-- A forger of the real game makes at most `N` signing requests: steps 1 and 2 of signing. -/
def Forger.Requests {W : World} (B : Forger F M W) (N : ℕ) : Prop :=
  ∀ x, (B.rest x).Calls (fun q => match q with | .inr (.sign y) => y.isRequest | _ => false) N
/-- **Unforgeability of the protocol with its engine**, ordinary game: `Realizes` joined with
`Statement.Protocol.Unforgeable` for the simulator. The terms are those of that claim for the forger `toOnline` of the simulator,
the PRF term and the chance of a slip. The link between two honest signers is ideal, as in `Realizes`, and so is signing's
link, as in `Statement.Protocol`. -/
def Unforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (N L : ℕ) (B : Forger F M (.plain H expandA)), B.Requests N → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := toOnline W c (sim W c Fpr B)
  W.Pr (game W c Fpr false B) ≤ W.euf65 true L (toStock W L B') +
    ∑ τ ∈ range N, (W.mlwe maskKey (detachTest W false B' τ) - W.mlwe maskKey (detachTest W true B' τ) +
      W.mlwe maskKey (maskTest W L N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    Common.Channels.prfMany W.env Fpr (openProg W c Fpr false B) + W.Pr (badGame W c Fpr false B)
/-- **Unforgeability of the protocol with its engine**, strong game: `Realizes` joined with
`Statement.Protocol.StrongUnforgeable` for the simulator. As there, a signature counts as given when its attempt opens, so the
claim says nothing of a forgery equal to the signature of an attempt that opened and was never finished. An attempt opens at step 4, and already at step 3 in the batches where
`P*` is `E₂`. The links are ideal as in `Unforgeable`. -/
def StrongUnforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (N L : ℕ) (B : Forger F M (.plain H expandA)), B.Requests N → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := toOnline W c (sim W c Fpr B)
  W.Pr (game W c Fpr true B) ≤ W.suf65 true L (toStock W L B') +
    ∑ τ ∈ range N, (W.mlwe maskKey (strongDetachTest W false B' τ) - W.mlwe maskKey (strongDetachTest W true B' τ) +
      W.mlwe maskKey (nearTest W N B' τ) + W.mlwe maskKey (strongMaskTest W L N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * Nunatak.count + N * L / 2 ^ 25600 +
    N * M.forgery + Common.Channels.prfMany W.env Fpr (openProg W c Fpr true B) + W.Pr (badGame W c Fpr true B)
end Nunatak.Engine
