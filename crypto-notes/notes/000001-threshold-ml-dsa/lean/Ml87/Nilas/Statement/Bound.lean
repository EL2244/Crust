import Ml87.Nilas.Statement.Game
import Ml87.ShortLived.Statement.Bound
import Ml87.ShortLived.Statement.Rounded
-- A copy of `Nilas.Statement.Bound` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: the reductions and the claim

A win breaks one of three things. A vouch that no run of its party made forges that party's identity key (`toEuf`). Two
distinct signatures with one point solve ML-DSA-87's own MSIS (`toMsis`). Otherwise some party's run finished on the
forged key and passed fewer Reveals on the message than there are signatures, and the proof guesses that run by the
number `u` of its Offer, which is also the run's number. `toCore u` plays the whole game for the adversary and hands that
one run to the one-signer game of `ShortLived`, so that `ShortLived.toKey` and `ShortLived.toSis` end it in ML-DSA-87's own MLWE
and SelfTargetMSIS.

Before the guess, and so only once, the proof hides the openings of all runs until they are shown and replaces the
protocol's hash by one in which the pad of a commitment is a function of its label and digest. `toCore u` therefore gives
every honest commitment a fresh digest and pad, and draws each opening when it is shown. It holds every identity key and
the secrets of every other run, so corruption costs nothing: a corruption of the guessed run's party ends the guess, and
the claim speaks only of parties that were never corrupted.

**The loss.** The guess makes the bound a sum: the terms of MLWE and SelfTargetMSIS stand once for each of the `U` Offers,
and the term of the identity keys once for each of the `n` parties. At `U = 2^40` the bound is so about 40 bits weaker than
that of one ML-DSA-87 key, as it is for `2^40` such keys under the same argument. 
The figures at the rows of the specification, with ML-DSA-87 identity keys, are in `Nilas.Statement.Rows` (`AtRows`,
`AtRowsQuantum`). -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-- The one signer that a run of Nilas is, at the parameters of `P`. -/
abbrev signer : Signer := rounded P.share P.nonce P.B P.cap P.b P.R

/-! ## Identity forgery and MSIS -/
/-- The game's calls, with `H` below, the protocol's other points private, and each identity key signing with its key. -/
def plainly (keys : List (I.PK × I.SK)) (x : Point I.PK P.b ⊕ ℕ × Bytes) :
    Prog (Bytes ⊕ Point I.PK P.b) (Two (fun _ => Out) Point.Ans) (Two Point.Ans (fun _ => Option I.Sig) x) :=
  let h (y : Bytes) := call (R := Two (fun _ => Out) Point.Ans) (.inl y)
  match x with
  | .inl (.h y) => h y
  | .inl x => call (R := Two (fun _ => Out) Point.Ans) (.inr x)
  | .inr (p, m) => match keys[p]? with
    | some k => (I.sign k.2 m).via h
    | none => pure none
/-- The game's run from the given identity keys, with the protocol's points private. -/
def played (𝒜 : Adversary P I) (a : Rho × Mat) (keys : List (I.PK × I.SK)) : Prog Bytes (fun _ => Out) (Output I × State P I) :=
  aside Point.law (((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (plainly P I keys))
/-- **MSIS.** Runs the game and returns the difference of two distinct signatures with one point, which it finds by recomputing
each signature's point (a few calls of `H` each) and searching the `w²` pairs. -/
def toMsis (n : ℕ) (𝒜 : Adversary P I) (a : Rho × Mat) : World.rom.Prog (Vec 7 Fq × Vec 8 Fq) := do
  let keys ← each n fun _ => I.keygen
  let r ← played P I 𝒜 a (List.ofFn keys)
  let pts ← r.1.sigs.mapM fun s => (fun x => (x.2.1, s)) <$> recompute call (r.1.c.pk a) (formatted r.1.ctx r.1.M) s
  let pair := (pts.product pts).find? fun x => x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2
  pure (pair.elim 0 fun x => (x.1.2.z - x.2.2.z, -(a.2.app (x.1.2.z - x.2.2.z))))
/-- The game's calls in the forger, where party `p`'s key signs through the oracle. -/
def byOracle (p : ℕ) (keys : List (I.PK × I.SK)) (x : Point I.PK P.b ⊕ ℕ × Bytes) :
    Prog ((Bytes ⊕ Bytes) ⊕ Point I.PK P.b) (Two (Two (fun _ => Out) fun _ => Option I.Sig) Point.Ans)
      (Two Point.Ans (fun _ => Option I.Sig) x) :=
  let R := Two (Two (fun _ => Out) fun _ => Option I.Sig) Point.Ans
  let h (y : Bytes) := call (R := R) (.inl (.inl y))
  match x with
  | .inl (.h y) => h y
  | .inl x => call (R := R) (.inr x)
  | .inr (q, m) => if q = p then call (R := R) (.inl (.inr m)) else match keys[q]? with
    | some k => (I.sign k.2 m).via h
    | none => pure none
/-- **Forged vouches.** The key of party `p` is the challenge. Its other keys are drawn afresh, a corruption of `p` is
refused, and the output is the vouch at the first place of the certificate that holds the challenge key. -/
def toEuf [Inhabited I.Sig] (n p : ℕ) (𝒜 : Adversary P I) : I.Forger (Bytes × I.Sig) := fun pk =>
  aside Point.law (do
    let a ← sample (unif (Rho × Mat))
    let made ← each n fun _ => (I.keygen.via fun y => call (R := Two (Two (fun _ => Out) fun _ => Option I.Sig) Point.Ans)
      (.inl (.inl y)))
    let keys := List.ofFn fun i => if i.val = p then (pk, (made i).2) else made i
    let host' : (x : Move P I) → State P I → Full P I (x.Reply × State P I) := fun x g => match x with
      | .corrupt q => if q = p then pure (none, g) else host P I a (.corrupt q) g
      | x => host P I a x g
    let r ← ((𝒜 (a, keys.map (·.1))).serve host' ⟨keys, [], fun _ => none, 0, []⟩).via (byOracle P I p keys)
    let h ← call (R := Two (Two (fun _ => Out) fun _ => Option I.Sig) Point.Ans) (.inr (Point.list r.1.L))
    let v : Vouch := ⟨h, r.1.c.S, r.1.c.pk a, r.1.c.terms⟩
    let place := (r.1.c.S.zip r.1.c.vouches).find? fun x => r.1.L.key x.1 = some pk
    pure (formatted vouchContext v.bytes, place.elim default (·.2)))

/-! ## The one run that the proof guesses -/
/-- The private random functions of `toCore`: the protocol's points but the commitments, and for a commitment the digest of
an opening and the pad of a digest. -/
inductive Priv (IK : Type) (b : ℕ)
  | list (L : Committee IK) | key (h : Dig) (S : List ℕ) (ds : List Dig) (salt : Salt) (terms : Terms) | turn (kid : Dig)
  | spin (kid : Dig) (mu : Bytes) (salt : Salt) (ds : List Dig)
  | shareDig (h : Dig) (i : ℕ) (op : Seed) | sharePad (h : Dig) (i : ℕ) (d : Dig)
  | nonceDig (kid : Dig) (i : ℕ) (op : Seed) | noncePad (kid : Dig) (i : ℕ) (d : Dig)
abbrev Priv.Ans {IK : Type} {b : ℕ} : Priv IK b → Type
  | .list _ => Dig | .key .. => Dig | .turn _ => Fin 128 → ZMod 512 | .spin .. => Fin 128 → ZMod 512
  | .shareDig .. => Dig | .sharePad .. => Vec 8 Fq | .nonceDig .. => Dig | .noncePad .. => Pad b
def Priv.law {IK : Type} {b : ℕ} : (x : Priv IK b) → PMF x.Ans
  | .list _ => unif _ | .key .. => unif _ | .turn _ => unif _ | .spin .. => unif _
  | .shareDig .. => unif _ | .sharePad .. => unif _ | .nonceDig .. => unif _ | .noncePad .. => unif _
/-- What `toCore` calls: the one-signer game of `ShortLived`, and its private functions. -/
abbrev Low := Prog (ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b) (Two ShortLived.Move.Reply Priv.Ans)
def core (x : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) : Low P I x.Reply :=
  call (R := Two ShortLived.Move.Reply Priv.Ans) (.inl x)
def priv (x : Priv I.PK P.b) : Low P I x.Ans := call (R := Two ShortLived.Move.Reply Priv.Ans) (.inr x)
/-- The game's state, the cells written at shown openings, the bodies of all commitments by run, the pads of the other
runs' commitments by label and digest, and the slot of the one-signer game that each nonce of the target run took. -/
structure Desk where
  (g : State P I) (shareCells : Dig × ℕ × Seed → Option (Dig × Vec 8 Fq))
  (nonceCells : Dig × ℕ × Seed → Option (Dig × Pad P.b)) (body : ℕ → Vec 8 Fq) (bodies : ℕ × ℕ → Pad P.b)
  (sharePads : Dig × ℕ × Dig → Option (Vec 8 Fq)) (noncePads : Dig × ℕ × Dig → Option (Pad P.b)) (slots : ℕ → ℕ)
variable {P I} in
def Desk.put (d : Desk P I) (ℓ : ℕ) (r : Run I.PK P.b) : Desk P I :=
  { d with g := { d.g with runs := update d.g.runs ℓ (some r) } }
/-- The protocol's hash inside `toCore`: `H` is the one-signer game's, a written cell gives its value, a commitment's value
is its digest with the pad of that digest, and the other points are private. -/
def answerG (d : Desk P I) : (x : Point I.PK P.b) → Low P I x.Ans
  | .h y => core P I (.hash y)
  | .list L => priv P I (.list L)
  | .share h i op => match d.shareCells (h, i, op) with
    | some v => pure v
    | none => do let dg ← priv P I (.shareDig h i op); let pd ← priv P I (.sharePad h i dg); pure (dg, pd)
  | .key h S ds salt terms => priv P I (.key h S ds salt terms)
  | .turn kid => priv P I (.turn kid)
  | .nonce kid i op => match d.nonceCells (kid, i, op) with
    | some v => pure v
    | none => do let dg ← priv P I (.nonceDig kid i op); let pd ← priv P I (.noncePad kid i dg); pure (dg, pd)
  | .spin kid mu salt ds => priv P I (.spin kid mu salt ds)
/-- The game's calls inside `toCore`; each identity key signs with its own key on the one-signer game's `H`. -/
def answerFull (d : Desk P I) : (x : Point I.PK P.b ⊕ ℕ × Bytes) → Low P I (Two Point.Ans (fun _ => Option I.Sig) x)
  | .inl x => answerG P I d x
  | .inr (p, m) => match d.g.keys[p]? with
    | some k => (I.sign k.2 m).via fun y => core P I (.hash y)
    | none => pure none
/-- The game's own code for a move. -/
def generic (a : Rho × Mat) (x : Move P I) (d : Desk P I) : Low P I (x.Reply × Desk P I) :=
  (fun r => (r.1, { d with g := r.2 })) <$> (host P I a x d.g).via (answerFull P I d)
/-- The sum of the other parties' turned pads, from their digests: an honest commitment's own pad, or else the pad of the
digest. -/
def othersShare (d : Desk P I) (h : Dig) (S : List ℕ) (ds : List Dig) (g : Fin 128 → ZMod 512) (place : ℕ) :
    Low P I (Vec 8 Fq) := do
  let pads ← ((S.zip ds).zipIdx).mapM fun x => if x.2 = place then pure 0 else
    (rot (turn g x.2) ·) <$> (d.sharePads (h, x.1)).elim (priv P I (.sharePad h x.1.1 x.1.2)) pure
  pure pads.sum
def othersNonce (d : Desk P I) (kid : Dig) (S : List ℕ) (ds : List Dig) (g : Fin 128 → ZMod 512) (place : ℕ) :
    Low P I (Pad P.b) := do
  let pads ← ((S.zip ds).zipIdx).mapM fun x => if x.2 = place then pure 0 else
    (rot (turn g x.2) ·) <$> (d.noncePads (kid, x.1)).elim (priv P I (.noncePad kid x.1.1 x.1.2)) pure
  pure pads.sum
/-- Run `ℓ` shows the opening of its share, whose image is `t`: the opening is drawn and its cell written to fit. -/
def showShare (ℓ : ℕ) (r : Run I.PK P.b) (t : Vec 8 Fq) (d : Desk P I) : Low P I (Seed × Desk P I) := do
  let op ← sample (unif Seed)
  let cells := update d.shareCells (r.h, r.i, op) (some (r.cm, d.body ℓ - t))
  pure (op, { d.put ℓ { r with op := op } with shareCells := cells })
/-- Run `ℓ` shows the opening of its nonce number `k`, whose rounded image is `t`. -/
def showNonce (ℓ : ℕ) (r : Run I.PK P.b) (kid : Dig) (k : ℕ) (e : Nonce P.b) (t : Pad P.b) (d : Desk P I) :
    Low P I (Seed × Desk P I) := do
  let op ← sample (unif Seed)
  let cells := update d.nonceCells (kid, r.i, op) (some (e.cm, d.bodies (ℓ, k) - t))
  pure (op, { d.put ℓ { r with nonces := update r.nonces k (some { e with op := op }) } with nonceCells := cells })
/-- At a corruption, run `ℓ` first draws the openings that it has not yet shown: that of its share if it has not opened, and else that of each nonce not yet bound. -/
def showRun (a : Rho × Mat) (d : Desk P I) (ℓ : ℕ) : Low P I (Desk P I) := match d.g.runs ℓ with
  | none => pure d
  | some r => match r.opened with
    | none => (·.2) <$> showShare P I ℓ r (image a.2 r.s) d
    | some o => (List.range r.made).foldlM (fun d k => match d.g.runs ℓ with
        | some r => match r.nonces k with
          | some e => if e.bound.isSome then pure d else (·.2) <$> showNonce P I ℓ r o.kid k e (enc P.b (image a.2 e.y)) d
          | none => pure d
        | none => pure d) d
/-- **The runs.** Offer number `ℓ` makes run `ℓ`, for the first `U` Offers. Each commitment takes a fresh digest and pad, and its opening is drawn when
shown. Run `u` commits to zero, so that its bodies are uniform, and takes its key, each session's value and each response from the
one-signer game. Every other run draws its own share and nonces, and its pads are kept. -/
def coreHost (U u : ℕ) (a : Rho × Mat) : (x : Move P I) → Desk P I → Low P I (x.Reply × Desk P I)
  | .offer p L i, d => match d.g.keys[p]? with
    | some k => if p ∉ d.g.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1 then do
        let ℓ := d.g.next
        let h ← answerG P I d (.list L)
        if U ≤ ℓ then pure (.error .state, { d with g := { d.g with next := ℓ + 1 } }) else do
          let s ← if ℓ = u then pure 0 else sample P.share
          let v ← sample (unif (Dig × Vec 8 Fq))
          let body := image a.2 s + v.2
          let r : Run I.PK P.b := ⟨p, L, h, i, s, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
          let g : State P I := { d.g with runs := update d.g.runs ℓ (some r), next := ℓ + 1 }
          let pads := if ℓ = u then d.sharePads else update d.sharePads (h, i, v.1) (some v.2)
          pure (.ok (v.1, body), { d with g := g, body := update d.body ℓ body, sharePads := pads })
      else pure (.error .malformed, d)
    | none => pure (.error .malformed, d)
  | .open ℓ S ds salt sum terms, d => match d.g.runs ℓ with
    | some r => if r.p ∈ d.g.corrupt then pure (.error .state, d) else do
        let y ← («open» P S ds salt sum terms r).via (answerG P I d)
        match y.1, y.2.opened with
        | .ok _, some o => do
          let t ← if ℓ ≠ u then pure (image a.2 r.s) else do
            let turn := turn o.r (r.place S)
            let off := sum - (← othersShare P I d r.h S ds o.r (r.place S)) - rot turn (d.body ℓ)
            let t ← core P I (.key turn off)
            pure (rot (-turn) (t.getD 0 - off))
          (fun x => (.ok x.1, x.2)) <$> showShare P I ℓ y.2 t d
        | e, _ => pure (e, d.put ℓ y.2)
    | none => pure (.error .state, d)
  | .commit ℓ, d => match d.g.runs ℓ with
    | some r => if r.p ∈ d.g.corrupt then pure (.error .state, d) else match r.opened with
      | some o => if r.made < P.cap then do
          let y ← if ℓ = u then pure 0 else sample P.nonce
          let v ← sample (unif (Dig × Pad P.b))
          let body := enc P.b (image a.2 y) + v.2
          let r' : Run I.PK P.b := { r with nonces := update r.nonces r.made (some ⟨y, 0, v.1, none⟩), made := r.made + 1 }
          let pads := if ℓ = u then d.noncePads else update d.noncePads (o.kid, r.i, v.1) (some v.2)
          pure (.ok (v.1, body), { d.put ℓ r' with bodies := update d.bodies (ℓ, r.made) body, noncePads := pads })
        else pure (.error .budget, d)
      | none => pure (.error .state, d)
    | none => pure (.error .state, d)
  | .reveal ℓ n salt ds sum ctx M, d => match d.g.runs ℓ with
    | some r => if r.p ∈ d.g.corrupt then pure (.error .state, d) else do
        let y ← (reveal P a n salt ds sum ctx M r).via (answerG P I d)
        match y.1, y.2.opened, y.2.nonces n with
        | .ok _, some o, some ⟨s, op, cm, some β⟩ => do
          let t ← if ℓ ≠ u then pure (enc P.b (image a.2 s)) else do
            let turn := turn β.g (r.place o.S)
            let off := sum - (← othersNonce P I d o.kid o.S ds β.g (r.place o.S)) - rot turn (d.bodies (ℓ, n))
            let t ← core P I (ShortLived.Move.«open» r.count (formatted ctx M) turn (a.2, off))
            pure (rot (-turn) (t.getD 0))
          let log := match y.2.vouch a with
            | some v => (r.p, v, formatted ctx M) :: d.g.log
            | none => d.g.log
          let slots := if ℓ = u then update d.slots n r.count else d.slots
          let d' : Desk P I := { d with g := { d.g with log := log }, slots := slots }
          (fun x => (.ok x.1, x.2)) <$> showNonce P I ℓ y.2 o.kid n ⟨s, op, cm, some β⟩ t d'
        | e, _, _ => pure (e, d.put ℓ y.2)
    | none => pure (.error .state, d)
  | .answer ℓ n ops, d => do
    let y ← generic P I a (.answer ℓ n ops) d
    match y.1 with
    | .ok z => if ℓ ≠ u then pure (.ok z, y.2) else do
        let z ← core P I (.answer (d.slots n))
        pure (z.elim (.error .budget) .ok, y.2)
    | .error e => pure (.error e, y.2)
  | .corrupt p, d => do
    let runs := (List.range d.g.next).filter fun ℓ => p ∉ d.g.corrupt ∧ ∃ r, d.g.runs ℓ = some r ∧ r.p = p
    generic P I a (.corrupt p) (← runs.foldlM (showRun P I a) d)
  | x, d => generic P I a x d
/-- **The layer.** It draws the identity keys on the one-signer game's `H`, plays the game for the adversary with run `u`
as the one signer, and outputs the adversary's message and signatures. -/
def toCore (n U u : ℕ) (𝒜 : Adversary P I) : ShortLived.Adversary (signer P) := fun a =>
  aside Priv.law (do
    let keys := List.ofFn (← each n fun _ => I.keygen.via fun y => core P I (.hash y))
    let r ← (𝒜 (a, keys.map (·.1))).serve (coreHost P I U u a) ⟨⟨keys, [], fun _ => none, 0, []⟩, fun _ => none, fun _ => none,
      fun _ => 0, fun _ => 0, fun _ => none, fun _ => none, fun _ => 0⟩
    pure (formatted r.1.ctx r.1.M, r.1.sigs))

/-! ## The claim -/
/-- Offers, which make runs. -/
def Move.isOffer {P : Params} {I : SigScheme Bytes fun _ => Out} : Move P I → Bool | .offer .. => true | _ => false
/-- The adversary makes at most `q` calls of the oracles, at most `qS` other moves, at most `U` Offers, and outputs at
most `w` signatures. -/
def Counted (𝒜 : Adversary P I) (q qS U w : ℕ) : Prop := ∀ i,
  (𝒜 i).Calls Move.isOracle q ∧ (𝒜 i).Calls (fun x => !x.isOracle) qS ∧ (𝒜 i).Calls Move.isOffer U ∧
  Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)
/-- Each algorithm of the identity scheme makes at most `qI` calls of `H`. -/
def Bounded (qI : ℕ) : Prop := I.keygen.Calls (fun _ => true) qI ∧ (∀ sk m, (I.sign sk m).Calls (fun _ => true) qI) ∧
  ∀ pk m s, (I.verify pk m s).Calls (fun _ => true) qI
/-- A bound on all calls of the oracles in one run of the game, the parties' own and the final tests' included. It is a
loose product of a count for each move and the number of moves, above the sum that `proofs/nilas.md` counts. -/
def calls (n q qS w qI : ℕ) : ℕ := q + (qS + n + 2) * (20 + 6 * P.T + qI) + (w + P.T) * (12 + qI)
/-- The adversary makes at most `qS` moves other than oracle calls, at most `U` Offers, and outputs at most `w`
signatures. Its oracle calls are bounded by the rules alone. -/
def Moves (𝒜 : Adversary P I) (qS U w : ℕ) : Prop := ∀ i,
  (𝒜 i).Calls (fun x => !x.isOracle) qS ∧ (𝒜 i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)
/-- A loose bound on the calls of the oracles that the game makes itself in one run: the parties' and the final tests'. -/
def own (n qS w qI : ℕ) : ℕ := (qS + n + 2) * (20 + 6 * P.T + qI) + (w + P.T) * (12 + qI)
variable [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
/-- The most commitments of honest runs: one share and `cap` nonces for each Offer. -/
def handles (U : ℕ) : ℝ := U * (P.cap + 1)
/-- The forgeries of identity keys, and MSIS if two signatures may be output. -/
def outside (n w : ℕ) (𝒜 : Adversary P I) : ℝ :=
  ∑ p ∈ Finset.range n, I.euf (Env.random fun _ => unif Out) (toEuf P I n p 𝒜) +
    if 1 < w then World.rom.msis87 (toMsis P I n 𝒜) else 0
/-- MLWE and SelfTargetMSIS for the guess `u`, with their factors. -/
def latticeAt (n U u : ℕ) (𝒜 : Adversary P I) : ℝ :=
  keyFactor (signer P) W eS * World.rom.mlwe87 (toKey W (toCore P I n U u 𝒜)) +
    endFactor (signer P) W eS * World.rom.stmsis87 (toSis W (toCore P I n U u 𝒜))
/-- The classical bound, with `N` calls of the oracles in all: the terms outside, collisions of 64-byte values, guesses of
48-byte openings, and for each Offer the one-signer bound of `ShortLived` at `toCore u`. -/
def classicalSide (n q qS U w qI : ℕ) (𝒜 : Adversary P I) : ℝ :=
  let N : ℝ := calls P n q qS w qI
  outside P I n w 𝒜 + N * (2 * N + handles P U) / 2 ^ 512 + handles P U * (N + handles P U) / 2 ^ 384 +
    ∑ u ∈ Finset.range U, (P.cap * (N + 4 * P.cap + 8 * w + 4) * μ + latticeAt P I W eS n U u 𝒜)
/-- The bound under the rules `v` on oracles, with `m` a loose bound on the calls that the game makes itself. Collisions are excluded twice, among
digests of messages and among digests of commitments, and one more term pays for two honest openings that agree. Under the root stand the one-signer bounds, whose rules pass through
the layer `toCore u`, the hidden openings, the hash of small range, and fresh digests that hit a listed one. The MLWE terms
are signed advantages; the sum over the Offers under the root bounds a sum of probabilities, so it is not negative. -/
def rulesSide (n qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules) : ℝ :=
  let m := own P n qS w qI
  outside P I n w 𝒜 + 2 * v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 +
    (√(∑ u ∈ Finset.range U, ((v.under (fun k => max k 2) m).set 1 (4 * P.cap + 8 * w + 4) P.cap (P.cap * μ) +
        latticeAt P I W eS n U u 𝒜) +
      v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
      v.hideX 1 m (handles P U / 2 ^ 384)) ^ 2
/-- **Nilas is unforgeable.** For every classical adversary, the chance that `m` distinct signatures pass under a certified
key while some never-corrupted party named in the certificate passed fewer than `m` Reveals on the message, in runs that
finished on that certificate's key and terms, is at most `classicalSide`. -/
def Bound : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n q qS U w qI : ℕ) (𝒜 : Adversary P I), (signer P).Fit W eS μ → Bounded I qI → Counted P I 𝒜 q qS U w →
  chance P I n 𝒜 ≤ classicalSide P I W eS μ n q qS U w qI 𝒜
/-- **Nilas is unforgeable, under the rules on oracles.** The same claim for any adversary whose calls of the oracles gain
at most `v` (`Rules.counted q` for a classical program with `q` calls, `Rules.quantum q d h` at the classical shadow of a quantum
adversary). The terms of MLWE, SelfTargetMSIS, MSIS and the identity keys are advantages of the reductions run on `𝒜`. At the
shadow of a quantum adversary this claim alone does not make them advantages of quantum programs;
`Nilas.Statement.Quantum` adds that step. -/
def BoundRules : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules), (signer P).Fit W eS μ → Bounded I qI → Moves P I 𝒜 qS U w →
  v.Bounds Move.isOracle 𝒜 → chance P I n 𝒜 ≤ rulesSide P I W eS μ n qS U w qI 𝒜 v
end Nilas
