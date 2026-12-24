import Refine.Nunatak.Statement.Whole
/-!
# An honest batch completes on the code

A bound on forgers holds as well for parties that refuse every message. Here no party is corrupt, and the network of
Statement.Whole carries each message of a first batch to the next call, in order: begin at E₁, join at E₂, ask at E₁, deal at the
dealer, dealt at E₁, and then exchange at E₂ and E₁ in turn. If ExpandA ends within its bound, each call succeeds and both signers
hold the batch at the end, apart from the chance of an event that the byte game counts as lost. As a control, the same network
changes the first body of E₂'s exchange, and then E₁ refuses it (the game hides the kind of the abort), apart from the chance of a loss in
its own run. With uniform tables the chance of a loss is at most the engine's terms for the PRF, its slips and its link, for
every adversary. For some outside calls the batch is kept with a chance above 0.

**Limits.** Those of Statement.Whole: hash::hedge and the hashes of a batch are its ideal calls. The PRF term is the one for
records, which CostKmac takes to KMAC (RareKmac). Kept binds the counts of marks, not one name. The chance that ExpandA does not end is left out. Later batches and old nonces are
not covered. Witness/BatchSigns goes on to a signature after a batch of one nonce and one attempt.
-/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine (Plan PairKey)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

abbrev Net := Prog Move Move.Reply
def play' (m : Move) : Net m.Reply := call (R := Move.Reply) m
/-- Bytes as a slice. -/
def slice (y : Bytes) : Slice U8 := (the fun s : Slice U8 => bytes s.val = y).getD (.new U8)
/-- At most n calls of exchange in turn, at p on x first. The answer is true once a call has nothing left to send. -/
def turns : ℕ → Party → Party → Bytes → Net Bool
  | 0, _, _, _ => pure false
  | n + 1, p, q, x => do
    match ← play' (.exchange p (slice x)) with
    | some (some (some y)) => turns n q p y
    | some (some none) => pure true
    | _ => pure false
/-- The calls from E₂'s answer x up to E₁'s first message to E₂, which next takes. A refusal ends the run with false. -/
def requesting (plan : nunatak.engine.Plan) (roles : Roles) (next : Bytes → Net Bool) (x : Bytes) : Net Bool := do
  let some (.ok x) ← play' (.ask (roles 1) (slice x)) | pure false
  let some (.ok x) ← play' (.deal (roles 0) plan.roles (slice x)) | pure false
  let some (some x) ← play' (.dealt (roles 1) (slice x)) | pure false
  next x
def opening (plan : nunatak.engine.Plan) (roles : Roles) (next : Bytes → Net Bool) : Net Bool := do
  let some (.ok x) ← play' (.begin (roles 1) plan) | pure false
  let some (.ok x) ← play' (.join (roles 2) plan.roles (slice x)) | pure false
  requesting plan roles next x
/-- The network p, which also shows whether ExpandA ends within its bound, so that the parties exist. -/
def network (named : Party → ModPair) (keys : Party → PairKey) (p : Net Bool) : Adversary (Prop × Bool) where
  σ := Rho
  first k := pure (named, keys, k.1.1)
  rest rho := ((Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho)).isSome, ·) <$> p
/-- The honest network. -/
def inTurn (plan : nunatak.engine.Plan) (roles : Roles) : Net Bool := opening plan roles (turns 43 (roles 2) (roles 1))
/-- The network that changes the first body of E₂'s exchange by bend, and answers whether E₁ refuses it. -/
def bending (bend : Bytes → Bytes) (plan : nunatak.engine.Plan) (roles : Roles) : Net Bool := opening plan roles fun x => do
  let some (some (some y)) ← play' (.exchange (roles 2) (slice x)) | pure false
  let some none ← play' (.exchange (roles 1) (slice (bend y))) | pure false
  pure true
/-- Each call succeeded, and each signer holds one batch with the plan's nonces and attempts and has none in work. -/
def Kept (plan : nunatak.engine.Plan) (roles : Roles) (r : Keys × (Prop × Bool) × Code.State) : Prop :=
  r.2.1.2 = true ∧ ∀ i, ∃ x ∈ r.2.2.party (roles (roleOf i)), x.batches.val.length = 1 ∧
    x.nonces.val.length = plan.fresh.val ∧ x.attempts.val.length = plan.attempts.val.length ∧ x.preparing = none
/-- bend changes each message, and gives one that the game plays. -/
def Bends (bend : Bytes → Bytes) : Prop := ∀ y, y.length ≤ 2 ^ 20 → (bend y).length < 2 ^ 30 ∧ bend y ≠ y

/-- **An honest batch completes.** -/
def Completes : Prop := Words64 → ∀ (h : Coded) (C : Outside) (T : Tables) (p : Party) (plan : nunatak.engine.Plan) (m : Plan)
  (named : Party → ModPair) (keys : Party → PairKey), IsPlan plan m → m.Ok → m.old = [] →
  let A := network named keys (inTurn plan m.roles)
  world.Pr ((fun r => r.2.1.1 ∧ ¬ Kept plan m.roles r) <$> run C T ⟨p, false⟩ A) ≤ world.Pr ((·.2.2) <$> tableRun C T ⟨p, false⟩ h A)
/-- **The control: a changed message is refused.** -/
def Refuses : Prop := Words64 → ∀ (h : Coded) (C : Outside) (T : Tables) (p : Party) (plan : nunatak.engine.Plan) (m : Plan)
  (named : Party → ModPair) (keys : Party → PairKey) (bend : Bytes → Bytes), IsPlan plan m → m.Ok → m.old = [] → Bends bend →
  let A := network named keys (bending bend plan m.roles)
  world.Pr ((fun r => r.2.1.1 ∧ r.2.1.2 = false) <$> run C T ⟨p, false⟩ A) ≤ world.Pr ((·.2.2) <$> tableRun C T ⟨p, false⟩ h A)
/-- **It happens.** -/
def Happens : Prop := Words64 → ∃ (C : Outside) (T : Tables) (p : Party) (plan : nunatak.engine.Plan) (m : Plan)
  (named : Party → ModPair) (keys : Party → PairKey), IsPlan plan m ∧ m.Ok ∧ m.old = [] ∧
  0 < world.Pr (Kept plan m.roles <$> run C T ⟨p, false⟩ (network named keys (inTurn plan m.roles)))
/-- The adversary A, with an empty forgery as its output. -/
def silent {β : Type} (A : Adversary β) : Adversary Code.Output := ⟨A.σ, A.first, fun x => (fun _ => ⟨.new U8, .new U8⟩) <$> A.rest x⟩
/-- The terms that bound a loss. -/
def lossBound (C : Outside) (c : Corruption) (h : Coded) {β : Type} (A : Adversary β) (m d o : ℕ) : ℝ :=
  letI := EarlyRule.specified
  Common.Channels.prfMany world.env C.Fw
      (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw false (toWire c C.O.mac (silent A))) +
    Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o
/-- The mean from above over uniform tables. -/
def above (f : Tables → ℝ) : ℝ :=
  (⨅ (u : Tables → ENNReal) (_ : Measurable u) (_ : ∀ T, .ofReal (f T) ≤ u T), ∫⁻ T, u T ∂uniform).toReal
/-- **A loss is rare.** -/
def Rare : Prop := ∀ (h : Coded) (C : Outside) (c : Corruption) (β : Type) (A : Adversary β) (m d o : ℕ), A.Makes m d o →
  above (fun T => world.Pr ((·.2.2) <$> tableRun C T c h A)) ≤ lossBound C c h A m d o
/-- **So an honest batch seldom fails, and a changed message seldom passes.** Each network makes two calls of begin and join,
and 48 or 7 calls in all. -/
def Seldom : Prop := Words64 → ∀ (h : Coded) (C : Outside) (p : Party) (plan : nunatak.engine.Plan) (m : Plan)
  (named : Party → ModPair) (keys : Party → PairKey), IsPlan plan m → m.Ok → m.old = [] →
  (let A := network named keys (inTurn plan m.roles)
  above (fun T => world.Pr ((fun r => r.2.1.1 ∧ ¬ Kept plan m.roles r) <$> run C T ⟨p, false⟩ A)) ≤ lossBound C ⟨p, false⟩ h A 2 48 0) ∧
  ∀ bend, Bends bend → let A := network named keys (bending bend plan m.roles)
  above (fun T => world.Pr ((fun r => r.2.1.1 ∧ r.2.1.2 = false) <$> run C T ⟨p, false⟩ A)) ≤ lossBound C ⟨p, false⟩ h A 2 7 0
open _root_.Nunatak.Engine.Labels in
/-- **The bound of a loss at KMAC**, when the records are read from its streams. -/
def RareKmac : Prop := ∀ (h : Coded) (C : Outside) (e : Nunatak.Engine.B32 ≃ gfField.E)
  (e' : Nunatak.Engine.B32 ≃ etaMac.F) (c : Corruption) (β : Type) (A : Adversary β) (m d o : ℕ),
  C.Fw = wireDesign e e' _ kmac → A.Makes m d o → lossBound C c h A m d o ≤
    Common.Channels.prfMany world.env kmac ((toStreams e e' (@splitProg _ _ EarlyRule.specified world c _ (crateCode h) C.Fw
      false (toWire c C.O.mac (silent A)))).via padReads) + 3 * d / 2 ^ 304 +
    Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o

end Refine.Nunatak.Whole
