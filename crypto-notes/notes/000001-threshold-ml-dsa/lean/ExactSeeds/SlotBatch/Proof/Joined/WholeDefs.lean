import ExactSeeds.SlotBatch.Statement.WholeClaims
import ExactSeeds.SlotBatch.Proof.Joined.KeysPlan
/-! # The whole protocol: the worlds of the proof

Under each key the parties run in query form, on hidden streams that are drawn label by label and on known values that come with
the ask that names them. The set-up moves into the forger. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash KCall asks hiddenKeys)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Top Wire Look Draw gate onNames wiredSimulator)
open LowerBounds.Exact (law)
open Keys (Family Single truePoints)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H)

/-! ## Worlds in query form -/

/-- The label of a run names a hidden key. -/
def Quiet (u : Use G) : Prop :=
  match u.key with
  | .inl U => U = G.plus
  | .inr (.inl a) => (∀ j ∈ a, j ∉ C) ∧ ¬ a.IsDiag
  | .inr (.inr B) => Disjoint B C ∧ B ∈ G.family
def Secret (kid : S.Kid) : Label kid → Prop
  | .inl u => u.key ∈ hiddenKeys {kid.J.E.plus}
  | .inr u => Quiet C u
/-- The entries of tables, by label. -/
def answersOf {E : SeedEngine.Setting} [E.Chosen] (t : E.Table) : E.Answers
  | .seed n U => (t.src n U, t.side n U, t.blind n U)
  | .join n j v => t.join n j v
  | .pad r g a => t.pad r g a
  | .verdict g v a => t.verdict g v a
  | .cover r g B => t.cover r g B
def valuesOf (t : G.Streams) : (u : Use G) → u.Ans
  | .seed x U => (t.mask x U, t.blind x U)
  | .pad r g a => t.pad r g a
  | .verdict g v a => t.verdict g v a
  | .mac g j v => t.mac g j v
  | .cover r g B => t.cover r g B
abbrev Raws (kid : S.Kid) := (l : Label kid) → Option (Y.Raw kid l)
abbrev Known (kid : S.Kid) := (kid.J.E.Program → kid.J.E.Table) × G.Streams
abbrev Tables (kid : S.Kid) := kid.J.E.Real × ((z : kid.J.E.Hash) → Option (Hash.Ans _ z)) × ((z : G.Hash) → Option z.Ans)
/-- The uniform distribution on the streams under a label. -/
def rawLaw (kid : S.Kid) (l : Label kid) : PMF (Y.Raw kid l) :=
  let x : Y.keying.Other := ⟨kid, l⟩
  unif (Y.keying.Out x)
/-- The engine in query form, the oracles and the reads, with known values from `known`. -/
def fills (kid : S.Kid) (known : Known kid) : (c : Needs kid) → Tables kid × Raws Y kid →
    Prog Empty (fun _ => Unit) (c.Ans × Tables kid × Raws Y kid)
  | .inl (.inl c), ((s, T, T'), g) => (fun y => (y.1.1, (y.1.2, y.2.1, T'), y.2.2)) <$> (asks kid.J.X c s).serve (fun
      | .inl z, (T, g) => (fun y => (y.1, y.2, g)) <$> fetch (Hash.law _) z T
      | .inr (_, P, u), (T, g) =>
        if Secret C kid (.inl u) then (fun y => (Y.read₁ _ P u y.1, T, y.2)) <$> fetch (rawLaw Y kid) (.inl u) g
        else pure (answersOf (known.1 P) u, T, g)) (T, g)
  | .inl (.inr z), ((s, T, T'), g) => (fun y => (y.1, (s, T, y.2), g)) <$> fetch G.uniform z T'
  | .inr (_, u), (w, g) =>
    if Secret C kid (.inr u) then (fun y => (Y.read₂ u y.1, w, y.2)) <$> fetch (rawLaw Y kid) (.inr u) g
    else pure (valuesOf known.2 u, w, g)
/-- The parties with the engine and oracles, the hidden streams so far, and the known values. -/
abbrev Cell (kid : S.Kid) := Store kid × Raws Y kid × Option (Known kid)
def Cell.start (kid : S.Kid) : Cell Y kid := (Stores.start kid, fun _ => none, none)
/-- The known values after a call. -/
def noted (kid : S.Kid) (w : Cell Y kid) : kid.J.Calls → Option (Known kid)
  | .inr (.fix table streams _) => if w.1.1.known = none then some (table, streams) else w.2.2
  | _ => w.2.2
def Cell.answer (kid : S.Kid) (key : G.H → G.Wires) (x : kid.J.Calls) (w : Cell Y kid) : PMF (kid.J.Answers x × Cell Y kid) :=
  (law ((asking H C kid key x w.1.1).serve (fills Y C kid ((noted Y kid w x).getD (Classical.arbitrary _))) (w.1.2, w.2.1))).map
    fun y => (y.1.1, (y.1.2, y.2.1), y.2.2, noted Y kid w x)
variable (cap : ℕ) (strong : Bool)
def Forged (kid : S.Kid) (key : G.H → G.Wires) (st : kid.J.State) (m : Bytes) (σ : Sig) : Prop :=
  accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 kid.pk.2) m σ = pure True ∧ st.attempts C ≤ cap ∧
    if strong then ¬ st.GivenOn H C kid.pk key m σ else ¬ st.Signed C m
def cells : Family S where
  σ := Cell Y
  start kid := pure (Cell.start Y kid)
  answer := Cell.answer Y H C
  wins kid key w := Forged H C cap strong kid key (w.elim (.start _) (·.1.1))
/-- A name for the key with the seed `rho` and the secret `s`. -/
abbrev kidOf (S : Suite Γ G) (rho : Rho) (s : Pair) : S.Kid := (Classical.arbitrary _, rho, image (S.K.expandA rho) s)
/-- The points of `C⁺` after a call: those that come with the ask that names known streams. -/
def pointed (kid : S.Kid) (st : kid.J.State) (y y' : G.H → G.Wires) : kid.J.Calls → G.H → G.Wires
  | .inr (.fix ..) => if st.known = none then y' else y
  | _ => y
/-- One such world, in which all parties hold true points. -/
def cell (rho : Rho) (s : Pair) : Single S rho where
  τ := Cell Y (kidOf S rho s) × (G.H → G.Wires)
  first := (Cell.start Y _, 0)
  hand y x u :=
    let y' := pointed (kidOf S rho s) u.1.1.1 u.2 y x
    (Cell.answer Y H C (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y') x u.1).map fun r => (r.1, r.2, y')
  wins u := Forged H C cap strong (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s u.2) u.1.1.1
/-- The engine on tables, with the oracle of runs and the hidden streams of runs so far. -/
abbrev Plain (kid : S.Kid) := (SeedEngine.Setting.real kid.J.X).σ × ((z : G.Hash) → Option z.Ans) × Raws Y kid
def fillsReal (kid : S.Kid) (known : Known kid) : (c : Needs kid) → Plain Y kid → PMF (c.Ans × Plain Y kid)
  | .inl (.inl (.fix _)), (e, w) => ((SeedEngine.Setting.real kid.J.X).answer (.fix known.1) e).map fun y => (y.1, y.2, w)
  | .inl (.inl c), (e, w) => ((SeedEngine.Setting.real kid.J.X).answer c e).map fun y => (y.1, y.2, w)
  | .inl (.inr z), (e, T', g) => (LowerBounds.Exact.law (fetch G.uniform z T')).map fun y => (y.1, e, y.2, g)
  | .inr (_, u), (e, T', g) =>
    if Secret C kid (.inr u) then (LowerBounds.Exact.law (fetch (rawLaw Y kid) (.inr u) g)).map fun y => (Y.read₂ u y.1, e, T', y.2)
    else pure (valuesOf known.2 u, e, T', g)
/-- The world in which batches run on tables and runs still read streams. It starts at its first call. -/
def midway (rho : Rho) (s : Pair) : Single S rho where
  τ := Option ((kidOf S rho s).J.State × Plain Y (kidOf S rho s) × Known (kidOf S rho s) × (G.H → G.Wires))
  first := none
  hand y x u :=
    let kid := kidOf S rho s
    (u.elim ((SeedEngine.Setting.real kid.J.X).start.map fun e =>
      (.start _, (e, fun _ => none, fun _ => none), Classical.arbitrary _, 0)) pure).bind fun u =>
    let y' := pointed kid u.1 u.2.2.2 y x
    let known : Known kid := match x with
      | .inr (.fix table streams _) => if u.1.known = none then (table, streams) else u.2.2.1
      | _ => u.2.2.1
    (lawWith (fillsReal Y C kid known) (asking H C kid (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y') x u.1) u.2.1).map
      fun r => (r.1.1, some (r.1.2, r.2, known, y'))
  wins u := Forged H C cap strong (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s (u.elim 0 (·.2.2.2))) (u.elim (.start _) (·.1))
/-- Calls of a single game, each with named points. -/
abbrev Handed (J : Setup Γ G) := (G.H → G.Wires) × J.Calls
abbrev Handed.Ans {J : Setup Γ G} (c : Handed J) : Type := J.Answers c.2
def hands {rho : Rho} (O : Single S rho) (c : Handed (S.J (S.K.expandA rho))) (u : O.τ) : PMF (c.Ans × O.τ) := O.hand c.1 c.2 u
/-- The counts of `Setup.Keeps` that the price of reading needs. -/
structure Counted {J : Setup Γ G} {α : Type} (D : Prog (Handed J) Handed.Ans α) (n : Counts) : Prop where
  batchHashes : D.Calls (fun | (_, .inl (.inl _)) => true | _ => false) n.batch.hashes
  batchSteps : D.Calls (fun | (_, .inr (.start ..)) | (_, .inr (.join ..)) | (_, .inr (.round ..)) => true | _ => false) n.batch.steps
  salts : D.Calls (fun | (_, .inr (.draw _)) => true | _ => false) n.batch.salts
  batchTests : D.Calls (fun | (_, .inr (.join ..)) | (_, .inr (.verdict ..)) => true | _ => false) n.batch.tests
  names : SeedEngine.Setting.Few (fun c a => J.taken c.2 a) n.batch.names D ∅
  steps : D.Calls (fun | (_, .inr (.run ..)) | (_, .inr (.reply ..)) => true | _ => false) n.steps
  approvals : D.Calls (fun | (_, .inr (.approved ..)) => true | _ => false) n.approvals

/-- The ask names tables that no streams give. -/
def loose (A : Mat) : (S.J A).Calls → Bool
  | .inr (.fix table ..) => decide (¬ ∃ r : (u : (S.J A).E.Use) → Y.Raw₁ A u,
      table = fun p => SeedEngine.Setting.Answers.table fun u => Y.read₁ A p u (r u))
  | _ => false
/-- A class of calls under keys, which may read the matrix. -/
def atKeys (o : (A : Mat) → (S.J A).Calls → Bool) : S.Calls → Bool
  | .inr (.under _ x) => o _ x
  | _ => false

/-! ## The set-up inside the forger -/

variable {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
/-- The code between the levels, the simulator and ideal step of the set-up with the named streams, and its uniform values. -/
structure Front where
  gate : SeedEngine.Setup.Setting.Gate S.E P
  step : ((wiredSimulator W).σ × P.Func) × Y.keying.Named
  draws : (z : P.Draw) → Option (Draw.Ans P z)
def Front.start : PMF (Front Y W) := (wiredSimulator W).first.map fun s => ⟨⟨none, fun _ => none, fun _ => False⟩,
  ((s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), Classical.arbitrary _), fun _ => none⟩
section Through
variable {Q : Type} {R : Q → Type} (engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c))
def floor : (c : KCall Y.keying ⊕ P.Draw) → ((z : P.Draw) → Option (Draw.Ans P z)) →
    Prog Q R (Two (KCall.Ans Y.keying) (Draw.Ans P) c × ((z : P.Draw) → Option (Draw.Ans P z)))
  | .inl (.run (.fix _)), d => pure ((), d)
  | .inl (.run c), d => (·, d) <$> engine c
  | .inl (.fix known), d => do
    let spare ← sample (unif Y.keying.Streams)
    (·, d) <$> engine (.fix fun p => SeedEngine.Setting.Answers.table fun u =>
      Y.read₀ p u (if u.key ∈ hiddenKeys {S.E.plus} then spare (.inl u) else known.at (Classical.arbitrary _) (.inl u)))
  | .inl (.read ..), d => pure (none, d)
  | .inr z, d => fetch (Draw.law P) z d
/-- A call of set-up or engine that reads no stream. -/
def through (c : Above Y W) (f : Front Y W) : Prog Q R (c.Ans × Front Y W) :=
  let up := call (R := Two (Two Wire.Ans Look.Ans) (SeedEngine.Setup.Setting.Down.Ans (K := Y.keying)))
  (fun y => (y.1.1.1, ⟨y.1.1.2, y.1.2, y.2⟩)) <$> ((gate T (fun c => up (.inl c)) (fun c => up (.inr c)) c f.gate).serve
    (onNames T F Wire.opens (wiredSimulator W) {S.E.plus}) f.step).serve (floor Y engine) f.draws
end Through
/-- The values of the streams that the set-up has named. -/
def told (named : Y.keying.Named) (kid : S.Kid) : Known kid :=
  let raw (l : Label kid) : Y.Raw kid l := named.at (Classical.arbitrary _) (.inr (Y.name kid l, ⟨kid, l⟩))
  (fun p => SeedEngine.Setting.Answers.table fun u => Y.read₁ _ p u (raw (.inl u)), Use.table fun u => Y.read₂ u (raw (.inr u)))
/-- The ask that names known streams takes these values. -/
def retold {M : Type → Type 1} {kid : S.Kid} (k : Known kid) (run : (x : kid.J.Calls) → M (kid.J.Answers x)) :
    (x : kid.J.Calls) → M (kid.J.Answers x)
  | .inr (.fix _ _ y) => run (.inr (.fix k.1 k.2 y))
  | x => run x
/-- The engine as the forger reaches it: it names the table. No other call comes this way. -/
def naming : (c : S.E.Call) → S.Caller (Call.Ans S.E c)
  | .fix t => (fun _ => ()) <$> call (R := S.Answers) (.inr (.fix t))
  | .hash z => sample (Hash.law _ z)
  | .draw _ | .start .. | .result .. | .peek .. => pure none
  | .join .. | .reply .. => pure .stop
  | .store .. | .aside .. | .verdict .. => pure ()
def inside : (c : Acts S P W) → Front Y W → S.Caller (c.Ans × Front Y W)
  | .inl (.inl c), f => through Y T F W naming (.inl c) f
  | .inl (.inr (i, m)), f => through Y T F W naming (.inr (.admit (S.holder i) m)) f
  | .inr (.inr (.fix _)), f => pure (.done, f)
  | .inr (.inr (.draw i)), f =>
    if (f.gate.runs (S.holder i)).isSome then (·, f) <$> call (R := S.Answers) (.inr (.draw i)) else pure (.refused, f)
  | .inr (.inr (.under kid x)), f => (·, f) <$> retold (M := fun α => S.Caller (Option α)) (told Y f.step.2 kid)
      (fun x => call (R := S.Answers) (.inr (.under kid x))) x
  | .inr c, f => (·, f) <$> call c
/-- The forger with the set-up inside. -/
def inner (B : S.Attacker W) : S.Forger := do Prod.fst <$> B.serve (inside Y T F W) (← sample (Front.start Y W))
/-- The calls below the parties, over the engine and calls under keys. -/
def routed : (c : Below Y W) → Front Y W → Prog S.Down Down.Ans (c.Ans × Front Y W)
  | .inl c, f => through Y T F W (fun c => call (R := Down.Ans) (.inl c)) c f
  | .inr ⟨kid, key, x⟩, f => (·, f) <$> retold (M := Prog S.Down Down.Ans) (told Y f.step.2 kid)
      (fun x => call (R := Down.Ans) (.inr ⟨kid, key, x⟩)) x
/-- The honest parties over these calls. -/
def atop : (c : Acts S P W) → S.Memory × Unit → Prog (Below Y W) (Below.Ans Y W) (c.Ans × S.Memory × Unit) :=
  parties Y W (fun c => call (R := Below.Ans Y W) (.inl c)) C fun kid key x (_ : Unit) =>
    (·, ()) <$> call (R := Below.Ans Y W) (.inr ⟨kid, key, x⟩)
/-- The forger and the parties, with the set-up below them. -/
def outer (B : S.Attacker W) : Prog S.Down Down.Ans ((S.Kid × Bytes × Sig) × S.Memory × Unit) := do
  Prod.fst <$> (B.serve (atop Y C W) (Keys.memory₀ S)).serve (routed Y T F W) (← sample (Front.start Y W))
end ExactSeeds.SlotBatch.Joined.Proof.Whole
