import ExactSeeds.SlotBatch.Statement.Keys
/-! # Many keys on slots: the reduction to one key, and the claims

The reduction and the claims are those of `Joined.Statement.KeyClaims`, whose header says what the reduction costs. One point is new. At a
spoil of key generation the simulator of the engine runs the written sampler, as in `Statement.KeyEngine`, and makes no conditional draw. The figure for many keys
stands for the whole protocol only, in `Statement.WholeCalls`, `DeployedClaims`, `Written`, `WrittenMore`, `Runs` and `RunsMore`, and `Statement.Met` says that the premises can be met. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash user frontBy sampler)
open Prep.Key (generating)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)

/-! ## The reduction -/

/-- The two simulators, the ideal step, the table of the oracle, the number of seeds drawn, and the run of the planted key. -/
structure Bench where
  (sim : S.E.Sim) (pages : Prep.Key.Book S.E S.K.c S.K.g) (state : Prep.Key.State S.E × ℕ × Option S.E.Dg)
  (table : (z : S.E.Hash) → Option (Hash.Ans S.E z))
def Bench.start : S.Bench :=
  ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, fun _ => none,
    ((⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, fun _ => none), 0, none), fun _ => none⟩
variable {S} (rho : Rho) (t : Vec 6 Fq) (k : ℕ)
/-- The ideal step, in which the draw of number `k` gives the seed `rho` and `t`. A stand-in with the image `t` takes the place of the key. A
later spoil of this run shows it, which loses nothing, since nobody stores a spoiled key. The points that it gives are never read. -/
def plants : (c : S.E.User ⊕ Prep.Key.Ask S.E) → Prep.Key.State S.E × ℕ × Option S.E.Dg →
    Prog S.E.Hash (Hash.Ans S.E) (Two (User.Ans S.E) Prep.Key.Ask.Ans c × Prep.Key.State S.E × ℕ × Option S.E.Dg)
  | .inl c, ((s, v), z) => (fun a => (a.1, (a.2, v), z)) <$> user S.X c s
  | .inr c, ((s, v), n, p) =>
    let step := generating S.π.matching S.K.reading S.K.expandA c
    if h : ∃ rid, c = .draw rid ∧ v rid = none ∧ ∃ R ∈ s.records rid, R.Joined then
      if n = k then (fun a => (a.1, a.2, n + 1, some h.choose)) <$> step (s, update v h.choose (some (rho, standIn t)))
      else (fun a => (a.1, a.2, n + 1, p)) <$> step (s, v)
    else (fun a => (a.1, a.2, n, p)) <$> step (s, v)
/-- A call of the engine for key generation. -/
def Bench.answer {Q : Type} {R : Q → Type} (c : S.E.Call) (b : S.Bench) : Prog Q R (Call.Ans S.E c × S.Bench) :=
  let up := call (R := Two (User.Ans S.E) (Prep.Key.Ask.Ans (G := S.E)))
  (fun y => (y.1.1.1.1, ⟨y.1.1.1.2, y.1.1.2, y.1.2, y.2⟩)) <$>
    ((((frontBy S.X S.π.matching (sampler S.K.tools) c b.sim).serve (fun
      | .inl c, pages => (·, pages) <$> up (.inl c)
      | .inr c, pages => (Prep.Key.simulator S.π.link S.π.matching c pages).via fun y => up (.inr y)) b.pages).serve
      (plants rho t k) b.state).via fun z => call (R := Two R (Hash.Ans S.E)) (.inr z)).serve (keeps (Hash.law S.E)) b.table
/-- The points of `C⁺` on the planted key, as they were named at the first pass. -/
def Bench.named (b : S.Bench) (l : G.H) : G.Wires :=
  (((b.state.2.2.bind b.state.1.1.records).bind (·.first)).map (·.2)).elim 0 fun y => S.spread fun s x => y s x (S.holder l)
/-- A call under the planted key goes on, and the known streams go with the points `y`. -/
def handOn {rho' : Rho} (e : rho' = rho) (y : G.H → G.Wires) (x : (S.J (S.K.expandA rho')).Calls) :
    (S.J (S.K.expandA rho)).Caller ((S.J (S.K.expandA rho')).Answers x) :=
  e ▸ match x with
    | .inr (.fix table streams _) => call (R := Setup.Answers _) (.inr (.fix table streams y))
    | x => call x
variable (S) in
/-- The calls of the honest parties in key generation: the engine, and calls under a key with the stored points. -/
abbrev Down := S.E.Call ⊕ (kid : S.Kid) × (G.H → G.Wires) × kid.J.Calls
abbrev Down.Ans : S.Down → Type := Two (Call.Ans S.E) fun y => y.1.J.Answers y.2.2
variable (H : Bytes → Out) (C : Finset G.H)
/-- Calls under the planted key go on from its draw, and all others are answered here. -/
def sorts : (c : S.Down) → S.Bench × S.Worlds → (S.J (S.K.expandA rho)).Caller (c.Ans × S.Bench × S.Worlds)
  | .inl c, (b, w) => (fun y => (y.1, y.2, w)) <$> b.answer rho t k c
  | .inr ⟨kid, key, x⟩, (b, w) =>
    if e : kid.2.1 = rho ∧ kid.2.2 = t ∧ b.state.2.2 = some kid.1 then (·, b, w) <$> handOn rho e.1 b.named x
    else (fun y => (y.1, b, y.2)) <$> apart H C kid key x w
/-- The forger for one key, which guesses among `n + 1` draws of a seed. -/
def guess (n : ℕ) (B : S.Forger) : Joined.Forger S.J := fun pk =>
  if e : S.K.expandA pk.1.1 = pk.1.2 then e ▸ do
    let k ← sample (unif (Fin (n + 1)))
    let down (c : S.Down) := call (R := Down.Ans) c
    let parties := host (fun c => down (.inl c)) C fun kid key x (_ : Unit) => (·, ()) <$> down (.inr ⟨kid, key, x⟩)
    (·.1.1.2) <$> (B.serve parties (⟨0, fun _ => [], fun _ _ => none⟩, ())).serve (sorts pk.1.1 pk.2 k H C) (.start S, fun _ => none)
  else pure ([], ⟨[], 0, 0⟩)

/-! ## Counts -/

/-- A class of calls under keys. -/
def onKeys (o : ∀ {J : Setup Γ G}, J.Calls → Bool) : S.Calls → Bool
  | .inr (.under _ x) => o x
  | _ => false
/-- The input of a start of key generation that the party takes. -/
def taken : (c : S.Calls) → S.Answers c → Option S.E.Name
  | .inr (.start _ x), .named .. => some x
  | _, _ => none
/-- The key and input of a start of a batch that the party takes. -/
def takenUnder : (c : S.Calls) → S.Answers c → Option ((kid : S.Kid) × kid.J.E.Name)
  | .inr (.under kid x), some a => (⟨kid, ·⟩) <$> kid.J.taken x a
  | _, _ => none
/-- The program keeps to the counts `m` in key generation, and to the counts `n` under all keys together. -/
structure Keeps {α : Type} (B : S.Caller α) (m : SeedEngine.Setting.Counts) (n : Counts) : Prop where
  keyHashes : B.Calls Sum.isLeft m.hashes
  keySteps : B.Calls (fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false) m.steps
  keySalts : B.Calls (fun | .inr (.draw _) => true | _ => false) m.salts
  keyTests : B.Calls (fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) m.tests
  keyNames : SeedEngine.Setting.Few taken m.names B ∅
  batchHashes : B.Calls (onKeys fun | .inl (.inl _) => true | _ => false) n.batch.hashes
  batchSteps : B.Calls (onKeys fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false) n.batch.steps
  salts : B.Calls (onKeys fun | .inr (.draw _) => true | _ => false) n.batch.salts
  batchTests : B.Calls (onKeys fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) n.batch.tests
  names : SeedEngine.Setting.Few takenUnder n.batch.names B ∅
  hashes : B.Calls (onKeys fun | .inl (.inr _) => true | _ => false) n.hashes
  steps : B.Calls (onKeys fun | .inr (.run ..) | .inr (.reply ..) => true | _ => false) n.steps
  tests : B.Calls (onKeys fun | .inr (.reply _ _ _ (some _)) => true | _ => false) n.tests
  approvals : B.Calls (onKeys fun | .inr (.approved ..) => true | _ => false) n.approvals
end Suite

/-! ## The claims -/

/-- **Many keys from the engine reduce to one ideal key,** at a factor for the runs of key generation, the bound of the engine
for these runs, and a guess of the seed for each call of an oracle under a key. -/
def KeysReduce : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H)
    (cap k r : ℕ) (strong : Bool) (B : S.Forger) (m : SeedEngine.Setting.Counts) (n : Counts),
    S.Fits expandA C k → G.Fits C k → Suite.Keeps B m n → m.names ≤ r + 1 →
  S.game H C cap strong B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) *
    ((World.plain H expandA).Pr (game S.J H expandA C cap strong (Suite.guess H C r B)) + (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256)
/-- The forger for one key keeps to the counts under all keys. -/
def KeysCounted : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H) (r : ℕ) (B : S.Forger)
    (m : SeedEngine.Setting.Counts) (n : Counts), Suite.Keeps B m n → ∀ pk, Setup.Keeps (Suite.guess H C r B pk) n
/-- **Unforgeability with key generation on the engine.** A forger that corrupts at most `f` holders and the coordinator, while
honest parties take at most `r + 1` inputs for key generation and at most `Q` attempts go on under the winning key, gives a forger of
the stock signer with `L + 1` passes and all of `t` given, which asks for at most `Q` signatures. -/
def KeysUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (C : Finset G.H) (Q L k r : ℕ) (B : S.Forger) (m : SeedEngine.Setting.Counts) (n : Counts) (ε : ℝ),
    S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) → G.Fits C k → Suite.Keeps B m n → m.names ≤ r + 1 →
    (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let T := Γ.setting
  let B' := Online.toStock W T L (toOnline S.J h W C Q (Suite.guess H C r B))
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + ε + G.bound n.runs k
  S.game H C Q false B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) * (each + T.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * T.term (expandA rho))) + Q / 2 ^ 299)) ∧
  S.game H C Q true B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) * (each + T.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm T L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
/-- **A signed message was approved** by all honest members of a set of approvers, so by at least one honest party, whatever points,
streams and answers the parties under a key get. -/
def ApprovedOn : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (pk : Online.Key)
    (Q : Type) (R : Q → Type) (lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y))
    (read : J.State → G.H → G.Sight → Prog Q R G.Streams) (α : Type)
    (B : Prog ((G.H → G.Wires) × J.Calls) (fun y => J.Answers y.2) α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × J.State => ∀ m, r.2.Signed C m → ∃ S : Finset G.H, #S = Γ.approvers ∧
      (∀ j ∈ S, j ∉ C → m ∈ (r.2.party j).mind.approves) ∧ ∃ j ∈ S, j ∉ C)
    (B.serve (fun y : (G.H → G.Wires) × J.Calls => Setup.hostOn lift H C pk y.1 read y.2) (.start J))
end ExactSeeds.SlotBatch.Joined
