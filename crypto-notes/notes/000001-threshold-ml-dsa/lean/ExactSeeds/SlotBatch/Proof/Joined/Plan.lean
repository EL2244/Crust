import ExactSeeds.SlotBatch.Proof.Joined.Watch
/-! # The steps of the proof that read the engine alone -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call real)
open scoped ENNReal

/-- The real engine lies within its bound of the ideal world with marks. -/
def ToWatched : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (A : Mat) (C : Finset G.H) (k : ℕ),
  J.Fits A C k → ∀ (α : Type) (E : Prog J.E.Call (Call.Ans J.E) α) (n : SeedEngine.Setting.Counts), n.Bound E →
    statDist ((real J.X).law E) ((watched J h).law E) ≤ SeedEngine.Setting.bound J.X n k 1
/-- New names, digests and salts seldom meet old values. -/
def ClashRare : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (α : Type)
    (E : Prog J.E.Call (Call.Ans J.E) α) (n : Counts), n.batch.Bound E →
  mean (ran J h E) (fun r => ind r.2.2.clash) ≤
    .ofReal (3 * ((n.offers + n.batch.steps + n.batch.salts : ℕ) : ℝ) ^ 2 / Fintype.card J.E.Dg)
/-- The first coin of a link is seldom hashed before it is drawn. -/
def GuessRare : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (α : Type)
    (E : Prog J.E.Call (Call.Ans J.E) α) (n : SeedEngine.Setting.Counts), n.Bound E →
  mean (ran J h E) (fun r => ind r.2.2.guessed) ≤ .ofReal (((n.hashes + n.steps : ℕ) : ℝ) / Fintype.card J.E.K.Λ)
/-- With no clash and no guess, each party passes under the digest under which its batch went on. -/
def NoMiss : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (A : Mat) (C : Finset G.H) (k : ℕ),
  J.Fits A C k → #C ≤ Γ.f → ∀ (α : Type) (E : Prog J.E.Call (Call.Ans J.E) α),
    ∀ r ∈ (ran J h E).support, r.2.2.missed → r.2.2.clash ∨ r.2.2.guessed
/-- The game keeps to the counts of the engine. -/
def PlayCounts : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat)
    (s : Pair) (streams : J.State → G.H → G.Streams) (α : Type) (B : J.Caller α) (n : Counts), Keeps B n →
  n.batch.Bound (plays H C a s streams B)
/-- Hidden masks and blinds may stand under last digests in place of names. -/
def Relabel : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (C : Finset G.H)
    (a : Rho × Mat) (s : Pair) (α : Type) (B : J.Caller α) (F : (α × J.State) × J.Inner h × Flags J → ℝ≥0∞),
  mean (unif G.Streams) (fun hid => mean (ran J h (plays H C a s (reads C hid) B)) F) =
    mean (unif G.Streams) fun hid => mean (ran J h (plays H C a s (moved C hid) B)) F
end ExactSeeds.SlotBatch.Joined.Proof
