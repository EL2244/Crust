import ExactSeeds.Robust.Proof.Join.Watch
/-! # The steps of the proof that read accounts or the batches alone -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open scoped ENNReal

/-- A party is ready on two batches with one last digest. -/
def Twice {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (st : J.State) : Prop := ∃ i, ∃ (b b' : ℕ) (B B' : J.Book) (o o' : J.E.Result), b ≠ b' ∧
  (st.party i).books[b]? = some B ∧ (st.party i).books[b']? = some B' ∧ B.out = some o ∧ B'.out = some o' ∧ o.digest = o'.digest
/-- Accounts and answers are simulated first. -/
def HopAccounts : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : J.Caller α) (n : Counts) (F : α × J.State → ℝ≥0∞), J.Fits a.2 → G.Fits → Keeps B n → (∀ r, F r ≤ 1) →
    (∀ x (st : J.State) (notes : G.H → Notes (G := G)), F (x, { st with party := fun i => { st.party i with notes := notes i } }) = F (x, st)) →
  mean (play H a s B) F ≤ mean (unif G.Streams) (fun hid => mean (J.extra.real J.X (plays H a s (reads hid) B))
      fun r => if Twice r.2 then 1 else F r) +
    .ofReal (((n.summaries + n.accounts + n.answers : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg)
/-- The real batches lie within their bound of the ideal world with marks. -/
def ToWatched : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (A : Mat), J.Fits A →
  ∀ (α : Type) (E : Prog J.extra.Call (Extra.Call.Ans J.extra) α) (n : Extra.Counts), n.Bound E →
    statDist (J.extra.real J.X E) ((watched J h).law E) ≤ J.extra.bound J.X n 1
/-- New names, digests and salts seldom meet old values. -/
def ClashRare : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (α : Type)
    (E : Prog J.extra.Call (Extra.Call.Ans J.extra) α) (n : Counts), n.batch.Bound E →
  mean (ran J h E) (fun r => ind r.2.2.clash) ≤ .ofReal
    (3 * ((J.offers n + (n.batch.engine J.E).steps + (n.batch.engine J.E).salts : ℕ) : ℝ) ^ 2 / Fintype.card J.E.Dg)
/-- The first coin of a link is seldom hashed before it is drawn. -/
def GuessRare : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (α : Type)
    (E : Prog J.extra.Call (Extra.Call.Ans J.extra) α) (n : Extra.Counts), n.Bound E →
  mean (ran J h E) (fun r => ind r.2.2.guessed) ≤ .ofReal ((((n.engine J.E).hashes + (n.engine J.E).steps : ℕ) : ℝ) / Fintype.card J.E.K.Λ)
/-- With no clash and no guess, each party becomes ready under the digest under which its batch went on. -/
def NoMiss : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (A : Mat), J.Fits A → G.Fits →
  ∀ (α : Type) (E : Prog J.extra.Call (Extra.Call.Ans J.extra) α), ∀ r ∈ (ran J h E).support, r.2.2.missed → r.2.2.clash ∨ r.2.2.guessed
/-- The game keeps to the counts of the batches. -/
def PlayCounts : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (a : Rho × Mat) (s : Pair)
    (streams : J.State → G.H → G.Streams) (α : Type) (B : J.Caller α) (n : Counts), Keeps B n → n.batch.Bound (plays H a s streams B)
/-- Hidden masks and blinds may stand under last digests in place of names. -/
def Relabel : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : J.Caller α) (F : (α × J.State) × J.Inner' h × Flags J → ℝ≥0∞),
  mean (unif G.Streams) (fun hid => mean (ran J h (plays H a s (reads hid) B)) F) =
    mean (unif G.Streams) fun hid => mean (ran J h (plays H a s (moved hid) B)) F
end ExactSeeds.Robust.Join.Proof
