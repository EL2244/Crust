import ExactSeeds.SlotBatch.Proof.Joined.KeysDefs
/-! # Many keys: the steps of the proof -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real frontBy sampler)
open scoped ENNReal

/-- The facts on the world with true keys last, where the set of inputs grows by those that are taken. -/
def GoodStays : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (E : Rho → Mat) (C : Finset G.H) (k' : ℕ), S.Fits E C k' →
  G.Fits C k' → ∀ (F : Family S) o k, Good F ∅ (Left.start F) ∧ ∀ (x : S.Calls) (u : Left F) N, Good F N u →
    ∀ r ∈ (left F C o k x u).support, Good F (N ∪ (taken x r.1).toFinset) r.2
/-- A seed is seldom drawn under which an oracle was called before. -/
def HitRare : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (E : Rho → Mat) (C : Finset G.H) (k' : ℕ), S.Fits E C k' →
  G.Fits C k' → ∀ (F : Family S) k (α : Type) (B : S.Caller α) (q : ℕ), B.Calls (onKeys Sum.isLeft) q →
    mean (lawWith (left F C none k) B (Left.start F)) (fun r => ind r.2.2.2.2.2) ≤ q / 2 ^ 256
/-- From the ideal key generation to one key, for any family of worlds that mirror single games. -/
def Core : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (E : Rho → Mat) (C : Finset G.H) (k' : ℕ), S.Fits E C k' →
  G.Fits C k' → ∀ (F : Family S) (O : (rho : Rho) → Pair → Single S rho) (_ : ∀ rho s, Mirrors F (O rho s) s) (B : S.Forger)
    (r q : ℕ), SeedEngine.Setting.Few taken (r + 1) B ∅ → B.Calls (onKeys Sum.isLeft) q →
    mean (lawWith (left F C none 0) B (Left.start F)) (fun z => ind (Won F C z)) ≤
      ∑ k ∈ range (r + 1), (mean (unif Rho) (fun rho => mean Stock.key fun s =>
        mean (lawWith (right F C (O rho s) (image (S.K.expandA rho) s) k) B (Right.start F (O rho s))) fun z =>
          ind ((O rho s).wins z.2.2.2.2.2 z.1.2.1 z.1.2.2)) + q / 2 ^ 256)

section Concrete
variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
/-- The worlds of the game. -/
def worlds : Family S where
  σ kid := kid.J.World
  start _ := Setup.World.start
  answer kid := Setup.World.answer H C kid.pk
  wins kid key w m σ :=
    let st : kid.J.State := w.elim (.start _) (·.1.1)
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 kid.pk.2) m σ = pure True ∧ st.attempts C ≤ cap ∧
      if strong then ¬ st.GivenOn H C kid.pk key m σ else ¬ st.Signed C m
/-- The parties of the game for one key, with the hidden streams of runs in the state. -/
def oneKey {J : Setup Γ G} (a : Rho × Mat) (s : Pair) (x : J.Calls) (w : J.World) : PMF (J.Answers x × J.World) :=
  (under (under (real J.X).answer (keeps G.uniform)) (Setup.host H C a s (Setup.reads C w.2)) x w.1).map fun y => (y.1, y.2, w.2)
/-- The game for one key, which starts at its first call. -/
def single (rho : Rho) (s : Pair) : Single S rho where
  τ := Option (S.J (S.K.expandA rho)).World
  first := none
  hand y x u := lawWith (fun x (u : Option _) => ((u.elim Setup.World.start pure).bind
    (oneKey H C (rho, S.K.expandA rho) s x)).map fun z => (z.1, some z.2)) (handOn rho rfl y x) u
  wins u m σ :=
    let a := (rho, S.K.expandA rho)
    let st : (S.J a.2).State := u.elim (.start _) (·.1.1)
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of a (image a.2 s)) m σ = pure True ∧ st.attempts C ≤ cap ∧
      if strong then ¬ st.Given H C a s m σ else ¬ st.Signed C m
end Concrete

/-- The worlds of the game mirror the game for one key. -/
def Mirrored : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
  (rho : Rho) (s : Pair), Nonempty (Mirrors (worlds S H C cap strong) (single S H C cap strong rho s) s)
/-- The game over the two simulators and the ideal step. -/
def GameIs : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
  (B : S.Forger),
  ((Prep.Key.simulated S.π.link S.K.reading S.K.expandA S.π.matching S.X).served
    (frontBy S.X S.π.matching (sampler S.K.tools)) (Bench.start S).sim).law (play H C cap strong B) True =
  mean (lawWith (left (worlds S H C cap strong) C none 0) B (Left.start _)) fun z => ind (Won (worlds S H C cap strong) C z)
/-- The game for one key against the forger that guesses. -/
def GuessIs : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (H : Bytes → Out) (C : Finset G.H) (cap r : ℕ) (strong : Bool)
  (B : S.Forger),
  (r + 1 : ℕ) * (World.plain H S.K.expandA).env.law (game S.J H S.K.expandA C cap strong (guess H C r B)) True =
  ∑ k ∈ range (r + 1), mean (unif Rho) fun rho => mean Stock.key fun s =>
    mean (lawWith (right (worlds S H C cap strong) C (single S H C cap strong rho s) (image (S.K.expandA rho) s) k) B
      (Right.start _ _)) fun z => ind ((single S H C cap strong rho s).wins z.2.2.2.2.2 z.1.2.1 z.1.2.2)
end ExactSeeds.SlotBatch.Joined.Proof.Keys
