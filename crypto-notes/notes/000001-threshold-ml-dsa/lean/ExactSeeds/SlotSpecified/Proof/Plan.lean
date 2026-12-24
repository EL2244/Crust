import ExactSeeds.SlotSpecified.Proof.Defs
/-! # The whole protocol on the engine as specified: the steps of the proof -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (real hiddenKeys Few)
open SeedEngine.Specified (Lots Sizes behind beneath)
open SeedEngine.Setup.Setting (Serves)
open scoped ENNReal

/-- The calls of the two oracles under keys. -/
def Act.oracles {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P B} : Act Z P B → Bool
  | .under _ (.hash _) | .under _ (.oracle _) => true
  | _ => false

/-- From the ideal key generation to one key, for any filter and any family of worlds that mirror single games. -/
def Core : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting) (B : Type) (RB : B → Type)
  (E : Rho → Mat) (C : Finset G.H) (k' : ℕ), S.Fits E C k' → G.Fits C k' → ∀ (φ : Type) (Φ : Filter Z P RB φ) (f : φ) (F : Family Z)
    (O : (rho : Rho) → Pair → Single Z rho) (_ : ∀ rho s, Mirrors F (O rho s) s) (A : Attacker Z P RB) (r q : ℕ),
    Few Act.taken (r + 1) A ∅ → A.Calls Act.oracles q →
    mean (lawWith (left Φ C F none 0) A (Left.start F f)) (fun z => ind (Won C F z)) ≤
      ∑ k ∈ range (r + 1), (mean (unif Rho) (fun rho => mean Stock.key fun s =>
        inside Φ C F (O rho s) (image (S.K.expandA rho) s) k A f) + q / 2 ^ 256)

/-- Set-up and layer are a filter. -/
def Filters : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting) (B : Type)
  (RB : B → Type) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) opens (V : P.Simulator B RB) ω g,
  ∃ Φ : Filter Z P RB (Front Z V), Φ.go = through T F opens V ω g ∧ Φ.told = Front.told

/-- A family of filters, one for each draw of the layer. -/
structure Filtered {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
    (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB) where
  at' : Lots Z.Y₀ × Z.top.long.Streams → Filter Z P RB (Front Z V)
  go : ∀ x, (at' x).go = through T F opens V x.1 x.2
  told : ∀ x, (at' x).told = Front.told

/-- The plain ideal world behind the layer is the ideal key generation with worlds apart. -/
def ToCells : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting) (B : Type)
  (RB : B → Type) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) opens (V : P.Simulator B RB) (Φ : Filtered T F opens V)
  (H : Bytes → Out) (C : Finset G.H) cap strong (z : Sizes) (A : Attacker Z P RB), Z.Fits S.K.expandA C z →
  behind S.X (filling Z.fill₀) {S.E.plus} (Classical.arbitrary _) (S.π.world S.X)
      (beneath T F opens V (whole H C cap strong A)) True ≤
    mean (unif (Lots Z.Y₀ × Z.top.long.Streams)) fun x => mean V.first fun v =>
      mean (lawWith (left (Φ.at' x) C (cells Z C H cap strong) none 0) A (Left.start _ (front₀ V v x.1.2)))
        fun r => ind (Won C (cells Z C H cap strong) r)

/-- The worlds apart mirror the one with true points. -/
def CellsMirror : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (C : Finset G.H) cap strong
  (rho : Rho) (s : Pair), Nonempty (Mirrors (cells Z C H cap strong) (cell Z C rho H cap strong s) s)

/-- All that stands around the planted key is one program, which keeps to the counts. -/
def Around : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting) (B : Type)
  (RB : B → Type) (C : Finset G.H) (φ : Type) (Φ : Filter Z P RB φ) (f : φ) (F : Family Z) (rho : Rho) (t : Vec 6 Fq) (k : ℕ)
  (A : Attacker Z P RB) m n c, Keeps A m n c →
  ∃ D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig), Tally D n c ∧ ∀ O : Single Z rho, inside Φ C F O t k A f = alone O D

/-- One key is an environment of the engine as specified, on random functions. -/
def ToKeyed : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (C : Finset G.H) cap strong
  (rho : Rho) (s : Pair) (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)),
  let J := S.J (S.K.expandA rho)
  alone (cell Z C rho H cap strong s) D = SeedEngine.Specified.keyed J.X (filling (Z.fill _)) {J.E.plus} (Classical.arbitrary _)
    (hiddenKeys {J.E.plus}) (env C H cap strong s D) True

/-- This environment keeps to the counts. -/
def EnvKeeps : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (C : Finset G.H) cap strong
  (rho : Rho) (s : Pair) (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) n c, Tally D n c →
  SeedEngine.Specified.Keeps (env C H cap strong s D) (raw n.batch) n.batch.hashes (n.streams G 1 + c)

/-- The plain engine behind the layer that reads known streams as they stood. -/
def settledWorld {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {A : Mat} (ω : Lots (Z.Y A)) (g : (Z.low A).long.Streams)
    (E : (Z.low A).Holder Prop) : ℝ≥0∞ :=
  (real (S.J A).X).law (Prod.fst <$> E.serve (settled (S.J A).X (filling (Z.fill A)) ω g) (notes₀ _ ω.2)) True

/-- Known streams of runs may be read from the pages as they stood when keys were named. -/
def Late : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (C : Finset G.H) cap strong
  (z : Sizes) (rho : Rho) (s : Pair) (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) n c,
  Z.Fits S.K.expandA C z → Tally D n c →
  let A := S.K.expandA rho
  let J := S.J A
  behind J.X (filling (Z.fill A)) {J.E.plus} (Classical.arbitrary _) (real J.X) (env C H cap strong s D) True ≤
    mean (unif (Lots (Z.Y A) × (Z.low A).long.Streams)) (fun x => settledWorld x.1 x.2 (env C H cap strong s D)) + .ofReal
      (((((Z.Y A).first.keys + z.most * (2 ^ 16 * Fintype.card J.E.Sets)) * (n.batch.hashes + n.batch.steps) : ℕ) : ℝ) ^ 2 /
        Fintype.card J.E.Dg)

/-- The layer moves above the parties, and runs read values in place of streams. -/
def ToSeat : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (C : Finset G.H) cap strong
  (z : Sizes) (rho : Rho) (s : Pair) (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) n c,
  Z.Fits S.K.expandA C z → Tally D n c →
  let A := S.K.expandA rho
  mean (unif (Lots (Z.Y A) × (Z.low A).long.Streams)) (fun x => settledWorld x.1 x.2 (env C H cap strong s D)) ≤
    mean (unif (Lots (Z.Y A) × (Z.low A).long.Streams)) (fun x => alone (seated Z C rho H cap strong s x.1 x.2) D) +
      .ofReal (2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals) * z.δ)

/-- The game for one key against the written forger. -/
def BackIs : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting) (B : Type)
  (RB : B → Type) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) opens (V : P.Simulator B RB) (Φ : Filtered T F opens V)
  (H : Bytes → Out) (C : Finset G.H) cap strong (r : ℕ) (A : Attacker Z P RB),
  ∑ j ∈ range (r + 1), mean (unif Rho) (fun rho => mean Stock.key fun s =>
    mean (unif (Lots Z.Y₀ × Z.top.long.Streams)) fun x => mean V.first fun v =>
      mean (unif (Lots (Z.Y (S.K.expandA rho)) × (Z.low (S.K.expandA rho)).long.Streams)) fun y =>
        inside (Φ.at' x) C (cells Z C H cap strong) (seated Z C rho H cap strong s y.1 y.2) (image (S.K.expandA rho) s) j A
          (front₀ V v x.1.2)) =
  (r + 1 : ℕ) * (World.plain H S.K.expandA).env.law (game S.J H S.K.expandA C cap strong (toOne T F opens V H C r A)) True
end ExactSeeds.SlotBatch.Joined.Specified.Proof
