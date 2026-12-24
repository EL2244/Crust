import ExactSeeds.SlotBatch.Proof.Joined.WholeDefs
/-! # The whole protocol: the steps of the proof -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (streamed)
open SeedEngine.Setup.Setting (Serves Wire beneath wiredSimulator)
open Keys (Family Single Mirrors low lowOn upper upper₀ desk₀ memory₀ Won single)
open scoped ENNReal

/-- The premises that the steps read. -/
structure Given {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (C : Finset G.H) (k : ℕ)
    (δ : ℝ) (apart : ℕ) : Prop where
  keys : S.Fits S.K.expandA C k
  batches : ∀ A, (S.J A).Fits A C k
  runs : G.Fits C k
  reads : Y.Reads δ apart

/-- The set-up may stand inside the forger or below the parties. -/
def Swap : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (C : Finset G.H) (P : SeedEngine.Setup.Setting)
  (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (B : S.Attacker W) (γ : Type)
  (g : (c : S.Down) → γ → PMF (c.Ans × γ)) (z : γ),
  lawWith g ((inner Y T F W B).serve (Keys.parties C) (memory₀ S)) z = lawWith g (outer Y C T F W B) z
/-- The forger with the set-up inside keeps to the counts. -/
def InnerKeeps : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting)
  (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (B : S.Attacker W) m n q,
  B.Keeps m n q → Suite.Keeps (inner Y T F W B) m n
/-- The ideal world of set-up and engine is the ideal key generation with worlds in query form. -/
def ToCells : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H)
  (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) k δ apart cap strong
  (B : S.Attacker W), Given Y C k δ apart →
  streamed {S.E.plus} (Classical.arbitrary _) (S.π.world S.X)
      (beneath T F Wire.opens (wiredSimulator W) {S.E.plus} (whole Y W H C cap strong B)) True ≤
    mean (lawWith (under (low (cells Y H C cap strong) none 0) upper) (outer Y C T F W B)
      (upper₀ S, desk₀ S, fun _ => none, False)) fun z => ind (Won (cells Y H C cap strong) C (z.1.1, z.1.2, z.2))
/-- The worlds in query form mirror the one with true points. -/
def CellsMirror : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) cap strong
  (rho : Rho) (s : Pair), Nonempty (Mirrors (cells Y H C cap strong) (cell Y H C cap strong rho s) s)
/-- All that stands around the planted key is one program, which keeps to the counts. -/
def Around : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H) (F : Family S) (rho : Rho) (t : Vec 6 Fq) (k : ℕ)
  (B : S.Forger) m n, Suite.Keeps B m n →
  ∃ D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig), Counted D n ∧
    (∀ o, B.Calls (atKeys o) 0 → D.Calls (fun c => o _ c.2) 0) ∧ ∀ O : Single S rho,
    mean (lawWith (Keys.right F C O t k) B (Keys.Right.start F O)) (fun z => ind (O.wins z.2.2.2.2.2 z.1.2.1 z.1.2.2)) =
      mean (lawWith (hands O) D O.first) fun z => ind (O.wins z.2 z.1.1 z.1.2)
/-- From the engine in query form on streams to the engine on tables. -/
def ToTables : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) k δ apart
  cap strong (rho : Rho) (s : Pair) (D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig)) n,
  Given Y C k δ apart → Counted D n → D.Calls (fun c => loose Y _ c.2) 0 →
  let O := cell Y H C cap strong rho s
  let O' := midway Y H C cap strong rho s
  mean (lawWith (hands O) D O.first) (fun z => ind (O.wins z.2 z.1.1 z.1.2)) ≤
    mean (lawWith (hands O') D O'.first) (fun z => ind (O'.wins z.2 z.1.1 z.1.2)) +
      .ofReal ((S.J (S.K.expandA rho)).E.readCost n.batch (n.batch.steps + n.batch.tests) δ apart)
/-- From reads of streams in runs to the game for one key. -/
def ToSingle : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) k δ apart
  cap strong (rho : Rho) (s : Pair) (D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig)) n,
  Given Y C k δ apart → Counted D n →
  let O := midway Y H C cap strong rho s
  let O' := single S H C cap strong rho s
  mean (lawWith (hands O) D O.first) (fun z => ind (O.wins z.2 z.1.1 z.1.2)) ≤
    mean (lawWith (hands O') D O'.first) (fun z => ind (O'.wins z.2 z.1.1 z.1.2)) +
      .ofReal (2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals) * δ)
/-- The game for one key against the written forger. -/
def BackIs : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H)
  (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) k δ apart cap strong (r : ℕ)
  (B : S.Attacker W), Given Y C k δ apart →
  ∑ j ∈ range (r + 1), mean (unif Rho) (fun rho => mean Stock.key fun s =>
    mean (lawWith (under (lowOn (cells Y H C cap strong) (single S H C cap strong rho s) (image (S.K.expandA rho) s) j) upper)
      (outer Y C T F W B) (upper₀ S, desk₀ S, fun _ => none, none))
      fun z => ind ((single S H C cap strong rho s).wins z.2.2.2.2 z.1.1.2.1 z.1.1.2.2)) ≤
  (r + 1 : ℕ) * (World.plain H S.K.expandA).env.law (game S.J H S.K.expandA C cap strong (toOne Y T F W H C r B)) True
end ExactSeeds.SlotBatch.Joined.Proof.Whole
