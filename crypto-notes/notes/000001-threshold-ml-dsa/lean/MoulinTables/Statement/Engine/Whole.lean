import MoulinTables.Statement.Engine.Solvers
import MoulinTables.Statement.Fine
import MoulinTables.Statement.Lattices

/-! # Frazil on the engine as specified, in three rounds: the whole bound in one claim

`DeployedOnDigests`, `TopNumbers`, `SetupFigures` and `FineAsSpecified` together. The chance of a forgery is at most the advantages of the written solvers against the KEM, the PRF under pair
keys and the three hashes of the set-up, plus one number, plus the power of the advantage of the written key-only forger. The models and their limits are those of `Engine/Digested`. -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Common.Ladder Finset SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)

/-- The sizes of `TopNumbers` and of `SetupFigures`. -/
structure Sizes {p : Profile} {F : Frame p} {C C'} (V : Build (F.setting C C')) (L : Layers V) (z : Specified.Sizes) (b : ℕ) (ε δ : ℝ) : Prop where
  frame : p.N ≤ 25 ∧ F.most ≤ 512 ∧ Fintype.card F.Dg = 2 ^ 512 ∧ Fintype.card F.Mac = 2 ^ 256 ∧ #F.family ≤ 2 ^ 16 ∧ ε ≤ bits 256
  build : Fintype.card V.Y.Fresh = 2 ^ 512 ∧ Fintype.card V.S.Key = 2 ^ 256 ∧ V.Y.first.keys ≤ 2 ∧ b ≤ 2 ^ 32
  reads : z.k = 2 ^ 256 ∧ z.link = 0 ∧ z.apart ≤ 1 ∧ z.most ≤ 4 ∧ z.δ ≤ 1 / 2 ^ 247 ∧ z.η ≤ 1 / 2 ^ 260
  layers : Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512 ∧ δ ≤ 1 / 2 ^ 260
  setup : Fintype.card V.P.K = 2 ^ 256 ∧ Fintype.card V.P.Dg = 2 ^ 512 ∧ Fintype.card V.P.Id ≤ 2 ^ 64 ∧ Fintype.card V.P.H ≤ 32
/-- The caps on calls of `TopNumbers`. -/
def Capped (c : Tally) (q r : ℕ) : Prop := c.h ≤ 2 ^ 128 ∧ c.raw ≤ 2 ^ 128 ∧ c.fn ≤ 2 ^ 128 ∧ c.h' ≤ 2 ^ 127 ∧ c.moves ≤ 2 ^ 127 ∧ q ≤ 2 ^ 127 ∧
  r ≤ 2 ^ 127 ∧ c.steps ≤ 2 ^ 99 ∧ c.items ≤ 2 ^ 100

/-- **The whole bound,** at up to `2^65` attempts and `s` signing moves. All terms that name no solver sum to under `1.003 · 2^-94`, and the key-only forger calls the hash at most
`h + 1088 s` times. Its advantage is at most that of the solvers of `Lattices` against ML-DSA-65's MLWE and SelfTargetMSIS. -/
def WholeBound : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (δ : ℝ) (P : KeyShown → G.Player (Bytes × Sig)) (b : ℕ) (c : Tally) (q r s : ℕ) (a : ℝ),
  V.Ok X.profile z b → L.Near (drawn 17 d) δ → Sizes V L z b ε δ → V.O.Sized c.d c.e → Capped c q r → (∀ w, G.Calls (P w) c q r) →
  (∀ w, (G.plain (P w)).Calls (Sum.elim (fun _ => false) (·.1.signs)) s) → let W := G.play N P
  let B := forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))
  Asks B (c.h + 1088 * s) ∧ World.rom.nma65 true B ≤ World.rom.mlwe65 (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B) ∧
  V.chance X.profile W < overF V.S V.P (fun f => V.O.solvers (above V.T X.profile V.I f (W.at f)) c.d) + 1.003 * bits 94 +
    1.002 * 2 ^ (0.19 + a / 256) * max (World.rom.nma65 true B + bits 188) (bits a)

end MoulinTables.Run
