import MoulinTables.Statement.Engine.Whole

/-! # Frazil on the engine, in three rounds: the bounds in one count of work

The bounds of `DeployedBound` and `DeployedOnDigests` for an adversary with at most `W ≤ 2^208` calls of each kind. Each has an online error that no work raises, a term linear in `W`, and ML-DSA-65's MLWE and
SelfTargetMSIS (in the form with two calls of the hash) under the power. Running time is not counted. The step to the published SelfTargetMSIS (`Published`) is void from `2^192` calls on. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Common.Ladder Finset SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open MoulinCores (bits)

/-- The advantages of the two solvers of `Lattices` around a forger. -/
def solved (B : Public → P (Bytes × Sig)) : ℝ := World.rom.mlwe65 (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B)
/-- `Origin.Sized` with up to `W` calls of the hashes. -/
def Opened.Origin.Worked {P : Setup.Setting} : Origin P → ℕ → ℕ → ℕ → Prop
  | .kem K D, d, e, W => Fintype.card D.Fresh = 2 ^ 512 ∧ K.κ.failure ≤ 1 / 2 ^ 174 ∧ d ≤ W ∧ e ≤ W
  | .dealer D, d, e, W => Fintype.card D.Fresh = 2 ^ 512 ∧ d ≤ 2 ^ 64 ∧ e ≤ W
namespace Run
open _root_.MoulinTables.Run.Frame
/-- At most `W` calls of each kind, but for steps and moves on items, which need an honest party and keep their caps. -/
def Worked (c : Tally) (q r W : ℕ) : Prop :=
  c.h ≤ W ∧ c.raw ≤ W ∧ c.fn ≤ W ∧ c.h' ≤ W ∧ c.moves ≤ W ∧ q ≤ W ∧ r ≤ W ∧ c.steps ≤ 2 ^ 99 ∧ c.items ≤ 2 ^ 100

/-- **On the engine,** up to `2^65` attempts and `s` signing moves. The online error is `2^-94` at `2^65` attempts. -/
def InWork : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (d : Chains) (N W s : ℕ) (a : ℝ), D.Ok (2 ^ 256) (bits 256) → ChainsFit d → p.dev = devs 17 d →
  p.N ≤ 25 → F.most ≤ 512 → Fintype.card F.Dg = 2 ^ 512 → Fintype.card F.Mac = 2 ^ 256 → N ≤ 2 ^ 65 → 1 ≤ W → W ≤ 2 ^ 208 →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ P : KeyShown → F.MailPlayer C C' (Bytes × Sig), (∀ w, MailCalls (P w) W W W W W) →
  (∀ w, (P w).Calls (Sum.elim (fun _ => false) Turn.signs) s) → let X := D.rules C C'
  let B := forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings 17) (feigning fun w => translate X (through X (P w)))))
  Asks B (W + 1088 * s) ∧ onMessagesShown (drawn 17 d) N X P ≤ (bits 216 + 1.002 * (2 * N * bits 160)) + W * bits 230 +
    1.002 * 2 ^ (0.19 + a / 256) * max (solved B + W * bits 234) (bits a)
/-- **On digests,** from `2^128` calls on. The solvers of the set-up get no figure. They number up to `2^69` of a kind, against keys of 256 bits (`Engine/Solvers`). -/
def DigestsInWork : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N W : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → 2 ^ 128 ≤ W → W ≤ 2 ^ 208 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (δ : ℝ) (P : KeyShown → G.Player (Bytes × Sig)) (b : ℕ) (c : Tally) (q r s : ℕ) (a : ℝ),
  V.Ok X.profile z b → L.Near (drawn 17 d) δ → Sizes V L z b ε δ → V.O.Worked c.d c.e W → Worked c q r W → (∀ w, G.Calls (P w) c q r) →
  (∀ w, (G.plain (P w)).Calls (Sum.elim (fun _ => false) (·.1.signs)) s) → let A := G.play N P
  let B := forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))
  Asks B (c.h + 1088 * s) ∧ V.chance X.profile A ≤ overF V.S V.P (fun f => V.O.solvers (above V.T X.profile V.I f (A.at f)) c.d) +
    (V.O.rest + bits 216 + 1.002 * (2 * N * bits 160)) + W * bits 232 + 1.002 * 2 ^ (0.19 + a / 256) * max (solved B + W * bits 236) (bits a)
end Run

end MoulinTables
