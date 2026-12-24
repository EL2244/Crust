import MoulinTables.Statement.Engine.Work
import MoulinTables.Statement.Two.Engine.Whole

/-! # Frazil on the engine, in two rounds: the bounds in one count of work

As in three rounds (`Engine/Work`). The far end costs `2^-526` on row 2, `2^-700` on row 2f and `2^-160` on row 2s. -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Common.Ladder Finset SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinTables.Run (Worked)

/-- **On the engine,** up to `2^65` attempts and `s` signing moves. -/
def InWork : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (d : Chains) (N W s : ℕ) (a : ℝ), D.Ok (2 ^ 256) (bits 256) → ChainsFit d → p.dev = devs p.row.n d →
  p.N ≤ 25 → F.most ≤ 128 → Fintype.card F.Dg = 2 ^ 512 → Fintype.card F.Mac = 2 ^ 256 → N ≤ 2 ^ 65 → 1 ≤ W → W ≤ 2 ^ 208 →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ P : KeyShown → F.MailPlayer C C' (Bytes × Sig), (∀ w, MailCalls (P w) W W W W W) →
  (∀ w, (P w).Calls (Sum.elim (fun _ => false) Turn.signs) s) → let X := D.rules C C'
  let B := forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings p.row.n) (feigning fun w => translate X (through X (P w)))))
  Asks B (W + 1632 * s) ∧ onMessagesShown (drawn p.row.n d) N X P ≤ (bits 216 + 1.002 * (2 * N * bits p.row.farBits)) + W * bits 234 +
    1.002 * 2 ^ (0.21 + a / 256) * max (solved B + W * bits 238) (bits a)
/-- **On digests,** from `2^128` calls on. The solvers of the set-up get no figure. -/
def DigestsInWork : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N W : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs p.row.n d → N ≤ 2 ^ 65 → 2 ^ 128 ≤ W → W ≤ 2 ^ 208 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (δ : ℝ) (P : KeyShown → G.Player (Bytes × Sig)) (b : ℕ) (c : Tally) (q r s : ℕ) (a : ℝ),
  V.Ok X.profile z b → L.Near (drawn p.row.n d) δ → Sizes V L z b ε δ → V.O.Worked c.d c.e W → Worked c q r W → (∀ w, G.Calls (P w) c q r) →
  (∀ w, (G.plain (P w)).Calls (Sum.elim (fun _ => false) (·.1.signs)) s) → let A := G.play N P
  let B := forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))
  Asks B (c.h + 1632 * s) ∧ V.chance X.profile A ≤ overF V.S V.P (fun f => V.O.solvers (above V.T X.profile V.I f (A.at f)) c.d) +
    (V.O.rest + bits 216 + 1.002 * (2 * N * bits p.row.farBits)) + W * bits 235 + 1.002 * 2 ^ (0.21 + a / 256) * max (solved B + W * bits 240) (bits a)

end MoulinTables.Two.Run
