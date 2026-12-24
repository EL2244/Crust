import OutsideTables.Statement.Engine.Joined
import MoulinTables.Statement.Lattices

/-! # Frazil for outside signers: from key-only forgery to the lattice problems

The end term is key-only forgery with all of `t` given. Here it is bounded by ML-DSA-65's own MLWE and by SelfTargetMSIS in the form with two calls of the hash, at
written solvers that run the forger once (`latticeTerm`). The limits in `MoulinTables/Statement/Lattices` and in `Engine/Joined` hold here too.

The step to the published form of SelfTargetMSIS costs `(n + 2)²/2^384` at the `n` calls of the solver. `Work/Statement/Published` joins it on the engine, with `n` counted by requests, where it is
`2^-128` at `2^128` calls of the hash and `2^100` requests. As written, the solvers take about `2^150` steps for reads at the caps of
`EngineNumbers`, and about `2^159` for runs of batches, as honest helpers do. -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset SeedEngine Wire Run Run.Frame
open MoulinCores (bits)
open MoulinTables (ChainsFit KeyShown feigning drawn devs roundings factors floor latticeTerm)

/-- **The bounds in numbers end in the lattice problems,** over the ideal steps, and on the engine with the chains and the masked values. -/
def ToLattices : Prop :=
  (∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ), Bounded C Cs → Q ≤ 2 ^ 65 →
    A.Calls h m → Pr (OutsideTables.game C Cs Q A) ≤ m * bits 256 + floor Q h m + 2 ^ (0.19 + a / 256) * max (latticeTerm (forger C Cs Q A) h m) (bits a)) ∧
  ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C') (cap : ℕ) (d : MoulinTables.Chains)
    (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) (k h g h' m u b : ℕ) (ε ε' a : ℝ), Joined Cs X k ε ε' → ChainsFit d → p.dev = devs 17 d →
    cap ≤ 2 ^ 65 → (∀ w, MailCalls (P w) h g h' m u b) →
    let m₁ := m + (4 * p.most + 1) * b; let h₂ := h + 34 * m₁; let m₂ := 3 * m₁ + p.most * u
    let A := Wire.translate C C'.1 Cs cap (moving (roundings 17) (feigning fun w => Frame.translate X (through X (P w))))
    onMessagesShown (drawn 17 d) Cs cap X P ≤ F.error k (h' + b) m + (h' + b : ℕ) ^ 2 / Fintype.card F.Dg +
      factors p.M * (layer p cap g u ε ε' + m₂ * bits 256 + floor cap h₂ m₂ + 2 ^ (0.19 + a / 256) * max (latticeTerm (forger C Cs cap A) h₂ m₂) (bits a))

end OutsideTables
