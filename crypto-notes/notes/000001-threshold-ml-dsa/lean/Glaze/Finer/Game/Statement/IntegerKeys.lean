import Glaze.Finer.Game.Statement.Integer
import Glaze.Finer.Game.Statement.WiredEngine
-- A copy of `Glaze.Game.Statement.IntegerKeys` for cells of 11 bits and more signers.
/-! # Glaze with key generation: the end at MLWE with an integer secret

The end of `Statement/Integer` for the forgers of `Statement/Shifted`, with the same reduction, the same factor 2.15 and the same limits. These forgers read `t` once, after
the shift, so their chance on a uniform vector is at most an advantage against SelfTargetMSIS. The forger and its hash calls are those of the claims at grid MLWE.
The whole factor is `R · 2^1.54` over ideal coins (computed), the factor of the engine comes on top, and this end adds no security. `Shifted`, `UnforgedWired`, `ClosedWired` and `OnRealMessages` have
no twin here. They follow from `KeysEndAtIntegers`. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-- The advantages of `lattices` at MLWE with a discrete Gaussian secret and error of the deviations 7.15 and 1.22. -/
def latticesInteger {Γ : Setting} (U : PieceSet Γ.ρ) (B : Forger Γ) : ℝ := let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  gridStep Γ.ρ ((2.15 : ℝ) * (|World.rom.mlwe (gauss₂ 7.15 1.22) (widened σ (7.15, 1.22) fun r a b => do
      let o ← sample (toOpen U r); let (k, msg, s) ← B o.1 a fun w => b + image a.2 (o.2 - w)
      k.elim (pure False) fun k => accepts call 55 k.pk msg s)| +
    World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) fun o k => (·.2) <$> B o k.1 fun _ => k.2)))

/-- For each written forger (`solver'` is one), the advantages on the grid are at most those at this end. So each bound that rises with `lattices` holds with
`latticesInteger` in its place. -/
def KeysEndAtIntegers : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (U : PieceSet Γ.ρ) j A, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N →
  lattices U (forger' C n U j A) ≤ latticesInteger U (forger' C n U j A)
/-- **`Unforged` at this end.** -/
def UnforgedInteger : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R [NeZero R] R₀ (U : PieceSet Γ.ρ) j A,
  Ready Γ test (guessed n) → C ⊆ U.1 → Counted₅ n A →
  generated test C n Qr R R₀ A ≤ generationLoss n R₀ Γ.ρ.N + (1 + 2⁻¹ ^ 53) * R * (guessed n).inPrint Qr (latticesInteger U
    (solver' C (guessed n) Qr U j (picking test C n Qr (planting test C n Qr R₀ R A))))
/-- **`ClosedKeys` at this end.** -/
def ClosedKeysInteger : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs q qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs q qM with R := 1 }
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n).total ≤ 2 ^ 180 → ∀ (C : Finset (Party ρ)) Qr R [NeZero R] R₀ (U : PieceSet ρ) j A, C ⊆ U.1 → Counted₅ n A →
  generated (Γ := Γ) (tried ρ) C n Qr R R₀ A ≤ generationLoss n R₀ ρ.N + (1 + 2⁻¹ ^ 53) * R * (guessed n).inPrint Qr
    (latticesInteger U (solver' C (guessed n) Qr U j (picking (tried ρ) C n Qr (planting (tried ρ) C n Qr R₀ R A))))
open Engined in
/-- **`ClosedEngine` at this end.** -/
def ClosedEngineInteger : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs k qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs k qM with R := 1 }
  let n' := doubled n
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n').total ≤ 2 ^ 180 → ∀ (π : Suite Γ.ρ) [Inhabited π.sig.Sig] (C : Finset (Party ρ)) cap Qr R₀ [NeZero R₀]
  (Φ : MoulinUnaided.EngineWire.Suite (OnEngine.setup Γ C cap)) r (U : PieceSet ρ) j
  (A : MoulinUnaided.EngineWire.Attacker (rest π (tried ρ) C cap n Qr (fun w => #(numbered (unsigned w))) R₀).face Φ _) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → CountedW A → let A' := reduceW r A
  forgeryW r A ≤ totalW r A m q (primitiveTerms C (client R₀ C (tried ρ) n Qr R₀ A') + wireLoss R₀ n ρ.N + generationLoss n' R₀ ρ.N +
    (1 + 2⁻¹ ^ 53) * R₀ * (guessed n').inPrint Qr (latticesInteger U
      (solver' C (guessed n') Qr U j (picking (tried ρ) C n' Qr (planting (tried ρ) C n' Qr R₀ R₀ (wiring R₀ C (tried ρ) n Qr A'))))))

end Glaze.Game.Generated
