import Ml87.Glaze.Game.Statement.Continuous
import Ml87.Glaze.Game.Statement.WiredEngine
/-! # Glaze at `T < N`: the layers at MLWE with continuous errors

Each claim takes the bound of one layer on the nine rows with `T < N` and ends it at the problem of `Statement/Continuous` in place of grid MLWE. Games, premises and
forgers are those of the layer, and so are its limits and all that it keeps ideal. The sources state these claims in the files of the layers, and the last two as clauses of
`ClosedWired` and `ClosedEngine`. `UnforgedWiredContinuous`, `OnRealMessagesContinuous` and `ShiftedLinked` are not in the sources. The step to the grid and the link together cost at most 0.04 bit at advantages of `2⁻¹⁹²` or more (`LinkCost`).
The solver for MLWE reads real samples exactly. These claims do not bound the hash calls of the forgers. The forgers are those of the layers, which bound them but for
`UnforgedWired` and `OnRealMessages`, where no claim states the count.

**What these ends give.** The hardness of this problem implies that of grid MLWE. For the solvers of the bounds, the lattice terms on the grid are at most those at this end (`EndsLinked`,
`ShiftedLinked`). So each claim is its twin on the grid under an assumption of another form that is at least as strong, and it adds no security. In the other direction the end loses little
(`Back` above `2⁻⁹⁹`, and `BackRatio` for tests that rarely accept a uniform vector, in `Statement/Decision`).

**Bounds with no end here.** `EndsLinked` serves the bounds for a dealt key that rise with `hardness`. `ShiftedLinked` serves the solver under a shifted key, and the bounds with key
generation on `lattices` have twins below. The claims that print the whole factor on the plain sum of the advantages have no end here:
`FactorOverCoins`, `FactorPrinted`, `PublishedOverCoins`, `PublishedPrinted`, `Generated.Priced` and `FactorKeys`. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- **With the pool** (`Statement/Realize`), forgery reduces to MLWE with continuous errors and SelfTargetMSIS, as in `ToContinuous`. -/
def PoolToContinuous : Prop := Joined fun Γ _ U B Bound => Γ.ρ.T < Γ.ρ.N → Bound (hardnessContinuous U B)
/-- **With the pool and the argument** (`Statement/Extract`). -/
def WholeToContinuous : Prop := Whole fun Γ _ U B Bound => Γ.ρ.T < Γ.ρ.N → Bound (hardnessContinuous U B)
/-- **The bound in print** (`Statement/Whole`). -/
def PrintedContinuous : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 → Γ.ρ.T < Γ.ρ.N →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessContinuous U (solver C n Qr U j A))
/-- **The two ends.** For each forger, the advantages on the grid are at most `1 + 2⁻¹⁴` times those at continuous errors, both under the price of the step to the grid. So each bound that
rises with `hardness` holds with `hardnessContinuous` in its place. This does not reach the bounds on `lattices` or on a plain sum of the advantages. -/
def EndsLinked : Prop := ∀ (Γ : Setting) (U : PieceSet Γ.ρ) B, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → hardness U B ≤ hardnessContinuous U B
/-- **On the engine with real messages, with seeds and samplers** (`Statement/All`). -/
def All.Continuous : Prop := All.Joining fun Γ C n Qr A Bound => ∀ (U : PieceSet Γ.ρ) j, Γ.Specified n → C ⊆ U.1 → n.total ≤ 2 ^ 180 → Γ.ρ.T < Γ.ρ.N →
  Bound (n.inPrint Qr (hardnessContinuous U (solver C n Qr U j A)))
/-- **For the named dealer and the written sampler, over ideal coins** (`Statement/Closed`). By `LinkCost` the factor on the larger of `2⁻¹⁹²` and the sum of
the two advantages stays under `2^0.59`, which is computed and no part of this claim, since `FactorOverCoins` has no twin at this end. -/
def ClosedContinuous : Prop := AtCounts fun Γ n => Γ.ρ.T < Γ.ρ.N → ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessContinuous U (solver C n Qr U j A))

namespace Generated
/-- The advantages of `lattices`, with MLWE with continuous errors in place of grid MLWE. -/
def latticesContinuous {Γ : Setting} (U : PieceSet Γ.ρ) (B : Forger Γ) : ℝ := let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  gridStep Γ.ρ ((1 + 2⁻¹ ^ 14 : ℝ) * (|continuousMlwe (narrower σ) rounding (normalForm fun r a b => do
      let o ← sample (toOpen U r); let (k, msg, s) ← B o.1 a fun w => b + image a.2 (o.2 - w)
      k.elim (pure False) fun k => accepts call 75 k.pk msg s)| +
    World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) fun o k => (·.2) <$> B o k.1 fun _ => k.2)))
/-- **Under a key that the adversary shifts** (`Statement/Shifted`). -/
def ShiftedContinuous : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Shifter (scheme₃ Γ) _),
  Ready Γ test n → C ⊆ U.1 → (∀ e, Law.Calls (Late.isOracle _) (A e) n.q ∧ Law.Calls (! Late.isOracle _ ·) (A e) n.qM) →
  shifted test C n Qr A ≤ n.inPrint Qr (latticesContinuous U (solver' C n Qr U j A))
/-- **The two ends under a shifted key.** For the solver of `Shifted` and under its premises, the advantages on the grid are at most `1 + 2⁻¹⁴` times those at
continuous errors, both under the price of the step to the grid. The bounds with key generation
run this solver on an adversary whose counts `Plants`, `Picks`, `Seals` and `ToCoinsW` give. -/
def ShiftedLinked : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Shifter (scheme₃ Γ) _),
  Ready Γ test n → C ⊆ U.1 → (∀ e, Law.Calls (Late.isOracle _) (A e) n.q ∧ Law.Calls (! Late.isOracle _ ·) (A e) n.qM) →
  lattices U (solver' C n Qr U j A) ≤ latticesContinuous U (solver' C n Qr U j A)
/-- **With key generation in place of the dealer** (`Statement/Generated`). -/
def UnforgedContinuous : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R [NeZero R] R₀ (U : PieceSet Γ.ρ) j A,
  Ready Γ test (guessed n) → C ⊆ U.1 → Counted₅ n A →
  generated test C n Qr R R₀ A ≤ generationLoss n R₀ Γ.ρ.N + (1 + 2⁻¹ ^ 53) * R * (guessed n).inPrint Qr (latticesContinuous U
    (solver' C (guessed n) Qr U j (picking test C n Qr (planting test C n Qr R₀ R A))))
/-- **With key generation on signatures and a KEM** (`UnforgedWired` in `Statement/WiredClaims`). -/
def UnforgedWiredContinuous : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R [NeZero R] R₀
  (U : PieceSet Γ.ρ) j (A : Adversary (scheme₆ π test) _), let n' := doubled n
  Ready Γ test (guessed n') → C ⊆ U.1 → Counted₆ n A →
  generated₆ test C n Qr R R₀ A ≤ primitiveTerms C (client R₀ C test n Qr R A) + wireLoss R₀ n Γ.ρ.N + generationLoss n' R₀ Γ.ρ.N +
    (1 + 2⁻¹ ^ 53) * R * (guessed n').inPrint Qr (latticesContinuous U
      (solver' C (guessed n') Qr U j (picking test C n' Qr (planting test C n' Qr R₀ R (wiring R₀ C test n Qr A)))))
/-- **The same with the coins from the engine on real messages** (`OnRealMessages` in `Statement/WiredEngine`). -/
def Engined.OnRealMessagesContinuous : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test C cap n Qr R [NeZero R] R₀ (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r
  (U : PieceSet Γ.ρ) j (A : MoulinUnaided.EngineWire.Attacker (Engined.rest π test C cap n Qr (fun _ => R) R₀).face Φ _) m q, let n' := doubled n; let B := reduceW r A
  Ready Γ test (guessed n') → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → CountedW A →
  forgeryW r A ≤ totalW r A m q (primitiveTerms C (client R₀ C test n Qr R B) + wireLoss R₀ n Γ.ρ.N + generationLoss n' R₀ Γ.ρ.N +
    (1 + 2⁻¹ ^ 53) * R * (guessed n').inPrint Qr (latticesContinuous U
      (solver' C (guessed n') Qr U j (picking test C n' Qr (planting test C n' Qr R₀ R (wiring R₀ C test n Qr B))))))
/-- **With key generation and all choices made** (`Statement/GeneratedRuns`). -/
def ClosedKeysContinuous : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs q qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs q qM with R := 1 }
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n).total ≤ 2 ^ 180 → ∀ (C : Finset (Party ρ)) Qr R [NeZero R] R₀ (U : PieceSet ρ) j A, C ⊆ U.1 → Counted₅ n A →
  generated (Γ := Γ) (tried ρ) C n Qr R R₀ A ≤ generationLoss n R₀ ρ.N + (1 + 2⁻¹ ^ 53) * R * (guessed n).inPrint Qr
    (latticesContinuous U (solver' C (guessed n) Qr U j (picking (tried ρ) C n Qr (planting (tried ρ) C n Qr R₀ R A))))
/-- **With key generation on signatures and a KEM, and all choices made** (`ClosedWired` in `Statement/WiredRuns`). Here `R = R₀`. -/
def ClosedWiredContinuous : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs q qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs q qM with R := 1 }
  let n' := doubled n
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n').total ≤ 2 ^ 180 → ∀ (π : Suite Γ.ρ) [Inhabited π.sig.Sig] (C : Finset (Party ρ)) Qr R₀ [NeZero R₀] (U : PieceSet ρ) j
  (A : Adversary (scheme₆ π (tried ρ)) _), C ⊆ U.1 → Counted₆ n A →
  (Env.random laws₆).Pr ((modelOn (tried ρ) _ _ _ R₀ Qa Qs Qr).game C
    (fun a g => forgedOn (fun _ vk m s => pure (π.checks vk m s)) (numbered (unsigned g.log)).card a g) A) ≤
  primitiveTerms C (client R₀ C (tried ρ) n Qr R₀ A) + wireLoss R₀ n ρ.N + generationLoss n' R₀ ρ.N + (1 + 2⁻¹ ^ 53) * R₀ * (guessed n').inPrint Qr
    (latticesContinuous U (solver' C (guessed n') Qr U j (picking (tried ρ) C n' Qr (planting (tried ρ) C n' Qr R₀ R₀ (wiring R₀ C (tried ρ) n Qr A)))))
/-- **The same with the coins from the engine on real messages** (`ClosedEngine` in `Statement/WiredEngine`). -/
def Engined.ClosedEngineContinuous : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs k qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs k qM with R := 1 }
  let n' := doubled n
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n').total ≤ 2 ^ 180 → ∀ (π : Suite Γ.ρ) [Inhabited π.sig.Sig] (C : Finset (Party ρ)) cap Qr R₀ [NeZero R₀]
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (U : PieceSet ρ) j
  (A : MoulinUnaided.EngineWire.Attacker (Engined.rest π (tried ρ) C cap n Qr (fun w => (numbered (unsigned w)).card) R₀).face Φ _) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → CountedW A → let A' := reduceW r A
  forgeryW r A ≤ totalW r A m q (primitiveTerms C (client R₀ C (tried ρ) n Qr R₀ A') + wireLoss R₀ n ρ.N + generationLoss n' R₀ ρ.N +
    (1 + 2⁻¹ ^ 53) * R₀ * (guessed n').inPrint Qr (latticesContinuous U
      (solver' C (guessed n') Qr U j (picking (tried ρ) C n' Qr (planting (tried ρ) C n' Qr R₀ R₀ (wiring R₀ C (tried ρ) n Qr A'))))))
end Generated

end Glaze.Game
