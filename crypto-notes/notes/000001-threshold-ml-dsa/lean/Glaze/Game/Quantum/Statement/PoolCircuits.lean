import Glaze.Game.Quantum.Statement.Whole

/-! # Glaze's pool against calls in superposition: circuits over the ideal board

Three claims beside `Statement/Pool`, for an adversary over the ideal board, with no argument in front. `PoolBorn` reads the left side of `Realizes` by Born's rule,
`PoolSolvers` names the circuits at the end, and `PoolDepths` reads the bound at small and at large depth. Gates, time and memory are not counted. -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum

/-- The game with the pool as code around the adversary, and the laws of its oracles. -/
def poolCode (Γ : Setting) (n : Numbers) (Qr : ℕ) (C : Finset (Party Γ.ρ)) : _root_.Quantum.Code ((types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State))
    (Move.Reply (S := scheme₂ Γ)) (Forgery (types Γ)) Unit (world₂ Γ).R Prop :=
  ⟨_, fun _ => (fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none), ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> (scheme₂ Γ).setup,
    (model₂ Γ n.Qa n.Qs Qr).answer, (model₂ Γ n.Qa n.Qs Qr).unapproved 0⟩
def poolLaw (Γ : Setting) : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → PMF (Hashes₂ Γ y) | .inl _ => Common.unif Out | .inr (.inl z) => z.law | .inr (.inr z) => z.law
/-- A claim for all adversaries over the board within the counts. -/
def OverBoard (claim : ∀ (Γ : Setting) (_ : Numbers) (_Qr : ℕ) (_ : Finset (Party Γ.ρ)) (Z : Type) (V : Z → Type) (_ : (z : Z) → PMF (V z))
    (_ : Quantal (scheme₂ Γ) V) (_q _d _h _M : ℕ), Prop) : Prop :=
  ∀ Γ n Qr C Z V ν 𝒜 q d h M, Quantal.Counts 𝒜 q d h M → claim Γ n Qr C Z V ν 𝒜 q d h M
/-- **The chance of a forgery is the chance by Born's rule**, on tables of the oracles of the game and of the adversary that are drawn whole. -/
def PoolBorn : Prop := OverBoard fun Γ n Qr C _ _ ν 𝒜 _ _ _ _ => let L := (holding' ν).comp (plain (poolCode Γ n Qr C)); let E := Env.random (both (poolLaw Γ) L.ν)
  Tabled E (fun _ => true) ∧ ∀ T : Mixture E fun _ => true, advantage₂ C n Qr (𝒜.plays ν) = byBorn T (𝒜.through L) ()
/-- **The solvers keep the adversary's slots and layers**, as in `WholeSolvers`, around the adversary behind the clerk alone. The count of classical calls holds those of private
oracles, and leaves out the database (`ClerkCosts`). The claim holds for all first and last steps, so it speaks of cost only for named ones. -/
def PoolSolvers : Prop := OverBoard fun Γ n Qr C _ _ ν 𝒜 q d h M => ∀ (U : PieceSet Γ.ρ) j (J β : Type) (pre : J → PMF (Deal Γ.ρ × Public))
  (last : Bytes × Sig → Public → P β) (e : ℕ), Γ.ρ ∈ rows → (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let ℬ := clerked C 𝒜; let n' := { n with qM := 2 * M }; let ν' := both ν (Mine₂.law (Γ := Γ))
  let L := (holding' ν').comp ((plain (realizer n Qr C)).comp (solver n' C U j pre last)); let all (_ : Bytes ⊕ L.Z) := true
  L.run ℬ.shadow = JointTest.Quantum.solver n.counts pre last (player n' C U j (realize C n.Qa n.Qs Qr (ℬ.plays ν'))) ∧
  (ℬ.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d (2 * h + 2 ^ 27 * (M + 1) + (64 * (n.L + 1) + 2) * n.Qa + e) ∧
  ∀ i, Same (L.run ℬ.shadow i) (aside L.ν ((ℬ.through L).shadow i))
/-- **The bound at other depths.** The term for written seeds stands in both terms. So at each depth the bound is at least `(q + h) Qr/2²⁵³`, which is `2⁻⁶¹` at `2¹²⁸` queries and
`2⁶⁴` first steps, and it is void from `(q + h) Qr = 2²⁵³` on. At `2¹²⁸` queries in `2⁹⁶` layers the square of the root term passes `2⁻²³` with 20 parties. -/
def PoolDepths : Prop := (∀ q d h M N Qr : ℕ, (q + h) * Qr / 2 ^ 253 ≤ (√(poolPlain q h M N Qr) + poolRoot q d h M N Qr) ^ 2) ∧
  ∀ h M Qr, 1 / 2 ^ 23 ≤ poolRoot (2 ^ 128) (2 ^ 96) h M 20 Qr ^ 2

end Glaze.Game.Quantum
