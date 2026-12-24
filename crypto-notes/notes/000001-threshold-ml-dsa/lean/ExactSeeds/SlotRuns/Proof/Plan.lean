import ExactSeeds.SlotRuns.Proof.InvDefs
/-! The hops of the proof. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup
open scoped ENNReal

/-- From the parties to the first middle game. -/
def HopBox : Prop := ∀ (X : Setup) (E : Rho → Mat) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α) (n : Counts), n.Bound B →
  ∀ F : Ends α → ℝ≥0∞, (∀ y, F y ≤ 1) →
  mean ((World.plain X.H E).env.law (X.G.onShares X.ρ _ X.C X.cap X.a X.s B)) F ≤
    mean (unif X.G.Streams) (fun μ => mean (lawWith (X.mid μ) B X.leftStart) fun r =>
      if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.signed, r.2.1.2.given)) + n.tests / X.k + n.approvals / Fintype.card X.G.Mac
/-- One ask keeps the invariant and gets one answer in both middle games, or it breaks. -/
def StepAt (X : Setup) (μ : X.G.Streams) (x : X.In) : Prop := ∀ s s', Inv μ none s s' →
  Coupled (fun r r' => X.Breaks μ x s r ∨ (r.1 = r'.1 ∧ Inv μ none r.2 r'.2)) 1 0 (X.mid μ x s) (X.shown μ x s')
def Step : Prop := ∀ X μ x, StepAt X μ x
/-- Uniform coins are rarely lucky. -/
def LuckRare : Prop := ∀ (X : Setup) (V : X.Vals) u e g, X.Grown u → (∃ y, X.Takes u e y) →
  mean (unif X.G.Coins) (fun y => ind (¬ u.Stops X.t y ∧ V.Luck u e (g, y))) ≤ .ofReal X.G.perCall
/-- From the first middle game to the second. -/
def HopMid : Prop := ∀ (X : Setup) (E : Rho → Mat) (μ : X.G.Streams) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α) (n : Counts),
  n.Bound B → ∀ F : Ends α → ℝ≥0∞, (∀ y, F y ≤ 1) →
  mean (lawWith (X.mid μ) B X.leftStart) (fun r => if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.signed, r.2.1.2.given)) ≤
    mean (lawWith (X.shown μ) B X.rightStart) (fun r => ind (¬ r.2.2.1.2.foul) * F (r.1, r.2.2.1.1.signed, r.2.2.1.1.given)) +
      3 * (X.G.all n : ℝ≥0∞) ^ 2 / Fintype.card X.G.Dg + n.calls * .ofReal X.G.perCall
/-- From the second middle game to the simulator. -/
def HopVault : Prop := ∀ (X : Setup) (E : Rho → Mat) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α) (F : Ends α → ℝ≥0∞),
  mean (unif X.G.Streams) (fun μ => mean (lawWith (X.shown μ) B X.rightStart) fun r =>
      ind (¬ r.2.2.1.2.foul) * F (r.1, r.2.2.1.1.signed, r.2.2.1.1.given)) ≤
    mean ((World.plain X.H E).env.law (onValues X.ρ _ X.C X.cap X.a X.s (X.G.simulated X.ρ _ X.C X.pk B))) F
/-- The act of sending keeps the invariant, from a state in which a party is about to send. -/
def Speaks : Prop := ∀ (X : Setup) (μ : X.G.Streams) (m : X.Mem) (st : X.St) (L : BoxLog X.G) (T : X.Tb) (x : X.G.Log) (st' : X.St)
    (W : VaultLog X.G) i n v last last', Inv μ (some (i, n, v)) ((m, st), L, T) ((m, x), (st', W), T) →
  Last st' (X.vals μ m st') v last' →
  Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv μ none (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
    (lawWith (beside (boxIdeal X.C) (ro X.G.uniform)) (speaks X.pk (X.boxed μ) m i n v last st) (L, T))
    (lawWith (beside (X.inner (vaultReal μ)) (ro X.G.uniform)) (speaks X.pk X.revealer m i n v last' x) ((st', W), T))
end ExactSeeds.SlotRuns.Proof
