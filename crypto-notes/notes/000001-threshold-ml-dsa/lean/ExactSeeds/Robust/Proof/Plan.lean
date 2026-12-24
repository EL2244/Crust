import ExactSeeds.Robust.Proof.InvDefs
/-! The hops of the proof on points. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup
open scoped ENNReal

/-- From the parties to the first middle game, where accounts and answers are simulated. -/
def HopAccounts : Prop := ∀ (X : Setup) (E : Rho → Mat) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α) (n : Counts), n.Bound B →
  ∀ F : Ends X.ρ α → ℝ≥0∞, (∀ y, F y ≤ 1) →
  mean ((World.plain X.H E).env.law (X.G.onPoints X.ρ _ X.cap X.a X.s B)) F ≤
    mean (unif X.G.Streams) (fun μ => mean (lawWith (X.first μ) B X.firstStart) fun r => F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) +
      ((n.summaries + n.accounts + n.answers : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card X.G.Dg
/-- From the first middle game to the second, where words and entries are drawn, and a party that may not pass fails. -/
def HopBox : Prop := ∀ (X : Setup) (E : Rho → Mat) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α) (n : Counts), n.Bound B →
  ∀ F : Ends X.ρ α → ℝ≥0∞, (∀ y, F y ≤ 1) →
  mean (unif X.G.Streams) (fun μ => mean (lawWith (X.first μ) B X.firstStart) fun r => F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) ≤
    mean (unif X.G.Streams) (fun μ => mean (lawWith (X.mid μ) B X.leftStart) fun r =>
      if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) +
      X.G.tallies.bound ⟨n.leaves, n.tops, n.steps, n.roots, n.lists⟩
/-- One ask keeps the invariant and gets one answer in both middle games, or it breaks. -/
def StepAt (X : Setup) (μ : X.G.Streams) (x : X.In) : Prop := ∀ s s', Inv μ none s s' →
  Coupled (fun r r' => X.Breaks μ x s r ∨ (r.1 = r'.1 ∧ Inv μ none r.2 r'.2)) 1 0 (X.mid μ x s) (X.shown μ x s')
def Steps : Prop := ∀ X μ x, StepAt X μ x
/-- Uniform coins are rarely lucky, in a call of a chain and in the name of an audit. -/
def LuckRare : Prop := ∀ (X : Setup) (V : X.Vals) g,
  (∀ u e, X.Grown u → (∃ y, X.Takes u e y) →
    mean (unif X.G.Coins) (fun y => ind (¬ u.Stops X.t y ∧ V.Luck u e (g, y))) ≤ .ofReal X.G.perCall) ∧
  ∀ z zs, (∀ y, X.First (auditing X.t z zs (g, y))) →
    mean (unif X.G.Coins) (fun y => ind (V.Hidden (auditing X.t z zs (g, y)))) ≤ .ofReal X.G.perCall
/-- From the second middle game to the third. -/
def HopMid : Prop := ∀ (X : Setup) (E : Rho → Mat) (μ : X.G.Streams) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α) (n : Counts),
  n.Bound B → ∀ F : Ends X.ρ α → ℝ≥0∞, (∀ y, F y ≤ 1) →
  mean (lawWith (X.mid μ) B X.leftStart) (fun r => if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) ≤
    mean (lawWith (X.shown μ) B X.rightStart) (fun r => ind (¬ r.2.2.1.2.foul) * F (r.1, r.2.2.1.1.signed, r.2.2.1.1.given, r.2.2.1.1.values)) +
      3 * (((11 + 2 * X.G.most) * n.calls + n.offers : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card X.G.Dg + n.calls * .ofReal X.G.perCall
/-- From the third middle game to the simulator. -/
def HopVault : Prop := ∀ (X : Setup) (E : Rho → Mat) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α) (F : Ends X.ρ α → ℝ≥0∞),
  mean (unif X.G.Streams) (fun μ => mean (lawWith (X.shown μ) B X.rightStart) fun r =>
      ind (¬ r.2.2.1.2.foul) * F (r.1, r.2.2.1.1.signed, r.2.2.1.1.given, r.2.2.1.1.values)) ≤
    mean ((World.plain X.H E).env.law (onValues _ X.C X.cap X.a X.s (X.G.simulated X.ρ _ X.pk B))) F
/-- The act of sending keeps the invariant, from a state in which a party is about to send. It adds calls on tallies only. -/
def Speaks : Prop := ∀ (X : Setup) (μ : X.G.Streams) (m : X.Mem) (y : X.Party) (L : X.BoxLog) (T : X.Tb) (x : X.G.Log) (st' : X.St)
    (W : VaultLog X.G) i n v last last' root, Inv μ (some (i, n, v)) ((m, y), L, T) ((m, x), (st', W), T) →
  Last (X.vals μ m st') v last' →
  Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv μ none (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
    (lawWith X.leftHost (speaks X.pk (X.boxed μ) m i n v last root y) (L, T))
    (lawWith (X.rightHost μ) (speaks X.pk X.revealer m i n v last' root x) ((st', W), T))
end ExactSeeds.Robust.Proof
