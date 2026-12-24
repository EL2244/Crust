import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Plan
/-! # The counts that the steps need -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal

/-- Gains and counts pass through the layers in front of the tables. -/
def Passing : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) (fin : α → Seats W → X Bool) (A : Threshold.Adversary (real K W) α) M S (v : Gains),
  G.Ok → Paced A M S → v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A →
  (∀ y, v.Bounds Threshold.Move.isOracle ((undress K W α y).run A) ∧ Common.Sends Threshold.Move.isOracle ((undress K W α y).run A) M) ∧
  (∀ y, Law.Calls (· matches .kem ..) (served K fin A y) 0 ∧ Law.Calls Svc.bad (served K fin A y) 0 ∧
    Law.Calls (· matches .wish _ (.send ..)) (served K fin A y) (2 ^ 8 * S)) ∧
  ∃ c₁ c₂ c₃ e f, c₁ + (3 * e + f) ≤ own G M ∧ c₂ ≤ own G M ∧ c₃ ≤ own G M ∧ e ≤ secrets G M ∧ let C := thinned (served K fin A)
    Plain C (2 ^ 8 * S) e f ∧ (v.under id c₁).Bounds Prim.marked C ∧ (v.under id c₁).Back Prim.marked C ∧
    (v.under id c₂).Bounds Prim.marked ((opener K G).run C) ∧ Law.Calls Prim.draws ((opener K G).run C ()) (secrets G M) ∧
    ∀ (D : Data) y, (v.under id c₃).Bounds Prim.marked' ((learner G).run fun _ => C y) ∧ Law.Calls Prim.evals ((learner G).run (fun _ => C y) ()) (secrets G M)
/-- The same through the books, for each law. -/
def BooksPass : Prop := ∀ (D : Data) (G : Setup) (W : Wire G) (α : Type) (pick : Pick G α) A M (v : Gains), G.Ok → v.Bounds Threshold.Move.isOracle A →
  Common.Sends Threshold.Move.isOracle A M → (v.under id (own G M)).Bounds Call.marked ((booksBy W pick).run A) ∧ Blind ((booksBy W pick).run A) M
/-- And through the reduction. -/
def ReductionPasses : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) (pick : Pick G α) A M, G.Ok → Common.Sends Threshold.Move.isOracle A M →
  let B := (reduction K W fun a d => lastBy pick a d).run A
  (∀ v : Gains, v.Bounds Threshold.Move.isOracle A → (v.under (max · 1) (own G M)).Bounds Move.isOra B) ∧ Common.Sends Move.isOra B (moves M) ∧
  ∀ n, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Move.isOra (B i) (n + own G M)
/-- The mass of one ciphertext under the keys of the seeds x has a bound whose mean is at most the number of machines times the spread. -/
def Masses : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem), Sized K → ∃ ε : (Party G → Dig) → ℝ, (∀ x, 0 ≤ ε x ∧ ∀ j ∉ G.corrupt, ∀ c, (keyData K x).sent (j : Party G) c ≤ .ofReal (ε x)) ∧
  meanR (unif (Party G → Dig)) ε ≤ G.n * spread K
def ToGame : Prop := ∀ (D : Data) (G : Setup) (W : Wire G) (α : Type) (ver : Win → State G → X Bool) (pick : Pick G α) A,
  (lazilyBy G ver true).chance ((booksBy W pick).run A) ≤ (gameLate ver).chance ((unlayerBy W pick).run A)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
