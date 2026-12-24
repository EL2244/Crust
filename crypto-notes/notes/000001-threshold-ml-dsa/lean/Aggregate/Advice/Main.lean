import Aggregate.Advice.Proof.Second
/-! The theorems on fresh cells under advice. The claims stand in `Aggregate.Advice.Statement` and the file under it. -/
namespace Aggregate.Advice
open Common
variable {C S A α : Type} {V : C → Type} [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]
theorem counts (p : Prog C V α) (w : C → ℕ) (names : C → Finset S) : Counts p w names := Proof.counts p w names
variable [Fintype C]
theorem lazyOracle (f : Table V → A) (p : Prog C V Prop) : Lazy f p := Proof.lazy f p
variable [Fintype A]
theorem outer (W : Type) [Fintype W] : Outer C S A V W := Proof.outer W
theorem blocks (ι : Type) [Fintype ι] : Blocks ι C A V := Proof.blocks
theorem product : Product C A V := Proof.product
variable (G : Round C S A V) (names : C → Finset S) (f : Table V → A) (m n : ℕ)
theorem fresh : Fresh G names f m n := Proof.fresh G names f m n
theorem freshPointwise : FreshPointwise G names f m n := Proof.freshPointwise G names f m n
theorem linear : Linear G names f m n := Proof.linear G names f m n
theorem figures : Figures G names f m n := Proof.figures G names f m n
variable {S' Y : Type} [Fintype Y] [Nonempty Y] (read : (c : C) → Y → V c) (holds : Y → S') (names' : C → Finset S')
  (q n' : ℕ) (δ p : ℝ)
theorem steps : Steps read holds names' G names f q n' p := Proof.steps read holds names' G names f q n' p
theorem twice : Twice read holds names' G names f m n q n' δ p := Proof.twice read holds names' G names f m n q n' δ p
theorem outerTwice (W : Type) [Fintype W] [Nonempty W] : OuterTwice S A read holds names' m n q n' p W :=
  Proof.outerTwice read holds names' m n q n' p W
theorem recordedCounts (w : C → ℕ) (k : ℕ) : RecordedCounts read holds names' G names w k :=
  Proof.recordedCounts read holds names' G names w k
end Aggregate.Advice
