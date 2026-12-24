import Graupel.Keygen.Joins.Proof.Sides.Plan
import Graupel.IdealKeygen.Resharing.Main
import Graupel.Reshare.Strong.Main
open Common.Hop Graupel.Proof
/-! # Resharing beside a second PRF: the steps joined -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Finset Function Common Common.Threshold
open Tamper.Release (Opens)
variable {E : Evaluator} {L : Line} {kem : Kem} {Z : Type} {γ : Key → kem.CT → Z → Key} (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))
  {d : ℕ} {k : ((Seat L → kem.EK) → Prog (KemCall L kem.CT) KemCall.Ans Bool) → ℝ}
omit F in
theorem priced (hk : k ∈ kemTerms C d) {D : (Seat L → kem.EK) → Prog (KemCall L kem.CT) KemCall.Ans Bool}
    (h : ∀ x, Law.Calls (· matches .enc _) (D x) (2 ^ 40) ∧ Law.Calls (· matches .dec ..) (D x) (2 ^ 40 + d) ∧
      ∀ s, Law.Calls (KemCall.toward s) (D x) (most C s)) :
    0 ≤ k D ∧ (kems L kem true).chance D - (kems L kem false).chance D ≤ k D := by
  obtain rfl | ⟨ρ, rfl⟩ := hk
  exacts [⟨le_max_left .., le_max_right ..⟩, ⟨Keys.rungs_nonneg .., Keys.ladder L kem _ _ _ D _ _ _ ρ.mean ρ.worst ρ.spread h⟩]
set_option exponentiation.threshold 600 in
attribute [local irreducible] Layer.run Game.chance Law.Calls in
theorem stores_le (middle : Middle) (hk : k ∈ kemTerms C d) {B B'} (reads : Reads C B B') (few : Few F C B' d) (p) :
    0 ≤ outer F (sides F C k B') p (fun level => (toPrf F C level).run B ()) ∧ collision F p + 1 / 2 ^ 321 + Game.chance (real F C fitting) B ≤
      outer F (sides F C k B') p (fun level => (toPrf F C level).run B ()) + (1 / 2 ^ 321 + (prfs F false).chance ((toPrf F C 6).run B)) := by
  have price (back) := priced C hk (few back)
  refine ⟨add_nonneg (add_nonneg ENNReal.toReal_nonneg (sum_nonneg fun back _ => add_nonneg (price back).1 (abs_nonneg _)))
    (sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  obtain ⟨l, l'⟩ := Keys.lasting E L _ F C B
  obtain ⟨b, -⟩ := Keys.capsules E L _ F C B
  obtain ⟨c, c', -⟩ := Keys.derived E L _ F C B
  have m := (middle E L kem Z γ F C B B' reads).trans (add_le_add_right (sum_le_sum fun back _ => add_le_add_left (price back).2 _) _)
  have k2 (n : ℕ) : (prfs F true).chance ((toPrf F C n).run B) - (prfs F false).chance ((toPrf F C n).run B) ≤
      advantage (prfs F) ((toPrf F C n).run B ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k6 := k2 5; have k7 := k2 6
  rw [outer, sides, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  linarith
set_option exponentiation.threshold 600 in
theorem rises (A : AfterKeygen.Adversary F) {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
    (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε : ℝ} (o : ℝ)
    (n0 : 0 ≤ n) (e : 0 ≤ ε) : bound n ε o (AfterKeygen.machinery F C A) (AfterKeygen.core F C A) ≤ bound n ε o
      (AfterKeygen.Solver.staying F C A + x ((AfterKeygen.Solver.generator F C).run A ()))
      (2 ^ (1.21 : ℝ) * y ((AfterKeygen.Solver.forger F C).run A)) := by
  have := (AfterKeygen.Solver.rises F C A u f n0 e).1
  simp only [bound] at this ⊢
  linarith
attribute [local irreducible] Layer.run Game.chance Law.Calls sides outer in
theorem unforgeable_of (tables : Tables) (counts : Counts) (middle : Middle) : Unforgeable :=
  fun E L kem Z γ F C x hx y hy d k hk ε qH M fits pos right => by
  have f : ∀ B, World.rom.nma65 true B ≤ y B := hy.elim Top.key_term fun ⟨passes, pre, S, low, high, e⟩ B =>
    e ▸ Graupel.Ending.toStock B passes pre S low high
  refine ⟨fun A side b => ?_, fun n A side b => ?_⟩
  · obtain ⟨o0, le⟩ := stores_le F C middle hk ((tables E L kem Z γ F C).1 A) ((counts E L kem Z γ F C d).1 A side)
      ((AfterKeygen.toCollision F C).run (answered A) ())
    exact (AfterKeygen.classical_le AfterKeygen.hops (AfterKeygen.signs F C _).1 o0
      ((AfterKeygen.hops.layered E L _ F C _ fits).trans le) fits pos right b).trans (rises F C _ hx f _ (Top.calls_nonneg _ M) pos)
  · let S := Strong.Generated.onReal F C n
    have s : S.stores.run (answered A) = Strong.Generated.caller F C ((Strong.Generated.front F n).run (answered A)) := composes ..
    have c : S.collision.run (answered A) = (AfterKeygen.toCollision F C).run ((Strong.Generated.front F n).run (answered A)) := composes ..
    have q (level) : (S.prf C level).run (answered A) = (toPrf F C level).run (S.stores.run (answered A)) := composes ..
    obtain ⟨o0, le⟩ := stores_le F C middle hk ((tables E L kem Z γ F C).2 n A) ((counts E L kem Z γ F C d).2 n A side)
      (S.collision.run (answered A) ())
    let o := outer F (sides F C k ((passing S.stores).run (blind A))) (S.collision.run (answered A) ())
      fun level => (toPrf F C level).run (S.stores.run (answered A)) ()
    have top := Strong.Generated.classical_le (o := fun B => if B = answered A then o else S.outer C B) Strong.Generated.hops fits pos right
      (Strong.Generated.hops.split E L _ F C n) (fun B => ?_) hx f b
    · rw [if_pos rfl] at top
      have same : (fun level => (S.prf C level).run (answered A) ()) = fun level => (toPrf F C level).run (S.stores.run (answered A)) () :=
        funext fun level => congrFun (q level) ()
      exact top.trans_eq (congrArg (fun q => S.terms (answered A) x y (outer F (sides F C k ((passing S.stores).run (blind A)))
        (S.collision.run (answered A) ()) q) (bound (calls (qH + 11 * n) M) ε)) same.symm)
    split_ifs with e
    · subst e
      refine ⟨o0, (Strong.Generated.hops.layered E L _ F C _ fits).trans ?_⟩
      rw [← s, ← c, Strong.Generated.ideal, ← s]
      exact le
    · exact Strong.Generated.real_above n Strong.Generated.hops fits B
end Graupel.Reshare.Joins.Sides
