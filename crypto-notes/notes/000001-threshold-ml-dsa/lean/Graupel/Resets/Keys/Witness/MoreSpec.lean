import Graupel.Resets.Keys.Witness.Spec
/-! # Graupel under copies, after influenced keys: the size of the bounds, the limit on corruptions and the order of counts

The figure 2 ^ (-130.91) for the evaluator's error is that of the circuit's noise analysis. The claim on size is for the
first four counts. The count in the clear has a bound of at least 2 ε, and no figure is proved for it. -/
noncomputable section
namespace Graupel.Resets.After.More
open Classical Finset Function Common
open Graupel.Adaptive.After (Dealt.table Ideal.table)
open Graupel.Adaptive.After.Control (readKey passes)
open Graupel.Tamper.Release (Test Answered)
variable {S : Source} {E : Evaluator} (C : Finset Party)

/-- Makes the choice and the change, and gives up. -/
def idle (c : S.Choice) (d : Change) : Adversary S E := fun _ =>
  .ask (.inr c) fun _ => .ask (.inl (.inr d)) fun _ => .ret ([], Reuse.void)
/-- Calls of the random oracles, as moves. -/
def asking (p : Prog Oracle Oracle.Ans Sig) : Prog (Call S) (Reply S) Sig :=
  p.via fun z => call (R := Reply S) (Sum.inl (Sum.inl (Move.oracle z)))
/-- Joins the shares that the opening shows, reads s1 from the changed table, and signs. It makes no search. -/
def thief (c : S.Choice) (d : Change) (msg : Bytes) : Adversary S E := fun y => do
  let b : Option Bodies ← call (R := Reply S) (Sum.inr c); let _ ← call (R := Reply S) (Sum.inl (Sum.inr d))
  let t := d.table (fill (b.getD 0) y.1)
  (msg, ·) <$> asking (Reuse.signZero t.pk msg (readKey t (∑ j ∈ C, lagrange C j • (y.2 j).elim 0 (·.secrets.share))))

/-- After each choice and change, the limit for the idle adversary is at most 2 ^ (-130.8) at 2 ^ 84 calls and 2 ^ 64 moves. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C d rel,
  limit F T N C (idle () d) Adaptive.After.dealt Dealt.table rel (2 ^ (-130.91 : ℝ)) (2 ^ 84) (2 ^ 64) ≤ 2 ^ (-130.8 : ℝ) ∧
  ∀ c, limit F T N C (idle c d) Adaptive.After.drawn Ideal.table rel (2 ^ (-130.91 : ℝ)) (2 ^ 84) (2 ^ 64) ≤ 2 ^ (-130.8 : ℝ)
/-- Control: with T corrupt parties the thief wins whenever the keys pass the test on errors. -/
def Steals : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C c d msg, 1 ≤ T → T ≤ #C →
  forge S F T N C (opened F C) (thief C c d msg) = passes S c d
/-- The counts are ordered: a release under any test, answered attempts, the last message, the opening. -/
def Order : Prop := ∀ (E : Evaluator) (F : Primitives E) C (test : Test E) κ w m,
  (passed F C test κ w m → passed F C Answered κ w m) ∧ (passed F C Answered κ w m → answered F C κ w m) ∧
  (answered F C κ w m → opened F C κ w m)
def Claims : Prop := Small ∧ Steals ∧ Order
end Graupel.Resets.After.More
