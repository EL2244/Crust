import Common.Hops.Proof.Eval
import Common.OracleGames.Proof.Move
import Common.Tools.Encoding
import Common.Tools.Prog
import Shared.Games.Base.Mean
import Moulin.Model.Problems
import Moulin.Proof.Gauss.Core.Ideal
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {β : Type}
def muOf (h : Bytes → Out) (k : PK) (m : Bytes) : Bytes := take 64 (h (take 64 (h k.encode) ++ m))
def highOf (h : Bytes → Out) (k : PK) (y : Sig) : Vec 6 (ZMod 16) :=
  fun i => useHint (y.h i) ((k.A.app y.z - scale (sampleInBall (h y.ct)) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
theorem length_muOf (h k m) : (muOf h k m).length = 64 := by rw [muOf, length_take64]
variable (g : Bytes → Out) (H : Bytes → P Out)
theorem eval_recompute (k m y) : Hop.eval g (recompute H k m y) =
    (muOf (fun x => Hop.eval g (H x)) k m, highOf (fun x => Hop.eval g (H x)) k y, sampleInBall (Hop.eval g (H y.ct))) := by
  simp only [recompute, digest, eval_bind, eval_pure]; rfl
theorem eval_verify (k m y) : Hop.eval g (verify H k m y) = (size (centred y.z) < 524288 - 196 ∧ y.ct = take 48 (Hop.eval g (H
    (muOf (fun x => Hop.eval g (H x)) k m ++ w1Encode (highOf (fun x => Hop.eval g (H x)) k y))))) := by
  simp only [verify, eval_bind, eval_pure, eval_recompute]
variable {H}
theorem noDraw_recompute (h : ∀ x, NoDraw (H x)) (k m y) : NoDraw (recompute H k m y) :=
  noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_verify (h : ∀ x, NoDraw (H x)) (k m y) : NoDraw (verify H k m y) :=
  noDraw_bind (noDraw_recompute h k m y) fun _ => noDraw_bind (h _) fun _ => trivial
def Solved (A : Mat) (t : Vec 6 Fq) (r : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) (c : Chal) : Prop := r.1.length = 64 ∧
  size (centred r.2.2) ≤ 724481 ∧ size (centred ((fun k => (523776 * (r.2.1 k).val : Fq)) - (A.app r.2.2 - scale c t))) ≤ 724481
def checkSis (A : Mat) (t : Vec 6 Fq) (r : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) : P Prop := do
  pure (Solved A t r (sampleInBall (← call (take 48 (← call (r.1 ++ w1Encode r.2.1))))))
theorem noDraw_check (A t r) : NoDraw (checkSis A t r) := fun _ _ => trivial
theorem map_decide (p : PMF Prop) : (p.map fun b => decide b) true = p True := by
  rw [PMF.map_apply]
  exact (tsum_eq_single True fun b hb => if_neg fun h => hb (eq_true (of_decide_eq_true h.symm))).trans (if_pos (by simp))
theorem pure_le {a b : Bool} (h : a → b) : (PMF.pure a : PMF Bool) true ≤ (PMF.pure b : PMF Bool) true := by
  cases a <;> cases b <;> simp at h ⊢
theorem aside_upper (p : P β) : aside (V' := Nothing) (fun _ => pure ()) (upper p) = p := by
  have e (T) : (upper p).serve (keeps (V' := Nothing) fun _ => pure ()) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e, Functor.map_map]; exact id_map p
theorem sis_eq (D : Mat × Vec 6 Fq → P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : selfTarget D = (lazy (fun _ => unif Out)
    (sample (unif (Mat × Vec 6 Fq)) >>= fun i => (fun b : Prop => decide b) <$> (D i >>= checkSis i.1 i.2)) (fun _ => none) true).toReal := by
  rw [selfTarget, Pr, older.1, ← _root_.map_bind, lazy_map, map_decide]
  rfl
end Shared.Gauss.Core
