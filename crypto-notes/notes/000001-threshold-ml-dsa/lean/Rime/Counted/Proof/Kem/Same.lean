import Rime.Counted.Proof.Flat
import Rime.Counted.Proof.Library.Programs.LawPiece
import Rime.Counted.Proof.Library.Programs.SimSparse
open Cost Cost.Tight
noncomputable section
namespace Rime.Counted.Kem
open Classical Function Common Rime
open Common (Prog unif)
open Quantum (Same)
open scoped ENNReal

theorem filled {ι D : Type} [Fintype ι] [Fintype D] [Nonempty D] {G : (ι → Option D) → ℝ≥0∞}
    (hG : ∀ T z, T z = none → avg (unif D) (fun a => G (update T z (some a))) = G T) (l : Finset ι) :
    avg (unif (ι → D)) (fun d => G fun z => if z ∈ l then some (d z) else none) = G fun _ => none := by
  induction l using Finset.induction_on with
  | empty => simpa using avg_const _ _
  | insert z l hz ih =>
    rw [← Library.Programs.Sparse.unif_update z, avg_bind', ← ih]
    refine congrArg _ (funext fun d => ?_)
    rw [avg_map, ← hG _ z (if_neg hz)]
    refine congrArg _ (funext fun a => congrArg G (funext fun y => ?_))
    by_cases e : y = z
    · subst e; simp
    · simp [e]
variable (x : Caps) (j : ℕ) (i : Fin x.W.qRun)
theorem pair_served {σ : Type} (h : (c : B 1568) → σ → PMF (Decaps c × σ)) (φ : Bool × σ → ℝ≥0∞) (d : Fin x.W.qRun → Dig)
    (p : Prog (Pairing x.k.kem (Fin x.W.qRun)) (Pairing.Reply x.k.kem) Bool) : ∀ y l u b T s,
    mean (toPair x.k.kem (x.ρ.n ^ 2) j i).ν h φ ((p.serve (toPair x.k.kem (x.ρ.n ^ 2) j i).host (y, d, l, u, b)).bind fun r =>
      (toPair x.k.kem (x.ρ.n ^ 2) j i).last r.1 r.2) T s =
    mean (toPair' x j i).ν h φ ((p.serve (toPair' x j i).host (y, l, u, b)).bind fun r => (toPair' x j i).last r.1 r.2)
      (fun z => some (d z)) s := by
  induction p with
  | ret a => exact fun y l u b T s => (mean_ret _).trans (mean_ret _).symm
  | draw q k ih =>
    exact fun y l u b T s => (mean_draw ..).trans ((congrArg _ (funext fun a => ih a y l u b T s)).trans (mean_draw ..).symm)
  | ask c k ih =>
    intro y l u b T s
    refine (congrArg (mean _ h φ · T s) (bind_bind _ _ _)).trans (Eq.trans ?_ (congrArg (mean _ h φ · _ s) (bind_bind _ _ _)).symm)
    cases c with
    | key n =>
      dsimp only [toPair, toPair']
      split_ifs
      · exact ih _ y l u b T s
      · exact (ih _ y l u b T s).trans (by symm; exact mean_old (V := fun _ : Fin x.W.qRun => Dig) (z := n) rfl _)
    | enc n =>
      dsimp only [toPair, toPair']
      split_ifs
      · exact ih _ y _ u _ T s
      · exact (mean_draw ..).trans ((congrArg _ (funext fun m => ih _ y _ u b T s)).trans ((mean_old rfl _).trans (mean_draw ..)).symm)
      · exact (mean_draw ..).trans ((congrArg _ (funext fun m => ih _ y _ u b T s)).trans ((mean_old rfl _).trans (mean_draw ..)).symm)
      · exact (mean_draw ..).trans ((congrArg _ (funext fun m => ih _ y _ u b T s)).trans ((mean_old rfl _).trans (mean_draw ..)).symm)
      · exact (mean_draw ..).trans ((congrArg _ (funext fun m => ih _ y _ u b T s)).trans ((mean_old rfl _).trans (mean_draw ..)).symm)
      · exact ih _ y l u b T s
    | dec n ct =>
      dsimp only [toPair, toPair']
      split_ifs
      · exact ih _ y l _ b T s
      · refine (mean_below ..).trans (Eq.trans ?_ (mean_below ..).symm)
        exact congrArg _ (funext fun r => ih _ y l _ b T r.2)
      · exact (ih _ y l _ b T s).trans (by symm; exact mean_old (V := fun _ : Fin x.W.qRun => Dig) (z := n) rfl _)
theorem pair_same (A : Unit → Prog (Pairing x.k.kem (Fin x.W.qRun)) (Pairing.Reply x.k.kem) Bool) (y : B 1568 × B 1568 × Key) :
    Same ((toPair x.k.kem (x.ρ.n ^ 2) j i).run A y) ((toPair' x j i).run A y) := by
  refine Library.Programs.same_of_mean fun σ h φ s => (mean_draw ..).trans ?_
  refine Eq.trans (congrArg _ (funext fun d => pair_served x j i h φ d (A ()) y [] [] false _ s)) ?_
  have := filled (ι := Fin x.W.qRun) (D := Dig) (G := fun T => mean (toPair' x j i).ν h φ ((A ()).serve (toPair' x j i).host (y, [], [], false) |>.bind fun r =>
    (toPair' x j i).last r.1 r.2) T s) (fun T z => mean_ahead (ν := (toPair' x j i).ν) _ T s) Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this
end Rime.Counted.Kem
