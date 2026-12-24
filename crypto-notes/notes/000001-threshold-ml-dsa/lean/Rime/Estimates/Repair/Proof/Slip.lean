import Rime.Estimates.Repair.Proof.Bound.Base
import Rime.Estimates.Repair.Statement.Slip
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Slip
open Classical Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
theorem sure {α : Type} (p : PMF α) (f : α → Bool) :
    fixed (fun _ => ()) (sample p >>= fun a => pure (f a) : Closed Bool) true = p.toOuterMeasure {a | f a} := by
  show (p.bind fun a => PMF.pure (f a)) true = _
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  cases h : f a <;> simp [h, Set.indicator]
theorem drawn {α : Type} (p : PMF α) (f : α → Closed Bool) :
    fixed (fun _ => ()) (sample p >>= f) true = avg p fun a => fixed (fun _ => ()) (f a) true := bind_true p _
theorem listed {K : Kem} {γ : ℝ} (h : Spread K γ) (x : Dig) (l : List K.CT) :
    (unif Key).toOuterMeasure {m | (K.enc (K.gen x).1 m).1 ∈ l} ≤ l.length * .ofReal γ := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [show {m | (K.enc (K.gen x).1 m).1 ∈ c :: l} = {m | (K.enc (K.gen x).1 m).1 = c} ∪ {m | (K.enc (K.gen x).1 m).1 ∈ l} by
      ext m; simp]
    refine (MeasureTheory.measure_union_le _ _).trans ((add_le_add (h.2 x c) ih).trans (le_of_eq ?_))
    push_cast [List.length_cons]; ring
def failsAt (K : Kem) (x : Dig) : ℝ≥0∞ :=
  (unif Key).toOuterMeasure {m | K.dec (K.gen x).2 (K.enc (K.gen x).1 m).1 ≠ (K.enc (K.gen x).1 m).2}
theorem fails_eq (K : Kem) : fails K = (avg (unif Dig) (failsAt K)).toReal := by
  refine congrArg ENNReal.toReal ((drawn _ _).trans (congrArg _ (funext fun x => ?_)))
  exact (sure _ _).trans (congrArg _ (Set.ext fun _ => decide_eq_true_iff))
theorem slip_eq (K : Kem) (S : Dig → Closed (List K.CT)) : slip K S = (avg (unif Dig) fun x => avg (fixed (fun _ => ()) (S x)) fun l =>
    (unif Key).toOuterMeasure {m | (K.enc (K.gen x).1 m).1 ∈ l ∨
      K.dec (K.gen x).2 (K.enc (K.gen x).1 m).1 ≠ (K.enc (K.gen x).1 m).2}).toReal := by
  refine congrArg ENNReal.toReal ((drawn _ _).trans (congrArg _ (funext fun x => ?_)))
  rw [fixed_bind, bind_true]
  exact congrArg _ (funext fun l => (sure _ _).trans (congrArg _ (Set.ext fun _ => decide_eq_true_iff)))
theorem avg_plus {α : Type} (p : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) : avg p (fun a => f a + c) = avg p f + c := by
  simp only [avg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem avg_same {α : Type} (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  simp only [avg, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem failsAt_le (K : Kem) (x : Dig) : failsAt K x ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ _)).trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
theorem split : Split := fun K S n γ h hl => by
  have top : avg (unif Dig) (failsAt K) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun x _ => failsAt_le K x).trans (avg_same _ 1).le)
  have e : fails K + n * γ = (avg (unif Dig) (failsAt K) + n * .ofReal γ).toReal := by
    rw [ENNReal.toReal_add top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top), fails_eq, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal h.1]
  rw [e, slip_eq]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top⟩) ?_
  rw [← avg_plus]
  refine avg_le_avg fun x _ => (avg_le_avg fun l m => ?_).trans (avg_same _ _).le
  rw [Set.ofPred_or, add_comm]
  exact (MeasureTheory.measure_union_le _ _).trans (add_le_add ((listed h x l).trans (by gcongr; exact hl x l m)) le_rfl)
theorem named [M : Caps] : Named := fun ρ m W C' ld y f ok c i j A γ h => by
  intro x
  have a : x ≤ fails W.kem + (ρ.n * M.restores + M.perKey : ℕ) * γ :=
    split W.kem _ _ γ h (((Bound.claims.2.2.2.2.2.2 ρ m W C' ld y f ok 0).1.2.1 c i j).2 A)
  refine ⟨a, fun mv u v => a.trans ?_⟩
  obtain ⟨-, -, -, hb, ht⟩ := mv
  have n := (Bound.row_caps ρ m).1
  have k : ((ρ.n * M.restores + M.perKey : ℕ) : ℝ) ≤ 2 ^ 28 := by
    have := Nat.mul_le_mul n ht
    exact_mod_cast (show ρ.n * M.restores + M.perKey ≤ 2 ^ 28 by omega)
  exact (add_le_add u (mul_le_mul k v h.1 (by norm_num))).trans (by norm_num)
theorem one_key (ct : Key) : (unif Key).toOuterMeasure {m | m = ct} ≤ .ofReal (1 / 2 ^ 256) := by
  rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    show Fintype.card Key = 256 ^ 32 by simp, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  exact le_of_eq (congrArg _ (by norm_num))
theorem toy : fails Rime.Live.toyKem = 0 ∧ Spread Rime.Live.toyKem (1 / 2 ^ 256) :=
  ⟨by rw [fails_eq]; simp [failsAt, avg], by norm_num, fun _ => one_key⟩
theorem met : Met := by
  refine ⟨⟨_, toy⟩,
    ⟨⟨Unit, Unit, Unit, fun _ => ((), ()), fun _ => true, fun _ _ => ((), 0), fun _ _ => 0⟩, ?_, (), ?_⟩,
    ⟨⟨Unit, Unit, Key, fun _ => ((), ()), fun _ => true, fun _ m => (m, 0), fun _ _ => 1⟩, ⟨by norm_num, fun _ => one_key⟩, ?_⟩⟩
  · rw [fails_eq]; simp [failsAt, avg]
  · rw [slip_eq]
    have e : avg (PMF.pure [()]) (fun l : List Unit => (unif Key).toOuterMeasure {_m | () ∈ l ∨ (0 : Key) ≠ 0}) = 1 := by
      rw [avg, tsum_eq_single [()] fun b hb => by simp [hb]]
      simp [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)]
    exact (congrArg ENNReal.toReal ((congrArg _ (funext fun _ => e)).trans (avg_same _ 1))).trans ENNReal.toReal_one
  · rw [slip_eq]
    have z : (1 : Key) ≠ 0 := fun e => absurd (congrFun e 0) (by decide)
    simp [z, avg_same]
/-- The term slip is bounded by a failure rate and a spread. -/
theorem claims [Caps] : Claims := ⟨split, named, met⟩
end Rime.Estimates.Repair.Slip
