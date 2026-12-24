import Graupel.Proof.SignBase
import Graupel.Proof.SignCoreLaw
import Graupel.Proof.Signer.WCGateApart
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Common (Game)
open Graupel (chance)
open scoped ENNReal
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type} (C : Caps) (E : Engine)

theorem matrices : Matrices := ⟨smooth_few, Signer.W.Gate.apart⟩
def Good (A : Mat) : Prop := Smooth A ∧ Apart A
theorem good_few : chance (unif Mat) (¬ Good ·) ≤ .ofReal (eSmooth + eApart) := by
  rw [ENNReal.ofReal_add (by unfold eSmooth; positivity) (by unfold eApart; positivity)]
  refine le_trans ?_ (add_le_add matrices.1 matrices.2)
  refine le_trans (MeasureTheory.measure_mono (μ := (unif Mat).toOuterMeasure) fun A (h : ¬ Good A) => ?_)
    (MeasureTheory.measure_union_le (μ := (unif Mat).toOuterMeasure) _ _)
  exact not_and_or.1 h
theorem chance_avg {β : Type} (p : PMF β) (P : β → Prop) : chance p P = avg p fun x => if P x then 1 else 0 := by
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun x => by by_cases h : P x <;> simp [Set.indicator, h]
theorem lazy_stop (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (T) (b : Bool) :
    lazy ν ((· && b) <$> p) T true = if b then lazy ν p T true else 0 := by
  rw [lazy_map, map_true]
  cases b
  · simp only [Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
  · simp only [Bool.and_true, if_true, avg_true]
def worth (m : Mode) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (run (code C E m k) C k.pk ((code C E m k).forges k.pk) (B k.given) (.start, fun _ => none)) (fun _ => none) true
theorem worth_le (m B k) : worth C E m B k ≤ 1 := PMF.coe_le_one ..

section
variable {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {h' : (x : Q) → τ → PMF (R x × τ)} {fin' : α → τ → ℝ≥0∞}
theorem val_dead (live : σ → Prop) (stay : ∀ x s, ¬ live s → ∀ r ∈ (h x s).support, ¬ live r.2)
    (lost : ∀ a s, ¬ live s → fin a s = 0) (p : Prog Q R α) : ∀ s, ¬ live s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
  | draw q k ih => exact fun s b => by rw [val_draw]; simp only [ih _ s b, avg_const]
  | ask x k ih =>
    intro s b; rw [val_ask]
    exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
theorem val_live (proj : τ → σ) (live : σ → Prop)
    (step : ∀ x t, live (proj t) → h x (proj t) = (h' x t).map fun r => (r.1, proj r.2))
    (last : ∀ a t, fin a (proj t) = fin' a t) (stay : ∀ x s, ¬ live s → ∀ r ∈ (h x s).support, ¬ live r.2)
    (stay' : ∀ x t, ¬ live (proj t) → ∀ r ∈ (h' x t).support, ¬ live (proj r.2)) (lost : ∀ a s, ¬ live s → fin a s = 0)
    (p : Prog Q R α) : ∀ t, val h fin p (proj t) = val h' fin' p t := by
  induction p with
  | ret a => intro t; rw [val_ret, val_ret, last]
  | draw q k ih => intro t; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b t)
  | ask x k ih =>
    intro t; by_cases b : live (proj t)
    · rw [val_ask, val_ask, step x t b, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
    · rw [val_dead live stay lost _ _ b,
        val_dead (fun t => live (proj t)) stay' (fun a t b => (last a t).symm.trans (lost a _ b)) _ _ b]
end
theorem on_live [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (proj : τ → σ) (live : σ → Prop)
    (first : ∀ g, fixed g f = (fixed g f').map fun y => (y.1, proj y.2))
    (step : ∀ g x t, live (proj t) → fixed g (h x (proj t)) = (fixed g (h' x t)).map fun r => (r.1, proj r.2))
    (last : ∀ g a t, fixed g (l a (proj t)) = fixed g (l' a t))
    (stay : ∀ g x s, ¬ live s → ∀ r ∈ (fixed g (h x s)).support, ¬ live r.2)
    (stay' : ∀ g x t, ¬ live (proj t) → ∀ r ∈ (fixed g (h' x t)).support, ¬ live (proj r.2))
    (lost : ∀ g a s, ¬ live s → fixed g (l a s) true = 0) (A) :
    (Game.on ν f h l).chance A = (Game.on ν f' h' l').chance A := by
  have same (g) : fixed g (play f h l A) true = fixed g (play f' h' l' A) true := by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, first, avg_map]
    simp only [fixed_run]
    exact congrArg _ (funext fun y =>
      val_live proj live (step g) (fun a t => congrArg (· true) (last g a t)) (stay g) (stay' g) (lost g) _ _)
  have le (p p' : Prog Z V Bool) (e : ∀ g, fixed g p true = fixed g p' true) :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [e, one_mul, add_zero]; exact le_self_add
  rw [chance_on, chance_on, le_antisymm (le _ _ same) (le _ _ fun g => (same g).symm)]
end Graupel.Proof.Sign.SetAt
