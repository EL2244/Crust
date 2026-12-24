import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.Takes
import Graupel.Adaptive.Keygen.Proof.Back.Parts
import Graupel.Keygen.Links.Proof.Starts
/-! # Exact draws in the later rounds: the ratio of the laws, and the join -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Draw)
open Graupel.Keygen.Links (Tools Coins MaskTape ErrorTape)
open Graupel.Keygen.Links.Tapes (even unif_eq mean_prod Even mean_draw unif_indep)
open Wire (Spare)
open scoped ENNReal
local instance : _root_.Finite Coins := inferInstance
local instance : _root_.Finite MaskTape := inferInstance
local instance : _root_.Finite ErrorTape := inferInstance

/-- The coins of a party are a tape for its draws. -/
def tape : Tape := ⟨Coins × Coins, unif _, drawn, ext_mean fun G => by
  rw [mean_map, ← mean_draw, unif_eq, unif_eq MaskTape, unif_eq ErrorTape, ← mean_prod fun p : MaskTape × ErrorTape =>
    G { Keygen.Links.masks p.1 with e := Keygen.Links.errors p.2 }]
  exact (Even.both (Even.fst (α := MaskTape)) ((Even.fst (α := ErrorTape)).comp (Even.snd (α := MaskTape))))
    fun p => G { Keygen.Links.masks p.1 with e := Keygen.Links.errors p.2 }⟩
theorem ratio (φ : Tapes → ℝ≥0∞) : (mean (unif Kept) fun ω => φ (fitted ω)) ≤ .ofReal (Real.exp (2 ^ (-70 : ℝ))) * mean tapes φ := by
  have := (Back.Part.fitted_le (D := tape)).mean_le φ
  rw [unif_indep]
  exact (mean_map ..).symm.trans_le this
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count}
/-- The chance of a program in the game with one party. -/
def value (p : Solo.Caller T N F (Forgery types)) (b : Plays.Lone T N F) : ℝ≥0∞ :=
  mean (lawWith (single T N h F c) p ((false, b), fun _ => none)) fun r =>
    Channels.win (ro dist) ((solo T N h F c).last r.1 r.2.1.2 : Keygen.Code Prop) r.2.2
theorem chance_eq (B : (solo T N h F c).Adversary) :
    .ofReal ((solo T N h F c).chance N (others N h) B) = mean (Plays.Lone.law T N F) (value (h := h) (c := c) (B ())) := by
  rw [Keygen.Whole.Host.chance, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((Plays.mean_solo ..).trans (congrArg _ (funext fun b => ?_)))
  exact (mean_lawWith_seq ..).trans (mean_lawWith_serve ..)
theorem value_sample {γ : Type} (μ : PMF γ) (f : γ → Solo.Caller T N F (Forgery types)) (b) :
    value (h := h) (c := c) (sample μ >>= f) b = mean μ fun g => value (h := h) (c := c) (f g) b := mean_bind ..
theorem value_layer (L : Layer T N F Λ) (A : Wire.Adversary Λ T N F) (b) : value (h := h) (c := c)
    ((fun r => kept N h r.2.fallen r.1) <$> tabled ((A ()).serve L (.start Λ))) b = worth T N h F c L A b :=
  (mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans (Eq.trans
    (congrArg (fun g => mean (lawWith (under _ g) _ _) _) (funext₂ fun x _ => by cases x <;> rfl)) (mean_lawWith_serve (both T N h F c) ..))))
theorem primes_of (spreads : Spreads) : Primes := fun Λ T N h loads E F c A fit => by
  have nonneg (B) : 0 ≤ (solo T N h F c).chance N (others N h) B := Env.pr_nonneg ..
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (nonneg _)), ENNReal.ofReal_mul (Real.exp_pos _).le]
  have left : Wire.wired Λ T N h loads F c false A () = sample Spare.law >>= fun e =>
      (fun r => kept N h r.2.fallen r.1) <$> tabled ((A ()).serve (Wire.serving Λ T N h loads F e false) (.start Λ)) :=
    congrArg _ (funext fun e => by
      rw [tabled, Functor.map_map]
      refine congrArg₂ Bind.bind ?_ rfl
      congr 1; funext x _; cases x <;> rfl)
  have right (b) : value (h := h) (c := c) (wired T N loads F c Λ h A ()) b = mean Spare.law fun e => mean tapes fun y =>
      worth T N h F c (priming T N loads F Λ h e y) A b := (value_sample ..).trans (congrArg _ (funext fun e =>
    (value_sample ..).trans (congrArg _ (funext fun y => value_layer (priming T N loads F Λ h e y) A b))))
  rw [chance_eq, chance_eq, left, ← mean_mul]
  refine mean_mono _ fun b m => ?_
  rw [right, value_sample, ← mean_mul]
  refine mean_mono _ fun e _ => (value_layer ..).trans_le ?_
  exact ((writes Λ T N h loads E F c A e b fit).trans (mean_mono _ fun ω _ =>
    (takes Λ T N h loads E F c A e ω b fit).trans (spreads Λ T N h loads E F c A e _ fit b m))).trans
      (ratio fun y => worth T N h F c (priming T N loads F Λ h e y) A b)
end Graupel.Adaptive.Keygen.RoundsBack.Prime
