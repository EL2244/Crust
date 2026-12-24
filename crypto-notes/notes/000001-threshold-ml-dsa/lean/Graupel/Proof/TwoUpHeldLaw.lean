import Common.Hops.Proof.On
import Graupel.Proof.TwoUpHeldFit
import Graupel.Proof.UpSumBase
import Graupel.Proof.UpSumLaw
import Graupel.Proof.UpTool
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Reads aims_val beside host_on modulus val_call)
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Lock (each_pmf_map each_bind)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.NoiseDraw (bits)
open Graupel.Proof.Up.Sums (inputs up sum_hon modulus_pos)
open scoped ENNReal
variable {E : Sign.Engine} {S : Setup E} {T : ℕ} {P : Finset Party} {k : SmudgeStep} {n : ℕ} {v : Party → Fin n → ZQ} {K : Fin n → ZQ}
  {r : Fin n → ℝ} {x : Values}

theorem ask_centred (h : S.Fits) (f : Fit S T P k v K r) : Centred S T P k v K r (ask S T P k v K r).centre := by
  have : ∃ c, Centred S T P k v K r c := by
    obtain ⟨e, he, a⟩ := f
    have m := modulus_pos k
    refine ⟨fun i => ∑ a, (inputs S P k v i a).1.1 - modulus k * e i, by simpa only [sub_sub_cancel] using he, fun i => ?_⟩
    have := (EqModOne.sum univ fun b _ => h.aims (k.draw i) k (v (S.hon P b) i)).add (aims_val (K i))
    rw [sum_hon fun j => v j i] at this
    obtain ⟨z, hz⟩ := this.differ (a i)
    refine ⟨z, ?_⟩
    rw [← sum_div, ← eq_sub_iff_add_eq, div_eq_iff m.ne'] at hz
    unfold inputs; linarith
  simp only [ask, dif_pos this]; exact this.choose_spec
theorem ask_fits (h : S.Fits) (t : S.Takes P) (l : S.n ≤ T) (f : Fit S T P k v K r) (z : n ≤ k.size T) :
    (ask S T P k v K r).Fits (SmudgeStep.cap T) T :=
  ⟨z, card_pos.2 (h.nonempty t), ((card_le_card sdiff_subset).trans t.card_le).trans
    (by cases k <;> first | exact l | exact h.room.2), (ask_centred h f).1⟩
theorem real_law (G : (Fin n → ℤ) → ℝ≥0∞) : avg (ask S T P k v K r).real (fun y => G fun i => (y i).2) =
    avg (each _ fun _ => each n fun i => NoiseDraw.noise (k.draw i)) fun d => G (∑ a, S.noisy k (v (S.hon P a)) (d a)) :=
  Sums.real_law (r := r) G
theorem ideal_law {v : (Party → S.Share) → Party → Fin n → ZQ} {f off} (h : S.Fits) (fit : Fit S T P k (v f) (missing S P v off) r)
    (N : ℕ) [NeZero N] : ∃ z : Fin n → ℤ, ∀ G : (Fin n → ℤ) → ℝ≥0∞,
    avg ((ask S T P k (v f) (missing S P v off) r).ideal N) (fun y => G fun i => (y i).2) = avg (known S P k v off) fun u =>
      avg (each n fun i => idealSum N (k.draw i) (NoiseDraw.deviation (k.draw i)) #(P \ S.bad) (modulus k * r i - u i + (modulus k * z i : ℤ))) G := by
  choose z hz using (ask_centred h fit).2
  refine ⟨z, fun G => ?_⟩
  simp only [SumRequest.ideal, coined, known, each_bind, each_pmf_map, Hyb.avg_map, Hyb.avg_bind']
  refine congrArg _ (funext fun e => congrArg (avg · G) (congrArg _ (funext fun i => congrArg _ ?_)))
  refine (congrArg (· + _) (hz i)).trans ?_
  have (a b c d : ℝ) : a - b + c + d = a - (b - d) + c := by ring
  rw [Int.cast_mul, Int.cast_natCast]; exact this ..

theorem blinded_fits (h : ∃ c, Small x c) : (blinded x).Fits (SmudgeStep.cap T) T := by
  refine ⟨by show 40 ≤ 400; decide, le_rfl, by show 1 ≤ 128; decide, ?_⟩
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) h.choose_spec.2
  show (∑ _ : Fin 1, (((if h : ∃ c, Small x c then h.choose else 0) i : ℤ) : ℝ) - 0) ^ 2 = _
  rw [dif_pos h, Fin.sum_univ_one, sub_zero]
theorem blinded_real (h : ∃ c, Small x c) (G : Values → ℝ≥0∞) :
    avg (blinded x).real (fun y => G fun i => ((y i).2 : ZQ)) = avg blind fun y => G (x + y) := by
  have one (p : PMF ℤ) : (each 1 fun _ => p) = p.map fun a _ => a := congrArg p.bind (funext fun a =>
    (PMF.pure_bind ..).trans (congrArg PMF.pure (funext fun i : Fin 1 => by fin_cases i; rfl)))
  simp only [SumRequest.real, blinded, shownSum, tableSampler, roundedDraw, each_pmf_map, one, PMF.map_comp, Hyb.avg_map, blind, dif_pos h]
  refine congrArg _ (funext fun d => congrArg G (funext fun i => ?_))
  have o (C d : ℤ) : roundGrid 0 C d = C + d := by
    rw [(Round.shape 0).2, Int.floor_eq_iff]; push_cast; constructor <;> linarith
  show ((∑ _ : Fin 1, roundGrid 0 (h.choose i) (d i) : ℤ) : ZQ) = x i + d i
  rw [Fin.sum_univ_one, o, Int.cast_add, h.choose_spec.1]
theorem blinded_ideal (N : ℕ) [NeZero N] (G : Values → ℝ≥0∞) : avg ((blinded x).ideal N) (fun y => G fun i => ((y i).2 : ZQ)) =
    avg (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast) G := by
  have zero : (each 1 fun _ => roundCoin 0) = .pure 0 := by
    rw [show roundCoin 0 = .pure 0 from (congrArg (PMF.map · _) (funext fun i => by fin_cases i; rfl)).trans (PMF.map_const ..)]
    exact Lock.each_pmf_pure _
  simp only [SumRequest.ideal, blinded, coined, tableSampler, SmudgeStep.draw, bits, zero, PMF.pure_bind, each_pmf_map, Hyb.avg_map, idealSum]
  simp

variable (g : (z : Sign.Top) → z.Ans E) (T) (H : ℕ) (law : (x : SumRequest tableSampler) → PMF x.Value)
def flooding : (y : (Sign.Top ⊕ SumRequest tableSampler) ⊕ Empty) → (SmudgeStep → ℕ) →
    PMF (Two (SmudgeReply tableSampler (Top.Ans E)) Nothing y × (SmudgeStep → ℕ)) :=
  beside (V := Nothing) (fun e => e.elim) ((floods (Top.dist E) T H law).fix g).host
theorem reads_up : Reads g (flooding T g H law) up := fun _ _ =>
  (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
variable {T}
theorem val_asked (y : SumRequest tableSampler) {c : SmudgeStep → ℕ} (f : y.Fits (SmudgeStep.cap T) T) (l : c y.step < y.step.count H) (fin) :
    Hop.val (flooding T g H law) fin (call (Sum.inl (Sum.inr y))) c =
      avg (law y) fun v => fin (some v) (update c y.step (c y.step + 1)) := by
  refine (val_call (flooding T g H law) (Sum.inl (Sum.inr y)) _ c).trans ?_
  refine (congrArg (avg · _) (host_on (Top.dist E) _ _ _ g (Sum.inr y) c)).trans ?_
  refine (congrArg (fun p => avg (fixed g p) _) (if_pos ⟨f, l⟩)).trans ?_
  refine (congrArg (avg · _) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_)
  exact congrArg (avg · _) (PMF.bind_pure _)
theorem val_sought {c : SmudgeStep → ℕ} (f : (ask S T P k v K r).Fits (SmudgeStep.cap T) T) (l : c k < k.count H) (fin) :
    Hop.val (flooding T g H law) fin (sought S T P k v K r) c =
      avg (law (ask S T P k v K r)) fun y => fin (fun i => (y i).2) (update c k (c k + 1)) :=
  (val_map ..).trans (val_asked g H law _ f l _)
theorem val_listing {c : SmudgeStep → ℕ} (f : ∃ c, Small x c) (l : c .reshare < H) (fin) : Hop.val (flooding T g H law) fin (listing x) c =
    avg (law (blinded x)) fun y => fin (fun i => ((y i).2 : ZQ)) (update c .reshare (c .reshare + 1)) :=
  (val_map ..).trans (val_asked g H law _ (blinded_fits f) l _)
theorem floods_val {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (T H : ℕ) (law : (x : SumRequest tableSampler) → PMF x.Value) (B) :
    ENNReal.ofReal ((floods ν T H law).chance B) =
      Hop.val (smudgeBox (SmudgeStep.cap T) T H (Hyb.tab ν) law) (fun b _ => indB b) (B ()) (fun _ => none, 0) := by
  rw [floods, Hyb.chance_on fixes, ENNReal.ofReal_toReal ((Hyb.val_le_one _ _ (fun _ _ => Hyb.ind_le _) _ _).trans_lt
    ENNReal.one_lt_top).ne, play, Hyb.val_bind, Hyb.val_pure, Hyb.val_bind]
  simp only [Hyb.val_pure]
  refine Hyb.val_project (fun s t => (t, s)) (fun x s t G => ?_) (fun b _ => indB b) (B ()) 0 fun _ => none
  rcases x with z | x
  · rw [Hyb.val_map, val_call]; exact (Hyb.avg_map ..).symm
  · simp only [smudgeBox]
    split_ifs
    · rw [Hyb.val_map, Hyb.val_sample]; exact (Hyb.avg_map ..).symm
    · rw [Hyb.val_pure]; exact (avg_pure ..).symm
theorem hop6 : Hop6 := fun Z V ν T H N _ a B hT hN a1 a2 => by
  have := Round.hopText.1 T H hT N _ _ _ _ (Hyb.tab ν) (B ()) (fun b _ => indB b) (fun _ => none) a hN
    (fun _ _ => Hyb.ind_le _) a1 a2
  have e : 0 ≤ 1 - 1 / a := sub_nonneg.2 (div_le_one_of_le₀ a1.le (by linarith))
  rw [← floods_val, ← floods_val, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (Hop.chance_nonneg ..)) e] at this
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (Hop.chance_nonneg ..)) _)).1 this
end Graupel.Proof.Two.Up.Held
