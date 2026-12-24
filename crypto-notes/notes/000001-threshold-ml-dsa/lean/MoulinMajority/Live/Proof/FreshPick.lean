import Common.OracleGames.Proof.Law
import Common.Tools.Prog
import Moulin.Model.IdealSigner
/-! # The pick of an attempt on new points

When the points that Steer asks of H are new and distinct, its answers are independent and uniform, so the pick has
the law of Steer on fresh answers, but for the chance that the seeds of its challenges meet each other or an earlier
point. -/
noncomputable section
namespace MoulinMajority.Live
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

def fillH : (n : ℕ) → Tab Ora.Ans → (Fin n → Bytes) → (Fin n → Out) → Tab Ora.Ans
  | 0, T, _, _ => T
  | n + 1, T, y, o => fillH n (update T (.h (y 0)) (some (o 0))) (fun i => y i.succ) (fun i => o i.succ)

theorem lazyT_each_fresh : ∀ (n : ℕ) (y : Fin n → Bytes), Injective y → ∀ T : Tab Ora.Ans, (∀ j, T (.h (y j)) = none) →
    lazyT Ora.law (each n fun j => (call (Ora.h (y j)) : X Out)) T = (each n fun _ => (unif Out : PMF Out)).map fun o => (o, fillH n T y o)
  | 0, y, _, T, _ => by
    show PMF.pure (Fin.elim0, T) = (PMF.pure Fin.elim0).map _
    rw [PMF.pure_map]; rfl
  | n + 1, y, hy, T, hT => by
    show lazyT Ora.law (call (Ora.h (y 0)) >>= fun a => (each n fun i => (call (Ora.h (y i.succ)) : X Out)) >>= fun v => pure ((Fin.cons a v : Fin (n + 1) → Out))) T = _
    rw [lazyT_bind]
    show (lazyT Ora.law (.ask (Ora.h (y 0)) .ret) T).bind _ = _
    rw [lazyT_ask_none _ (hT 0)]
    simp only [PMF.bind_bind, lazyT_ret, PMF.pure_bind]
    show ((unif Out : PMF Out)).bind (fun a => (lazyT Ora.law ((each n fun i => (call (Ora.h (y i.succ)) : X Out)) >>= fun v => pure ((Fin.cons a v : Fin (n + 1) → Out)))
      (update T (Ora.h (y 0)) (some a)))) = _
    have e (a : Out) : lazyT Ora.law ((each n fun i => (call (Ora.h (y i.succ)) : X Out)) >>= fun v => pure ((Fin.cons a v : Fin (n + 1) → Out)))
        (update T (Ora.h (y 0)) (some a)) = (each n fun _ => (unif Out : PMF Out)).map fun v => ((Fin.cons a v : Fin (n + 1) → Out), fillH (n + 1) T y ((Fin.cons a v : Fin (n + 1) → Out))) := by
      rw [lazyT_bind, lazyT_each_fresh n (fun i => y i.succ) (hy.comp (Fin.succ_injective _)) _ fun j => by
        rw [update_of_ne (fun h => Fin.succ_ne_zero j (hy (Ora.h.inj h))), hT]]
      rw [PMF.bind_map]
      simp only [Function.comp, lazyT_pure]
      rw [← PMF.bind_pure_comp]
      congr 1
    simp only [e]
    show (unif Out).bind (fun a => (each n fun _ => (unif Out : PMF Out)).map fun v => ((Fin.cons a v : Fin (n + 1) → Out), _)) =
      ((unif Out).bind fun a => (each n fun _ => (unif Out : PMF Out)).bind fun v => PMF.pure ((Fin.cons a v : Fin (n + 1) → Out))).map _
    rw [PMF.map_bind]
    congr 1; funext a
    rw [PMF.map_bind]
    simp only [PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl

theorem ex_pure {β : Type} (a : β) (f : β → ℝ≥0∞) : ∑' b, PMF.pure a b * f b = f a := by
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]; simp
theorem ex_bind {β γ : Type} (P : PMF β) (k : β → PMF γ) (f : γ → ℝ≥0∞) :
    ∑' c, P.bind k c * f c = ∑' b, P b * ∑' c, k b c * f c := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem ex_map {β γ : Type} (P : PMF β) (g : β → γ) (f : γ → ℝ≥0∞) : ∑' c, P.map g c * f c = ∑' b, P b * f (g b) := by
  rw [PMF.map, ex_bind]; simp only [Function.comp, ex_pure]
theorem ex_lazyT_pure {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (a : β) (T : Tab V) (f : β × Tab V → ℝ≥0∞) :
    ∑' c, lazyT ν (pure a) T c * f c = f (a, T) := ex_pure (a, T) f
theorem ex_le_one {β : Type} (P : PMF β) (f : β → ℝ≥0∞) (h : ∀ b, f b ≤ 1) : ∑' b, P b * f b ≤ 1 :=
  (ENNReal.tsum_le_tsum fun b => mul_le_of_le_one_right' (h b)).trans_eq (PMF.tsum_coe P)

variable (r : Row)
def pickOf (A : Mat) (wt : Digits) (o o' : Fin 16 → Out) : Option Pick :=
  (first (fun j => sampleInBall (o' j))).map fun j => ⟨least r A wt j, take 48 (o j), sampleInBall (o' j)⟩
def Clash (A : Mat) (mu : Bytes) (wt : Digits) (T : Tab Ora.Ans) (o : Fin 16 → Out) : Prop :=
  ¬ Injective (fun j => take 48 (o j)) ∨ ∃ j, fillH 16 T (points r A mu wt) o (.h (take 48 (o j))) ≠ none

/-- The mean of any quantity at most 1 of Steer's pick on new, distinct points is at most its mean on fresh answers plus
the chance of a clash of the challenges' seeds. -/
theorem steer_fresh (A : Mat) (mu : Bytes) (wt : Digits) (T : Tab Ora.Ans) (inj : Injective (points r A mu wt))
    (new : ∀ j, T (.h (points r A mu wt j)) = none) (F : Option Pick → ℝ≥0∞) (hF : ∀ p, F p ≤ 1) :
    ∑' q, lazyT Ora.law (pickOffset r (fun y => (call (Ora.h y) : X Out)) A mu wt) T q * F q.1 ≤
      (∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * ∑' o', (each 16 fun _ => (unif Out : PMF Out)) o' * F (pickOf r A wt o o')) +
      ∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * (if Clash r A mu wt T o then 1 else 0) := by
  unfold pickOffset
  rw [each_map (fun j => (call (Ora.h (points r A mu wt j)) : X Out)) fun _ o => take 48 o]
  show ∑' q, lazyT Ora.law (((fun v j => take 48 (v j)) <$> each 16 fun j => (call (Ora.h (points r A mu wt j)) : X Out)) >>= fun ct =>
    (each 16 fun j => sampleInBall <$> (call (Ora.h (ct j)) : X Out)) >>= fun c =>
      pure ((first c).map fun j => (⟨least r A wt j, ct j, c j⟩ : Pick))) T q * F q.1 ≤ _
  rw [lazyT_bind, ex_bind, lazyT_map, ex_map, lazyT_each_fresh 16 _ inj T new, ex_map, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun o => ?_
  rw [← mul_add]
  gcongr
  dsimp only
  by_cases cl : Clash r A mu wt T o
  · rw [if_pos cl]
    refine le_add_left ?_
    rw [lazyT_bind, ex_bind]
    refine ex_le_one _ _ fun c => ?_
    rw [lazyT_pure, ex_pure]; exact hF _
  · rw [if_neg cl, add_zero]
    simp only [Clash, not_or, not_exists, not_not] at cl
    rw [each_map (fun j => (call (Ora.h (take 48 (o j))) : X Out)) fun _ o' => sampleInBall o', lazyT_bind, ex_bind, lazyT_map, ex_map,
      lazyT_each_fresh 16 _ cl.1 _ cl.2, ex_map]
    refine le_of_eq (tsum_congr fun o' => congrArg _ ((ex_lazyT_pure _ _ _ _).trans ?_))
    simp only [pickOf]
end MoulinMajority.Live
