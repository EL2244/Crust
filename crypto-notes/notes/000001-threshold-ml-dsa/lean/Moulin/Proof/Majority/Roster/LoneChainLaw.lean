import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.TossLaw
import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Whole.Commit.Store
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine Moulin.Engine.Maj
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT lazyT_map)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_map val_sample)
variable {G : Setup} {F : Face G} {α β σ τ Q Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

theorem val_embed {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (f : τ → σ)
    (step : ∀ x t g, avg (h x (f t)) g = avg (h' x t) fun r => g (r.1, f r.2)) (fin : β → σ → ℝ≥0∞) (p : Prog Q R β) (t : τ) :
    val h fin p (f t) = val h' (fun a t => fin a (f t)) p t := by
  induction p generalizing t with
  | ret a => simp only [Tool.Hyb.val_ret]
  | draw p k ih => simp only [Tool.Hyb.val_draw, ih]
  | ask x k ih => simp only [Tool.Hyb.val_ask, step, ih]
theorem upd_self {ι : Type} {β : ι → Type} {d : DecidableEq ι} (a : ι) (v : β a) (f : ∀ a, β a) :
    @Function.update ι β d f a v a = v := Function.update_self ..
theorem upd_ne {ι : Type} {β : ι → Type} {d : DecidableEq ι} {a a' : ι} (h : a ≠ a') (v : β a') (f : ∀ a, β a) :
    @Function.update ι β d f a' v a = f a := Function.update_of_ne h ..
theorem pure_both {γ : Type} {a : β} {b : γ} {f : β → ℝ≥0∞} {g : γ → ℝ≥0∞} (h : f a = g b) :
    avg (.pure a) f = avg (.pure b) g := (avg_pure _ _).trans (h.trans (avg_pure _ _).symm)
def join (T : Tab V) (T' : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => T' z
theorem join_none : join (V := V) (V' := V') (fun _ => none) (fun _ => none) = fun _ => none := by
  funext z; cases z <;> rfl
variable (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (T : Tab V) (T' : Tab V')
theorem tab_left (z : Z) (g : V z × Tab (Two V V') → ℝ≥0∞) : avg (tab (V := Two V V') (laws ν ν') (.inl z) (join T T')) g =
    avg (tab ν z T) fun r => g (r.1, join r.2 T') := by
  unfold tab
  rw [show join T T' (.inl z) = T z from rfl]
  cases T z with
  | some v => exact pure_both rfl
  | none =>
    refine (Tool.Hyb.avg_map ..).trans (Eq.trans ?_ (Tool.Hyb.avg_map ..).symm)
    refine congrArg _ (funext fun v => congrArg (fun T => g (v, T)) (funext fun y => ?_))
    rcases y with y | y
    · by_cases e : y = z
      · subst e; exact (upd_self ..).trans (upd_self y (some v) T).symm
      · refine (upd_ne (fun k => e (Sum.inl.inj k)) ..).trans (Eq.symm ?_)
        exact upd_ne (β := fun z => Option (V z)) e _ T
    · exact upd_ne Sum.inr_ne_inl ..
theorem tab_right (z : Z') (g : V' z × Tab (Two V V') → ℝ≥0∞) : avg (tab (V := Two V V') (laws ν ν') (.inr z) (join T T')) g =
    avg (tab ν' z T') fun r => g (r.1, join T r.2) := by
  unfold tab
  rw [show join T T' (.inr z) = T' z from rfl]
  cases T' z with
  | some v => exact pure_both rfl
  | none =>
    refine (Tool.Hyb.avg_map ..).trans (Eq.trans ?_ (Tool.Hyb.avg_map ..).symm)
    refine congrArg _ (funext fun v => congrArg (fun T => g (v, T)) (funext fun y => ?_))
    rcases y with y | y
    · exact upd_ne Sum.inl_ne_inr ..
    · by_cases e : y = z
      · subst e; exact (upd_self ..).trans (upd_self y (some v) T').symm
      · refine (upd_ne (fun k => e (Sum.inr.inj k)) ..).trans (Eq.symm ?_)
        exact upd_ne (β := fun z => Option (V' z)) e _ T'

variable (K : SeedLayer.Taking F α)
theorem pay_eq (a : α) (u : K.σ × Tab K.V) (b : Bool) :
    avg (lazyT K.ν (K.last a u.1) u.2) (fun r => indB (r.1 && !b)) = if b then 0 else Toss.pay K a u := by
  cases b
  · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, if_false]
    rw [Toss.pay, lazy_eq_map, ← Tool.Hyb.avg_ind, Tool.Hyb.avg_map]
  · simp only [Bool.not_true, Bool.and_false, if_true]
    exact Tool.Hyb.avg_const _ _
attribute [local irreducible] Maj.answer paired layer
theorem avg_congr {p : PMF β} {f g : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = g b) : avg p f = avg p g :=
  le_antisymm (avg_le_avg fun b hb => (h b hb).le) (avg_le_avg fun b hb => (h b hb).ge)
end MoulinUnaided.Whole.KeyStore.Chain
