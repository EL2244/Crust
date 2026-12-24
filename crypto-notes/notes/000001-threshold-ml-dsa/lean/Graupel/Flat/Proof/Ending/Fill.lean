import Graupel.Flat.Proof.Ending.Down
import Common.Tools.Product
/-! # Flat Graupel: the draws of attempts that were rejected ahead -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Common.Hop.Redraw (write)
open Graupel.Proof.Sign (Caps Cover Held values Yields Valid ballsOf short yields_balls yields_digest put_ne)
open Graupel.Proof.Sign.Table (via_digest)
open Graupel.Proof.Signer.W.Chain.Dither (writes_at writes_off sorted_injective)
open Graupel.Proof.Hops.Core (muOf length_muOf support_fixed avg_bind' avg_mul)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Graupel.Rejection (Outcome Answer idealBlock valueDistribution acceptRate)
open Graupel.LastMessage (most erase)
open Graupel.LastMessage.End (Won tested vis yields_tested)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
open scoped ENNReal
open Graupel.LastMessage.End (moved vis_moved avg_tsum)
open Common.Subgaussian (pi mean_pi_apart)
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {Q α β σ τ' E : Type} {R : Q → Type} (C : Caps)

/-! ## Late draws -/
theorem avg_swap (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg q fun b => F a b) = avg q fun b => avg p fun a => F a b := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm.trans (tsum_congr fun b => tsum_congr fun a => mul_left_comm ..)
/-- Independent draws, of which each may be drawn again. -/
theorem exists_draws (κ : Type) [Finite κ] [i : DecidableEq κ] (P : PMF E) : ∃ p : PMF (κ → E), ∀ j F,
    avg p F = avg P fun e => avg p fun D => F (update D j e) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  have := Fintype.ofFinite κ
  refine ⟨pi fun _ => P, fun j F => ?_⟩
  have e (D : κ → E) : F D = ∑' e, (if D j = e then 1 else 0) * F (update D j e) := by
    rw [tsum_eq_single (D j) fun e n => by rw [if_neg n.symm, zero_mul], if_pos rfl, one_mul, update_eq_self]
  refine (congrArg _ (funext e)).trans ((avg_tsum ..).trans (tsum_congr fun e => ?_))
  refine (mean_pi_apart (fun _ => P) j (fun b => if b = e then 1 else 0) (fun D => F (update D j e))
    fun y b => by rw [update_idem]).trans (congrArg (· * _) ?_)
  rw [mean, tsum_eq_single e fun b n => by rw [if_neg n, mul_zero], if_pos rfl, mul_one]
theorem val_le_kernel {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {h' : (x : Q) → τ' → PMF (R x × τ')}
    {fin' : α → τ' → ℝ≥0∞} (p : PMF E) (K : E → τ' → σ) (Inv : τ' → Prop)
    (last : ∀ a t, Inv t → avg p (fun D => fin a (K D t)) ≤ fin' a t) (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2)
    (step : ∀ x t F, Inv t → avg p (fun D => avg (h x (K D t)) F) ≤ avg (h' x t) fun r => avg p fun D => F (r.1, K D r.2))
    (q : Prog Q R α) : ∀ t, Inv t → avg p (fun D => val h fin q (K D t)) ≤ val h' fin' q t := by
  induction q with
  | ret a => intro t e; simp only [val_ret]; exact last a t e
  | draw q k ih => intro t e; simp only [val_draw]; rw [avg_swap]; exact avg_le_avg fun b _ => ih b t e
  | ask x k ih =>
    intro t e; simp only [val_ask]
    exact (step x t _ e).trans (avg_le_avg fun r hr => ih r.1 r.2 (keep x t e r hr))

/-! ## The draws of an attempt that was rejected ahead -/
abbrev Secret := GateKey × (Fin 16 → Out) × Option Held
def secret (G : Answers) : PMF Secret :=
  gateKeys.bind fun gk => values.bind fun o => (rejecting (pickOf (truth G) o)).map (gk, o, ·)
def filled (e : Secret) (d : Try) : Try := if d.written then d else { d with gk := e.1, values := e.2.1, held := e.2.2 }
def fillStage (e : Secret) : Stage Try → Stage Try | .fixed d => .fixed (filled e d) | a => a
def fill (D : Name → Secret) (t : Tries PlainBlock Try) : Tries PlainBlock Try :=
  { t with stage := fun τ => fillStage (D τ) (t.stage τ) }
def sooner (D : Name → Secret) (s : Late) : Board × (Bytes → Bool) :=
  ((fill D s.1.1, vis (s.1.2, s.2.2)), fun z => (s.1.2 z).isSome)
section
variable (D : Name → Secret) {t : Tries PlainBlock Try}
theorem fill_put (τ a) : fill D (t.put τ a) = (fill D t).put τ (fillStage (D τ) a) := by
  unfold fill Tries.put; congr 1; funext τ'
  by_cases e : τ' = τ
  · subst e; simp only [update_self]
  · simp only [update_of_ne e]
theorem fill_update (τ e a) : (fill (update D τ e) t).put τ a = (fill D t).put τ a := by
  unfold fill Tries.put; congr 1; funext τ'
  by_cases e : τ' = τ
  · subst e; simp only [update_self]
  · simp only [update_of_ne e]
theorem fill_stage {τ a} (h : t.stage τ = a) : (fill D t).stage τ = fillStage (D τ) a := congrArg (fillStage (D τ)) h
theorem fill_fixed (x d) : fill D (fixedAt t x d) = fixedAt (fill D t) x (filled (D x.τ) d) :=
  congrArg (fun u : Tries PlainBlock Try => { u with used := (x.no, x.k) :: t.used }) (fill_put D x.τ (.fixed d))
theorem fill_closed (τ μ p) : fill D (closedAt t τ μ p) = closedAt (fill D t) τ μ p :=
  congrArg (fun u : Tries PlainBlock Try => { u with freed := if p then μ :: t.freed else t.freed }) (fill_put D τ .over)
theorem fixed_update (x : Fix) (e d) : fixedAt (fill (update D x.τ e) t) x d = fixedAt (fill D t) x d :=
  congrArg (fun u : Tries PlainBlock Try => { u with used := (x.no, x.k) :: t.used }) (fill_update D x.τ e (.fixed d))
theorem fill_ready {x b} (h : Ready C x t b) : Ready C x (fill D t) b := ⟨h.1, fill_stage D h.2.1, h.2.2⟩
theorem fill_refused {u} (h : Refused C t u) : Refused C (fill D t) u := by
  rcases u with x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x
  · refine fun b r => h b ⟨r.1, ?_, r.2.2⟩
    have := r.2.1
    cases e : t.stage x.τ <;> rw [fill_stage D e] at this <;> first | rfl | cases this
  · intro d c; cases e : t.stage τ <;> rw [fill_stage D e] at c <;> first | exact h _ e | cases c
  · intro μ d c; cases e : t.stage τ <;> rw [fill_stage D e] at c <;> first | exact h _ _ e | cases c
  · intro μ d c; cases e : t.stage x.τ <;> rw [fill_stage D e] at c <;> first | exact h _ _ e | cases c
end

/-! ## Laws -/
variable (G G' : Answers) (k : Plain)
theorem pick_shaped {set : Cover} (h : Shaped set) (o) : pickOf (seen G set) o = pickOf (truth G) o := by
  have e : ballsOf (seen G set) o = ballsOf (truth G) o := funext fun j => by
    have : set (take 48 (o j)) = none := by_contra fun c => by have := h _ c; rw [length_take48] at this; omega
    rw [ballsOf, seen, this]; rfl
  rw [pickOf, pickOf, e]
theorem after_rejecting (P gk p r b j dev u) : after P gk p (fun c => outcome r false b j c dev u) =
    (unif (Vec 6 Fq)).bind fun w => (rejecting p).map (w, ·) := by
  unfold after rejecting
  cases p with
  | none => simp only [Option.elim, PMF.pure_map]; exact (PMF.bind_pure_comp _ _).symm
  | some c =>
    have z : modq (0 : Pair).1 = 0 := funext fun i => Int.cast_zero
    simp only [Option.elim, outcome, Bool.false_eq_true, if_false, PMF.bind_map, comp_def, shown, heldOf, Option.getD, z,
      PMF.map_comp, Option.isSome]
    exact PMF.bind_comm ..
theorem tells_look (d r) (s T : Cover) : fixed (look G T) ((forger C k).tells d r s) = fixed G ((marked C k).tells d r (vis (s, T))) := by
  show fixed _ (telling _ d r) = fixed _ (telling _ d r)
  unfold telling; dsimp only; split_ifs
  · rfl
  · refine (yields_pick (yields_seen _ s) _ _ _ _).trans (Eq.trans ?_ (yields_pick (yields_seen G _) _ _ _ _).symm)
    rw [seen_look]
    generalize pickOf _ _ = c
    cases c <;> rfl
theorem closes_look (M shut x d) (s : σ) (s' : β) :
    fixed G (unlocked C M shut x d s') = (fixed G' (unlocked C M shut x d s)).map fun r => (r.1, s') := by
  have c (p : PMF x.Symbols) (m) : fixed G (closing C x d (fun _ => (·, s') <$> sample p) m s') =
      (fixed G' (closing C x d (fun _ => (·, s) <$> sample p) m s)).map fun r => (r.1, s') := by
    unfold closing; cases d.held
    · exact (PMF.pure_map (fun r : (x.Symbols × Proof.Sign.Fine) × σ => (r.1, s')) (0, s)).symm
    · simp only [Option.elim]
      split_ifs <;> simp only [fixed_bind, fixed_map, fixed_sample, fixed_pure, PMF.map_bind, PMF.bind_map, PMF.map_comp,
        PMF.pure_bind, comp_def]
  unfold unlocked; split_ifs
  · exact (congrArg (PMF.bind _) (funext fun uk => c _ _)).trans (PMF.map_bind ..).symm
  · exact c _ _
theorem marks_put {y : Fin 16 → Bytes} (inj : Injective y) (s : Cover) (o) :
    (fun z => (s.put y o z).isSome) = stamp (fun z => (s z).isSome) y true := funext fun z => by
  unfold stamp; split_ifs with h
  · obtain ⟨j, rfl⟩ := h; rw [put_at inj]; rfl
  · rw [put_off h]
theorem marks_erase (y) (s : Cover) : (fun z => (erase s y z).isSome) = stamp (fun z => (s z).isSome) y false := funext fun z => by
  unfold stamp erase; split_ifs <;> rfl
theorem marked_fixes (x b set) : fixed G ((marked C k).fixes x b set) = (Rejection.coin most).bind fun d =>
    (fixed G ((shooting C (outcome k.2 d) k.1).fixes x b set)).map fun r => (r.1, { r.2 with written := d }) :=
  congrArg (PMF.bind _) (funext fun _ => fixed_map ..)
end Graupel.Flat.Signer.End
