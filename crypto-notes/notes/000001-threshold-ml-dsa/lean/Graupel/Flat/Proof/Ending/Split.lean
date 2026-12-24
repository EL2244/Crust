import Graupel.Flat.Proof.Ending.Parts
import Graupel.Proof.Lem.Rejection
/-! # Flat Graupel: the verdict as two coins -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover values Yields Valid yields_digest yields_verify pick_ok)
open Graupel.Proof.Hops.Core (muOf length_muOf pure_le)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Rejection (valueDistribution acceptRate)
open Graupel.LastMessage (most)
open Graupel.LastMessage.End (coin_split tilt_le val_proj pure_decide point)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {Q : Type} {R : Q → Type} (C : Caps)

theorem rate (l) : 0 ≤ acceptRate l ∧ acceptRate l ≤ 0.5675 :=
  ⟨le_trans (by norm_num) (Lem.Rejection.claim.1 l).1, (Lem.Rejection.claim.1 l).2⟩
theorem simulated_split {r : Fin 128 → ℝ} (hr : ∀ i, |r i| ≤ 64) (b k dev u) {c} (hc : GoodChallenge c) :
    Rejection.simulated valueDistribution acceptRate r b k c dev u = (Rejection.coin most).bind fun d => outcome r d b k c dev u := by
  have e (d : Bool) : outcome r d b k c dev u = valueDistribution.bind fun l => (if d then
      Rejection.coin (acceptRate l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * r i) / most) else .pure false).bind
        fun acc => Rejection.outcome l acc dev (scaledNonce (nonce b k) - u) := by
    cases d
    · simp only [outcome, Bool.false_eq_true, if_false, PMF.pure_bind, Rejection.outcome]; rfl
    · rfl
  simp only [e]
  rw [PMF.bind_comm, Rejection.simulated, Rejection.flag, PMF.bind_bind]
  refine congrArg _ (funext fun l => ?_)
  have s := coin_split (mul_nonneg (rate l).1 (Real.exp_pos _).le) (tilt_le hc hr (rate l).2)
  rw [PMF.bind_map, ← PMF.bind_bind]
  exact congrArg (PMF.bind · _) s
theorem after_split (P : Given) (gk v o) {shot : Challenge → PMF Rejection.Outcome} {shots : Bool → Challenge → PMF Rejection.Outcome}
    (h : ∀ c, GoodChallenge c → shot c = (Rejection.coin most).bind fun d => shots d c) :
    after P gk (pickOf v o) shot = (Rejection.coin most).bind fun d => after P gk (pickOf v o) (shots d) := by
  unfold after pickOf
  cases e : firstGood (Proof.Sign.ballsOf v o) with
  | none => exact (PMF.bind_const ..).symm
  | some j => simp only [Option.elim, Option.map]; rw [h _ (pick_ok e), PMF.bind_bind]

/-! ## The state with the coins struck out -/
def clear (d : Try) : Try := { d with written := true }
def cleared : Stage Try → Stage Try
  | .new => .new | .fixed d => .fixed (clear d) | .opened μ d => .opened μ (clear d) | .told μ d => .told μ (clear d)
  | .over => .over
def unmark (t : Tries PlainBlock Try) : Tries PlainBlock Try := { t with stage := fun τ => cleared (t.stage τ) }
theorem unmark_put (t : Tries PlainBlock Try) (τ a) : unmark (t.put τ a) = (unmark t).put τ (cleared a) := by
  unfold unmark Tries.put
  congr 1; funext τ'
  exact apply_update (fun _ => cleared) t.stage τ a τ'
theorem telling_clear (P : Given) (hash : Bytes → Prog Q R Out) (d r) : telling (blind P hash) (clear d) r =
    Option.map (Prod.map id clear) <$> telling (blind P hash) d r := by
  unfold telling
  by_cases h : r.Names d.gk
  · rw [if_pos h, if_pos (show r.Names (clear d).gk from h)]
    show pure (d.held.map _) = pure (Option.map _ (d.held.map _))
    rw [Option.map_map]; rfl
  · rw [if_neg h, if_neg (show ¬ r.Names (clear d).gk from h), blind, blind, _root_.map_bind]
    exact congrArg _ (funext fun c => by cases c <;> rfl)
variable (G : Answers) {k : Plain}
theorem fixes_split (fine : Fine k) (x b set) : fixed G ((simple C k).fixes x b set) =
    (fixed G ((marked C k).fixes x b set)).map fun r => (r.1, clear r.2) := by
  have e : fixed G ((marked C k).fixes x b set) = (Rejection.coin most).bind fun d =>
      (fixed G ((shooting C (outcome k.2 d) k.1).fixes x b set)).map fun r => (r.1, { r.2 with written := d }) :=
    congrArg _ (funext fun d => fixed_map ..)
  rw [e, simple, fixed_fixes]
  simp only [fixed_fixes, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm (Rejection.coin most)]
  refine congrArg _ (funext fun gk => ?_)
  rw [PMF.bind_comm (Rejection.coin most)]
  refine congrArg _ (funext fun o => ?_)
  rw [after_split k.1 gk _ o fun c hc => simulated_split fine.2.2 b x.k x.dev (x.shift k.1 gk) hc, PMF.map_bind]
  rfl
theorem serve_split (fine : Fine k) (x) (s : Board) : answers C G k (simple C k) x (unmark s.1, s.2) =
    (answers C G k (marked C k) x s).map fun r => (r.1, unmark r.2.1, r.2.2) := by
  obtain ⟨t, s⟩ := s
  unfold answers
  cases view C t x with
  | ora z => rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; rfl
  | more x =>
    rw [serve_more, serve_more, fixed_map, fixed_map, PMF.map_comp]
    exact congrArg₂ _ (funext fun r => by cases r <;> rfl) rfl
  | fix x b h =>
    have h' : Ready C x (unmark t) b := ⟨h.1, congrArg cleared h.2.1, h.2.2⟩
    rw [serve_fix _ _ _ _ h, serve_fix _ _ _ _ h', fixed_map, fixed_map, fixes_split C G fine, PMF.map_comp, PMF.map_comp]
    refine congrArg₂ _ (funext fun r => ?_) rfl
    exact congrArg (fun u : Tries PlainBlock Try => (some r.1, { u with used := (x.no, x.k) :: t.used }, s))
      (unmark_put t x.τ (.fixed r.2)).symm
  | opens τ msg W d h =>
    rw [serve_opens _ _ _ _ h, serve_opens (t := unmark t) _ _ _ _ (congrArg cleared h),
      yields_digest (hash := (simple C k).hash s) (yields_seen G s), yields_digest (hash := (marked C k).hash s) (yields_seen G s)]
    refine Eq.trans ?_ (PMF.pure_map ..).symm
    exact congrArg (fun u => PMF.pure (some d.gk, u, _)) (unmark_put t τ (.opened _ { d with μ := _, W := W })).symm
  | tell τ r μ d h f =>
    rw [serve_tell _ _ _ _ h f, serve_tell (t := unmark t) _ _ _ _ (congrArg cleared h) f,
      show (simple C k).tells (clear d) r s = _ from telling_clear k.1 (read call s) d r, Functor.map_map, fixed_map, fixed_map,
      PMF.map_comp]
    refine congrArg₂ _ (funext fun y => ?_) rfl
    simp only [comp, unmark_put]
    cases y <;> rfl
  | close x μ d h =>
    rw [serve_close _ _ _ _ h, serve_close (t := unmark t) _ _ _ _ (congrArg cleared h), fixed_map, fixed_map, PMF.map_comp]
    refine congrArg₂ _ (funext fun r => ?_) rfl
    exact congrArg (fun u : Tries PlainBlock Try => (some r.1,
      ({ u with freed := if Released x d then μ :: t.freed else t.freed } : Tries PlainBlock Try), r.2)) (unmark_put t x.τ .over).symm
  | refused u h =>
    have h' : Refused C (unmark t) u := by
      rcases u with x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x
      · refine fun b e => h b ⟨e.1, ?_, e.2.2⟩
        have := e.2.1; unfold unmark at this; dsimp only at this
        cases a : t.stage x.τ <;> rw [a] at this <;> first | rfl | cases this
      · intro d e; unfold unmark at e; dsimp only at e
        cases a : t.stage τ <;> rw [a] at e <;> first | exact h _ a | cases e
      · intro μ d e; unfold unmark at e; dsimp only at e
        cases a : t.stage τ <;> rw [a] at e <;> first | exact h _ _ a | cases e
      · intro μ d e; unfold unmark at e; dsimp only at e
        cases a : t.stage x.τ <;> rw [a] at e <;> first | exact h _ _ a | cases e
    rw [serve_refused _ _ _ _ h, serve_refused _ _ _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
theorem split : Split := fun C G k p fine => by
  refine (val_proj (h := answers C G k (simple C k)) (fun s : Board => (unmark s.1, s.2)) (serve_split C G fine) _ p outset).trans_le
    (avg_le_avg fun r _ => ?_)
  obtain ⟨_ | f, s⟩ := r
  · exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  have y := ((yields_verify (yields_seen (δ := Bool) G s.2) k.1.pk f.1 f.2).bind
    ((yields_digest (yields_seen G s.2) k.1.pk f.1).bind (f := fun μ => pure (decide (Valid (seen G s.2) k.1.pk f ∧ μ ∉ s.1.freed)))
      (.pure _)) (f := fun ok => digest (read call s.2) k.1.pk f.1 >>= fun μ => pure (decide (ok ∧ μ ∉ s.1.freed)))).fixed
  refine (congrArg (· true) y).trans_le ?_
  rw [anywhere, event, ← pure_decide]
  refine pure_le fun ok => decide_eq_true ?_
  obtain ⟨a, b⟩ := of_decide_eq_true ok
  exact ⟨f, rfl, a, List.not_mem_nil, fun c => b (by rwa [point, List.take_left' (length_muOf ..)] at c)⟩
end Graupel.Flat.Signer.End
