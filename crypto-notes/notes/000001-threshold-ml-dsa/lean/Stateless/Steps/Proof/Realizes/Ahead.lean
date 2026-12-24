import Stateless.Steps.Proof.Realizes.Claims
import Stateless.Steps.Proof.Realizes.Cells.Touch
/-! # Coins drawn along with their hashes

A run under `ahead` is a run under `std` with some more calls of the oracles, whose answers are dropped. -/
noncomputable section
namespace Stateless.Steps.Ops.Cells
open Classical Function Common
open scoped ENNReal
variable {P : Setup} {Q σ G τ α Memo : Type} {R : Q → Type}

/-- All operations as programs: those of the first kind by `c`, and the others as draws from `e`. -/
def joint (c : (x : Core P) → G → Prog Q R (Core.Reply P x × G)) (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) :
    (x : Op P Memo) → G × τ → Prog Q R (Op.Reply P x × (G × τ))
  | .inl x, u => (fun r => (r.1, (r.2, u.2))) <$> c x u.1
  | .inr x, u => (fun r => (r.1, (u.1, r.2))) <$> sample (e x u.2)
/-- A run in a world is a run of one program under the host below. -/
theorem mean_world (h : (x : Q) → σ → PMF (R x × σ)) (c : (x : Core P) → G → Prog Q R (Core.Reply P x × G))
    (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) (g : G) (s : σ) (t : τ)
    (φ : α × ((G × σ) × τ) → ℝ≥0∞) : mean (lawWith (world (under h c) e) p ((g, s), t)) φ =
      mean (lawWith h (p.serve (joint c e) (g, t)) s) fun r => φ (r.1.1, ((r.1.2.1, r.2), r.1.2.2)) := by
  induction p using Prog.induction_do generalizing g s t with
  | hp a => simp only [serve_pure, mean_lawWith_pure]
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
  | hc x f ih =>
    rw [serve_seq, serve_call, mean_lawWith_call_seq, mean_lawWith_seq]
    rcases x with x | x
    · simp only [world, joint, under, mean_map, mean_lawWith_map, ih]
    · simp only [world, joint, mean_map, mean_lawWith_map, mean_lawWith_sample, ih]
theorem mean_world' (h : (x : Q) → σ → PMF (R x × σ)) (c : (x : Core P) → Prog Q R (Core.Reply P x))
    (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) (s : σ) (t : τ) (φ : α × (σ × τ) → ℝ≥0∞) :
    mean (lawWith (world (fun x s => lawWith h (c x) s) e) p (s, t)) φ =
      mean (lawWith h (p.serve (joint (fun x (u : Unit) => (·, u) <$> c x) e) ((), t)) s) fun r => φ (r.1.1, (r.2, r.1.2.2)) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => simp only [serve_pure, mean_lawWith_pure]
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
  | hc x f ih =>
    rw [serve_seq, serve_call, mean_lawWith_call_seq, mean_lawWith_seq]
    rcases x with x | x
    · simp only [world, joint, mean_map, mean_lawWith_map, ih]
    · simp only [world, joint, mean_map, mean_lawWith_map, mean_lawWith_sample, ih]

section Skips
variable {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Prop} (c : Commutes h o)
  {ro ro' : (x : Call P) → Prog Q R (Call.Reply P x)} (a : ∀ x, Skip h o (ro x) (ro' x))
  (d : (x : Draw P) → Prog Q R (Draw.Reply P x))
include c a
theorem skip_weights (VP h₀) : Skip h o (weightsAt (bare ro d) VP h₀) (weightsAt (bare ro' d) VP h₀) :=
  (a _).bind c fun _ => .refl _
theorem skip_chain (salt VP lv) : Skip h o (chain (bare ro d) salt VP lv) (chain (bare ro' d) salt VP lv) :=
  (a _).bind c fun _ => (skip_weights c a d _ _).bind c fun _ =>
    (Skip.foldlM c (fun _ _ => (a _).bind c fun _ => (a _).bind c fun _ => .refl _) _ _).bind c fun _ => .refl _
theorem skip_prove (k₁ k₂ salt VP T₁ T₂) :
    Skip h o (prove (bare ro d) k₁ k₂ salt VP T₁ T₂) (prove (bare ro' d) k₁ k₂ salt VP T₁ T₂) :=
  (Skip.refl _).bind c fun _ => (Skip.refl _).bind c fun _ => (skip_chain c a d _ _ _).bind c fun _ => .refl _
theorem skip_two (k₂ salt VP ms T) :
    Skip h o (verifyTwo (bare ro d) k₂ salt VP ms T) (verifyTwo (bare ro' d) k₂ salt VP ms T) :=
  (Skip.refl _).bind c fun _ => (skip_chain c a d _ _ _).bind c fun _ => .refl _
theorem skip_run : ∀ x : Core P, Skip h o (x.run ro d) (x.run ro' d)
  | .ro x => a x
  | .stream .. | .issue .. | .check .. | .seal .. | .unseal .. | .etaMac .. | .etaCheck .. => .refl _
  | .proveD .. => (Skip.refl _).bind c fun _ => skip_prove c a d _ _ _ _ _ _
  | .proveE .. => (Skip.refl _).bind c fun _ => (a _).bind c fun _ => (skip_prove c a d _ _ _ _ _ _).map c _
  | .first .. => (Skip.refl _).bind c fun _ => (skip_weights c a d _ _).bind c fun _ => .refl _
  | .secondD .. => (Skip.refl _).bind c fun _ => skip_two c a d _ _ _ _ _
  | .secondE .. => (Skip.refl _).bind c fun _ => (a _).bind c fun _ => (skip_two c a d _ _ _ _ _).map c _
end Skips

theorem skip_along (x : Call P) : Skip (ro (Plain.law P)) (fun _ => True) (along plainRo x) (plainRo x) := by
  have c := ro_commutes (Plain.law P)
  have e {β : Type} (y : Call P) (v : β) :
      Skip (ro (Plain.law P)) (fun _ => True) (plainRo y >>= fun _ => pure v) (pure v) := Skip.touch c trivial _
  cases x with
  | start s VP => conv => enter [4]; rw [← bind_pure (plainRo _)]
                  exact (Skip.refl _).bind c fun _ => e _ _
  | chain s h m => conv => enter [4]; rw [← bind_pure (plainRo _)]
                   exact (Skip.refl _).bind c fun _ => e _ _
  | _ => exact .refl _

theorem _root_.Stateless.Steps.Ops.ahead_eq : Ahead := fun P J held _ _ _ e p t φ => by
  have c := ro_commutes (Plain.law P)
  refine (mean_world' _ (fun x => x.run plainRo (plainDraw J held)) e p _ t _).trans
    (Eq.trans ?_ (mean_world' _ (fun x => x.run (along plainRo) (plainDraw J held)) e p _ t _).symm)
  refine (Skip.serve c (fun x u => ?_) p _ _ (fun a => Even.const (φ (a.1, a.2.2))) _).symm
  rcases x with x | x
  · exact ((skip_run c skip_along _ x).map c _).map c _
  · exact .refl _
end Stateless.Steps.Ops.Cells
