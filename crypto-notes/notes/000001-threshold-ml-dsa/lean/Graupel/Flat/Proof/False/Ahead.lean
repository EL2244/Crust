import Graupel.Flat.Proof.False.Base
import Graupel.Proof.Layer.Prim.Law
/-! # Flat Graupel: a draw of the opening moves to the call fix -/
open Common.Hop
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Yields yields_digest)
open Graupel.Proof.Hops.Core (avg_bind')
open Graupel.Proof.Hops.Tool.Hyb (avg_comm avg_update)
open scoped ENNReal
variable {Q Z α β γ ρ δ σ τ Ω : Type} {R : Q → Type} {V : Z → Type}

theorem val_fill {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (ν : PMF Ω) (fill : Ω → σ → τ) (last : ∀ a s ω, fin a s = fin' a (fill ω s))
    (step : ∀ x s F, avg (h x s) (fun r => avg ν fun ω => F (r.1, fill ω r.2)) = avg ν fun ω => avg (h' x (fill ω s)) F)
    (p : Prog Q R α) : ∀ s, val h fin p s = avg ν fun ω => val h' fin' p (fill ω s) := by
  induction p with
  | ret a => exact fun s => by simp only [val_ret, ← last, avg_const]
  | draw q k ih => exact fun s => by simp only [val_draw, ih]; exact avg_comm ..
  | ask x k ih => exact fun s => by simp only [val_ask, ih]; exact step x s fun r => val h' fin' (k r.1) r.2

theorem avg_map' (p : PMF β) (f : β → α) (φ : α → ℝ≥0∞) : avg (p.map f) φ = avg p fun b => φ (f b) :=
  Proof.Hops.Core.avg_map ..
variable (z : Ω) (c : Code V V β γ ρ δ σ)
  (op : Ω → δ → Bytes → Rounded → σ → Prog Z V (GateKey × δ × σ))
/-- The code c, where fix draws the value that the opening op reads. -/
def ahead [Fintype Ω] [Nonempty Ω] : Code V V β γ ρ (δ × Ω) σ where
  ora := c.ora
  hash := c.hash
  more := c.more
  fixes x b s := sample (unif Ω) >>= fun o => (fun r => (r.1, r.2, o)) <$> c.fixes x b s
  opens d μ W s := (fun r => (r.1, (r.2.1, z), r.2.2)) <$> op d.2 d.1 μ W s
  tells d r s := Option.map (fun y => (y.1, y.2, z)) <$> c.tells d.1 r s
  closes x d s := c.closes x d.1 s
  frees x d := c.frees x d.1
def filled (o : Ω) : Stage δ → Stage (δ × Ω)
  | .new => .new
  | .fixed d => .fixed (d, o)
  | .opened μ d => .opened μ (d, z)
  | .told μ d => .told μ (d, z)
  | .over => .over
def fill (T : Name → Ω) (t : Tries β δ) : Tries β (δ × Ω) := ⟨t.blocks, t.used, fun τ => filled z (T τ) (t.stage τ), t.freed⟩
theorem filled_both (o : Ω) (a : Stage δ) :
    Both (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) a (filled z o a) := by
  cases a <;> constructor <;> trivial
theorem fill_put (T : Name → Ω) (t : Tries β δ) (τ a) : (fill z T t).put τ (filled z (T τ) a) = fill z T (t.put τ a) := by
  refine congrArg (Tries.mk _ _ · _) (funext fun τ' => ?_)
  by_cases e : τ' = τ
  · subst e; simp [Tries.put]
  · simp [Tries.put, fill, update_of_ne e]
theorem put_update (T : Name → Ω) (t : Tries β δ) (τ o a) : (fill z (update T τ o) t).put τ a = (fill z T t).put τ a := by
  refine congrArg (Tries.mk _ _ · _) (funext fun τ' => ?_)
  by_cases e : τ' = τ
  · subst e; simp
  · simp [fill, update_of_ne e]
variable [Fintype Ω] [Nonempty Ω]
/-- One uniform value for each name. -/
def tables : PMF (Name → Ω) := unif _
theorem avg_tables (τ : Name) (φ : (Name → Ω) → ℝ≥0∞) :
    avg (unif Ω) (fun o => avg tables fun T => φ (update T τ o)) = avg tables φ := avg_update τ φ
attribute [irreducible] tables
variable (C : Caps) (pk : PK) (g : (x : Z) → V x) {v : σ → Bytes → Out}
  (hash : ∀ {ε : Type} s y, Yields (fixed g : Prog Z V ε → _) (c.hash s y) (v s y))
  (opens : ∀ d μ W s, c.opens d μ W s = sample (unif Ω) >>= fun o => op o d μ W s)
include hash opens in
theorem fill_step (x) (s : Tries β δ × σ) (F) :
    avg (fixed g (c.serve C pk x s)) (fun r => avg tables fun T => F (r.1, fill z T r.2.1, r.2.2)) =
      avg tables fun T => avg (fixed g ((ahead z c op).serve C pk x (fill z T s.1, s.2))) F := by
  obtain ⟨t, s⟩ := s
  rcases x with y | y | u
  · simp only [serve_ora, fixed_map, avg_map']; exact avg_comm ..
  · simp only [serve_more, fixed_map, avg_map']
    refine (avg_comm ..).trans (congrArg _ (funext fun T => congrArg _ (funext fun r => ?_)))
    cases r <;> rfl
  rcases use_cases C t u with no | ⟨x, b, rfl, r⟩ | ⟨τ, m, W, d, rfl, e⟩ | ⟨τ, r, μ, d, rfl, f, e⟩ | ⟨x, μ, d, rfl, e⟩
  · have no' (T) : Refused C (fill z T t) u := no.across (t := t) (t' := fill z T t) rfl rfl fun τ => filled_both z (T τ) (t.stage τ)
    simp only [serve_refused _ _ _ _ no, serve_refused _ _ _ _ (no' _), fixed_pure, avg_pure]
  · have r' (T) : Ready C x (fill z T t) b := ⟨r.1, congrArg (filled z _) r.2.1, r.2.2⟩
    simp only [serve_fix _ _ _ _ r, serve_fix _ _ _ _ (r' _), fixed_map, avg_map']
    refine (avg_comm ..).trans ((avg_tables x.τ _).symm.trans ((avg_comm ..).trans (congrArg _ (funext fun T => ?_))))
    refine Eq.trans (congrArg _ (funext fun o => ?_)) (avg_bind' ..).symm
    refine Eq.trans (congrArg _ (funext fun y => ?_)) ((congrArg (avg · _) (fixed_map ..)).trans (avg_map' ..)).symm
    have := (fill_put z (update T x.τ o) t x.τ (.fixed y.2)).symm.trans (put_update ..)
    rw [update_self] at this
    exact congrArg (fun t' : Tries β (δ × Ω) => F (some y.1, { t' with used := (x.no, x.k) :: t.used }, s)) this
  · have e' (T) : (fill z T t).stage τ = .fixed (d, T τ) := congrArg (filled z _) e
    simp only [serve_opens _ _ _ _ e, serve_opens _ _ _ _ (e' _)]
    refine (congrArg (avg · _) (yields_digest (hash s) _ _ _)).trans (Eq.trans ?_
      (congrArg _ (funext fun T => congrArg (avg · F) (yields_digest (hash s) _ _ _))).symm)
    refine Eq.trans ?_ (avg_tables τ _)
    simp only [fixed_map, avg_map', opens, ahead, update_self, put_update]
    refine (avg_bind' ..).trans (congrArg _ (funext fun o => (avg_comm ..).trans ?_))
    exact congrArg _ (funext fun T => congrArg _ (funext fun y => by rw [← fill_put]; rfl))
  · have e' (T) : (fill z T t).stage τ = .opened μ (d, z) := congrArg (filled z _) e
    simp only [serve_tell _ _ _ _ e f, serve_tell _ _ _ _ (e' _) f, ahead, fixed_map, avg_map']
    refine (avg_comm ..).trans (congrArg _ (funext fun T => congrArg _ (funext fun y => ?_)))
    cases y <;> (unfold toldAt; rw [← fill_put]; rfl)
  · have e' (T) : (fill z T t).stage x.τ = .told μ (d, z) := congrArg (filled z _) e
    simp only [serve_close _ _ _ _ e, serve_close _ _ _ _ (e' _), fixed_map, avg_map']
    refine (avg_comm ..).trans (congrArg _ (funext fun T => congrArg _ (funext fun y => ?_)))
    exact congrArg (fun t' : Tries β (δ × Ω) => F (some y.1,
      { t' with freed := if c.frees x d then μ :: t.freed else t.freed }, y.2)) (fill_put z T t x.τ .over).symm
include hash opens in
theorem run_ahead (p s) : fixed g (run c C pk p s) true = fixed g (run (ahead z c op) C pk p s) true := by
  rw [run, run, fixed_run, fixed_run]
  refine (val_fill (h' := fun x s => fixed g ((ahead z c op).serve C pk x s))
    (fin' := fun a s => fixed g ((ahead z c op).forges pk a s) true) tables (fun T s => (fill z T s.1, s.2))
    (fun _ _ _ => rfl) (fill_step z c op C pk g hash opens) _ _).trans ?_
  have e (T : Name → Ω) : fill z T (Tries.start : Tries β δ) = .start := rfl
  simp only [e, avg_const]
end Graupel.Flat.Signer.Swap
