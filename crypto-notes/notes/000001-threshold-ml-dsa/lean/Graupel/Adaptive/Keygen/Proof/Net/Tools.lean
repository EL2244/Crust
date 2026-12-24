import Graupel.Adaptive.Keygen.Proof.Net.Transport.Tools
import Graupel.Adaptive.Keygen.Proof.Plays.Plan
import Graupel.Keygen.Whole.Proof.Start.Tables
import Moulin.Proof.Engine.Bridge
/-! # Key generation on the lattice engine under adaptive corruption: laws of runs and of tables -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Setup Got Sent PartyProg)
open scoped ENNReal

/-! ## Calls whose answers nobody reads -/
section
variable {Z Q α β σ : Type} {V : Z → Type} {R : Q → Type} (ν : (z : Z) → PMF (V z))
theorem mean_unread (q : Prog Z V Unit) (p : Prog Z V α) (t : Tab V) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν) (q >>= fun _ => p) t) (fun r => φ r.1) = mean (lawWith (ro ν) p t) fun r => φ r.1 := by
  induction q generalizing t with
  | ret a => rfl
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b t)).trans (mean_const ..))
  | ask z k ih =>
    refine (mean_bind ..).trans ((congrArg _ (funext fun r : V z × Tab V => ih r.1 r.2)).trans ?_)
    rcases e : t z with _ | v
    · rw [ro_none ν e, mean_map]; exact (ro_early ν z p t e (φ := fun r => φ r.1) fun _ _ _ => rfl).symm
    · rw [ro_some ν e, mean_pure]
/-- A host may make further calls after each answer. -/
theorem mean_touch (k : (x : Q) → σ → Prog Z V (R x × σ)) (more : (x : Q) → σ → σ → Prog Z V Unit) (p : Prog Q R α)
    (f : α × σ → Prog Z V β) (s : σ) (t : Tab V) (φ : β → ℝ≥0∞) :
    mean (lawWith (ro ν) (p.serve k s >>= f) t) (fun r => φ r.1) =
      mean (lawWith (ro ν) (p.serve (fun x s => k x s >>= fun r => more x s r.2 >>= fun _ => pure r) s >>= f) t) fun r => φ r.1 := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => rfl
  | hs γ l g ih => simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, mean_lawWith_sample_seq, ih]
  | hc x g ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc, pure_bind]
    rw [mean_lawWith_seq, mean_lawWith_seq]
    exact congrArg _ (funext fun r => (ih ..).trans (mean_unread ..).symm)
/-- The same for a verdict f that counts on the last states of P alone. -/
theorem mean_touched (k : (x : Q) → σ → Prog Z V (R x × σ)) (more : σ → Prog Z V Unit) (p : Prog Q R α) (f : α → σ → Prog Z V Prop)
    (P : σ → Prop) (s : σ) (t : Tab V) :
    (mean (lawWith (ro ν) (p.serve k s) t) fun r => ind (P r.1.2) * mean (lawWith (ro ν) (f r.1.1 r.1.2) r.2) fun y => ind y.1) =
      mean (lawWith (under (ro ν) fun x s => k x s >>= fun r => more r.2 >>= fun _ => pure r) p (s, t)) fun r =>
        ind (P r.2.1) * mean (lawWith (ro ν) (f r.1 r.2.1) r.2.2) fun y => ind y.1 := by
  have := mean_touch ν k (fun _ _ => more) p (fun r => (P r.2 ∧ ·) <$> f r.1 r.2) s t ind
  simpa only [mean_lawWith_seq _ _ (p.serve ..), mean_lawWith_map, ind_and, mean_mul, mean_lawWith_serve] using this
/-- A layer with a first draw, under a second host. -/
theorem mean_layered {Q' Q'' γ δ υ τ : Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : (x : Q'') → τ → PMF (R'' x × τ))
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (k' : (x : Q') → υ → Prog Q'' R'' (R' x × υ)) (μ : PMF γ) (p : Prog Q R α) (s : γ → σ)
    (f : α × σ → β) (l : β × υ → Prog Q'' R'' δ) (u : υ) (t : τ) (ψ) :
    mean (lawWith g ((sample μ >>= fun a => p.serve k (s a) >>= fun r => pure (f r)).serve k' u >>= l) t) ψ = mean μ fun a =>
      mean (lawWith (under (under g k') k) p (s a, u, t)) fun r => mean (lawWith g (l (f (r.1, r.2.1), r.2.2.1)) r.2.2.2) ψ := by
  simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, mean_lawWith_sample_seq, serve_pure, pure_bind]
  simp only [mean_lawWith_seq, mean_lawWith_serve]
end

/-! ## A run up to its next message -/
section
variable {G : Setup} {α β : Type}
theorem listing_law (p : Coin.P α) (c : List ℕ) : (listing p c).map Prod.fst = Shared.Circuit.Stock.lawH 0 p := by
  induction p generalizing c with
  | ret a => exact PMF.pure_map ..
  | coin n k ih => exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun i => ih i _))
  | ask x k ih => exact ih 0 c
theorem advance_law (p : PartyProg G α) (c : List ℕ) : (advance p c).map Prod.fst = ahead p := by
  induction p generalizing c with
  | ret a => exact PMF.pure_map ..
  | coin n k ih => exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun i => ih i _))
  | ask x k ih =>
    cases x with
    | draw l =>
      refine (PMF.map_bind ..).trans ((congrArg (PMF.bind _) (funext fun z : ℤ × List ℕ => ih z.1 z.2)).trans ?_)
      exact (PMF.bind_map _ Prod.fst fun z => ahead (k z)).symm.trans (congrArg (PMF.bind · _) (listing_law ..))
    | send m => exact PMF.pure_map ..
variable {F : Moulin.Engine.Face G} {γ τ : Type} (K : Moulin.Engine.After F γ) (g : (z : K.Z) → τ → PMF (K.V z × τ))
/-- In the static game a party's steps read neither the later game nor its oracles. -/
theorem around_advance (p : PartyProg G α) (f : Next G α → Moulin.Engine.Mid F β) (u : K.σ) (t : τ) :
    lawWith g ((ofCoins (Moulin.Engine.advance (F := F) false p >>= f)).serve K.around u) t =
      (ahead p).bind fun a => lawWith g ((ofCoins (f a)).serve K.around u) t := by
  induction p with
  | ret a => exact (PMF.pure_bind (Sum.inl a) fun a => lawWith g ((ofCoins (f a)).serve K.around u) t).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
    | send m => exact (PMF.pure_bind (Sum.inr (m, k)) fun a => lawWith g ((ofCoins (f a)).serve K.around u) t).symm
end
end Graupel.Adaptive.Keygen.Net
