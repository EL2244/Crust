import Gyre.Engine.Proof.Served
import Common.Tools.Mean
/-! # Draws made ahead against draws made at the call -/
noncomputable section
namespace Gyre.Engine
open Common Classical Function
variable {X Y D B α β : Type}

/-- The distribution of a program with no calls. -/
abbrev run (c : Prog Empty (fun _ => Unit) α) : PMF α := Env.closed.law c
theorem run_eq (c : Prog Empty (fun _ => Unit) α) : run c = fixed (fun _ => ()) c := Env.law_fixed _ c
theorem run_bind (c : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    run (c >>= f) = (run c).bind fun a => run (f a) := by
  simp only [run_eq]
  induction c with
  | ret a => exact (PMF.pure_bind a fun a => fixed (fun _ => ()) (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x => exact x.elim
theorem run_pure (a : α) : run (pure a) = .pure a := Env.law_pure _ a
theorem run_map (f : α → β) (c : Prog Empty (fun _ => Unit) α) : run (f <$> c) = (run c).map f := Env.law_map _ f c
theorem run_sample (l : PMF α) : run (sample l) = l := Env.law_sample _ l

variable (out : X → D → Y) (tag : X → B)
/-- Call number `j` reads the draw `δ j`. -/
def ahead (δ : ℕ → D) (x : X) (l : ℕ × List B) : Prog Empty (fun _ => Unit) (Y × ℕ × List B) :=
  pure (out x (δ l.1), l.1 + 1, tag x :: l.2)
/-- Each call draws. -/
def atCall (u : PMF D) (x : X) (l : List B) : Prog Empty (fun _ => Unit) (Y × List B) :=
  (fun d => (out x d, tag x :: l)) <$> sample u
theorem ahead_congr (c : Prog X (fun _ => Y) α) {δ δ' : ℕ → D} {j : ℕ} (l) (h : ∀ i, j ≤ i → δ i = δ' i) :
    c.serve (ahead out tag δ) (j, l) = c.serve (ahead out tag δ') (j, l) := by
  induction c generalizing j l with
  | ret a => rfl
  | draw u k ih => exact congrArg (Prog.draw u) (funext fun b => ih b l h)
  | ask x k ih =>
    show (k (out x (δ j))).serve _ (j + 1, tag x :: l) = (k (out x (δ' j))).serve _ (j + 1, tag x :: l)
    rw [h j le_rfl]; exact ih _ _ fun i hi => h i (by omega)
def padded {N : ℕ} (d₀ : D) (δ : Fin N → D) (j : ℕ) : D := if h : j < N then δ ⟨j, h⟩ else d₀
theorem ahead_law [Fintype D] [Nonempty D] {N : ℕ} (d₀ : D) (c : Prog X (fun _ => Y) α) {n j : ℕ} (l)
    (hc : c.Calls (fun _ => true) n) (hj : j + n ≤ N) :
    ((unif (Fin N → D)).bind fun δ => run ((fun y => (y.1, y.2.2)) <$> c.serve (ahead out tag (padded d₀ δ)) (j, l))) =
      run (c.serve (atCall out tag (unif D)) l) := by
  induction c using Prog.induction_do generalizing n j l with
  | hp a => simp only [serve_pure, map_pure, run_pure, PMF.bind_const]
  | hs γ u k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind, run_bind, run_sample]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b l (hc b) hj)
  | hc x k ih =>
    have h1 : 1 ≤ n := hc.1
    have hN : j < N := by omega
    simp only [serve_seq, serve_call, ahead, atCall, pure_bind, bind_map_left, run_bind, run_sample]
    refine ext_mean fun φ => ?_
    rw [mean_bind, unif_pi, mean_each_update _ ⟨j, hN⟩, mean_bind]
    refine congrArg _ (funext fun d => ?_)
    rw [← ih (out x d) (tag x :: l) (hc.2 _) (j := j + 1) (by show j + 1 + (n - 1) ≤ N; omega), mean_bind, unif_pi]
    refine congrArg _ (funext fun δ => ?_)
    have e : padded d₀ (update δ ⟨j, hN⟩ d) j = d := by simp [padded, hN]
    rw [e, ahead_congr out tag _ _ (δ' := padded d₀ δ) fun i hi => ?_]
    unfold padded
    split
    · exact update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) ..
    · rfl
end Gyre.Engine
