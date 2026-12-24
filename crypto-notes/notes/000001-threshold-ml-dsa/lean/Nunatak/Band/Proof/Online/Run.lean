import Nunatak.Band.Statement
import Gyre.Online.Proof.Top
/-! # Runs whose attempts are named by values of any type

The recursion of `Gyre.Online` over a forger's run reads attempts named by a vector. Here an attempt is named by a value of any type `D`,
and the lemmas that change the answer to one attempt are carried over unchanged. -/
noncomputable section
namespace Nunatak.Band.Chain
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (Closed law_ret law_draw law_bind' tsum_mean wins valid)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- What a forger is, once it has its key, for attempts named by values of `D` that show values of `Sh`. -/
abbrev RunD (D Sh : Type) := Prog (Empty ⊕ D × Bytes) (Two (fun _ : Empty => Unit) fun _ => Sh) (Bytes × Sig)
/-- The answer to attempt `j`, named `d`, on the message `m`: what it shows and its signature. -/
abbrev AnsD (D Sh : Type) := ℕ → D → Bytes → PMF (Sh × Option Sig)
/-- The mean of `last` at the end of the run. -/
def valD {D Sh : Type} (ans : AnsD D Sh) (last : Bytes × Sig → Log → ℝ≥0∞) : RunD D Sh → Log → ℝ≥0∞
  | .ret o, log => last o log
  | .draw p k, log => mean p fun b => valD ans last (k b) log
  | .ask (.inl y) _, _ => y.elim
  | .ask (.inr x) k, log => mean (ans log.length x.1 x.2) fun r => valD ans last (k r.1) ((x.2, r.2) :: log)

variable {D Sh : Type} {f f' : AnsD D Sh} {last : Bytes × Sig → Log → ℝ≥0∞}

theorem valD_le_one (h : ∀ o l, last o l ≤ 1) (p : RunD D Sh) (log : Log) : valD f last p log ≤ 1 := by
  induction p generalizing log with
  | ret o => exact h o log
  | draw p k ih => exact mean_le_one p fun b => ih b log
  | ask x k ih => rcases x with y | x; exacts [y.elim, mean_le_one _ fun r => ih r.1 _]

/-- A run reads only the answers to attempts that are still to come. -/
theorem valD_later (p : RunD D Sh) (log : Log) (h : ∀ j, log.length ≤ j → f j = f' j) :
    valD f last p log = valD f' last p log := by
  induction p generalizing log with
  | ret o => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b log h)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [valD, h _ le_rfl]
    exact congrArg _ (funext fun r => ih r.1 _ fun j hj => h j (by simp at hj; omega))

theorem valD_capped (p : RunD D Sh) (log : Log) (n : ℕ) (hp : p.Calls Sum.isRight n)
    (h : ∀ j, j < log.length + n → f j = f' j) : valD f last p log = valD f' last p log := by
  induction p generalizing log n with
  | ret o => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b log n (hp b) h)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    have h1 : 1 ≤ n := hp.1
    simp only [valD, h _ (show log.length < log.length + n by omega)]
    exact congrArg _ (funext fun r => ih r.1 _ (n - 1) (hp.2 r.1) fun j hj => h j (by simp at hj; omega))

/-- A further signature in the log costs at most the chance that the run ends with it. -/
theorem valD_entry {m : Bytes} {σ : Sig} {log : Log} {out : Bytes × Sig → ℝ≥0∞}
    (h : ∀ pre o, last o (pre ++ (m, none) :: log) ≤ last o (pre ++ (m, some σ) :: log) + out o) (p : RunD D Sh)
    (pre : Log) : valD f last p (pre ++ (m, none) :: log) ≤ valD f last p (pre ++ (m, some σ) :: log) +
      valD f (fun o _ => out o) p (pre ++ (m, none) :: log) := by
  induction p generalizing pre with
  | ret o => exact h pre o
  | draw p k ih => exact (mean_mono p fun b _ => ih b pre).trans_eq (mean_add _ _ _)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [valD, List.length_append, List.length_cons]
    exact (mean_mono _ fun r _ => ih r.1 ((x.2, r.2) :: pre)).trans_eq (mean_add _ _ _)

theorem tsum_valD_out (G : ℝ≥0∞) (m : Bytes) (p : RunD D Sh) (log : Log) :
    ∑' σ : Sig, valD f (fun o _ => G * ind (o = (m, σ))) p log ≤ G := by
  induction p generalizing log with
  | ret o =>
    simp only [valD]
    rw [tsum_eq_single o.2 fun σ h => by rw [ind_neg fun e => h (by rw [e]), mul_zero]]
    exact mul_le_of_le_one_right' (ind_le_one _)
  | draw p k ih => simp only [valD]; rw [tsum_mean]; exact mean_le p fun b _ => ih b log
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [valD]; rw [tsum_mean]; exact mean_le _ fun r _ => ih r.1 _

/-- A change of the answer to attempt `τ` alone carries over to the run. -/
theorem hopD {τ : ℕ} {δ G : ℝ≥0∞} (hl : ∀ o l, last o l ≤ 1)
    (he : ∀ m σ log pre o, last o (pre ++ (m, none) :: log) ≤ last o (pre ++ (m, some σ) :: log) + G * ind (o = (m, σ)))
    (h : ∀ j, j ≠ τ → f' j = f j)
    (hs : ∀ d m (φ : Sh × Option Sig → ℝ≥0∞) (g : Sh → Sig → ℝ≥0∞), (∀ r, φ r ≤ 1) →
      (∀ y σ, φ (y, none) ≤ φ (y, some σ) + g y σ) → (∀ y, ∑' σ, g y σ ≤ G) →
      mean (f τ d m) φ ≤ mean (f' τ d m) φ + δ) (p : RunD D Sh) (log : Log) :
    valD f last p log ≤ valD f' last p log + δ := by
  induction p generalizing log with
  | ret o => exact le_self_add
  | draw p k ih =>
    simp only [valD]
    exact (mean_mono p fun b _ => ih b log).trans_eq (mean_add_const _ _ _)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    by_cases e : log.length = τ
    · have later (r : Sh × Option Sig) :
          valD f' last (k r.1) ((x.2, r.2) :: log) = valD f last (k r.1) ((x.2, r.2) :: log) :=
        valD_later _ _ fun j hj => h j (by simp at hj; omega)
      simp only [valD, e, later]
      exact hs x.1 x.2 _ (fun y σ => valD f (fun o _ => G * ind (o = (x.2, σ))) (k y) ((x.2, none) :: log))
        (fun r => valD_le_one hl _ _) (fun y σ => valD_entry (he x.2 σ log) (k y) []) fun y => tsum_valD_out G _ _ _
    · simp only [valD, h _ e]
      exact (mean_mono _ fun r _ => ih r.1 _).trans_eq (mean_add_const _ _ _)

/-- Serving a run with a host that answers each attempt by a program is the recursion `valD`. -/
theorem serve_valD (h : (x : Empty ⊕ D × Bytes) → Log → Closed (Two (fun _ : Empty => Unit) (fun _ => Sh) x × Log))
    (fin : (Bytes × Sig) × Log → Closed Prop) (ans : D → Bytes → Closed (Sh × Option Sig))
    (hh : ∀ x log, h (.inr x) log = (ans x.1 x.2).bind fun r => .ret (r.1, (x.2, r.2) :: log)) (p : RunD D Sh)
    (log : Log) : mean (law ((p.serve h log).bind fin)) ind =
      valD (fun _ d m => law (ans d m)) (fun o l => mean (law (fin (o, l))) ind) p log := by
  induction p generalizing log with
  | ret o => rfl
  | draw p k ih =>
    refine (congrArg (mean · ind) (law_draw p _)).trans ?_
    rw [mean_bind]; exact congrArg _ (funext fun b => ih b log)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [valD, ← ih, Prog.serve, hh, Law.bind_assoc]
    rw [law_bind', mean_bind]; rfl
end Nunatak.Band.Chain
