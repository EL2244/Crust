import Gyre.Online.Proof.Plan
/-! # Changing the answer to one attempt of a run -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {Sh : Type} {f f' : AnswersOf Sh} {last : Bytes × Sig → Log → ℝ≥0∞}

theorem val_le_one (h : ∀ o l, last o l ≤ 1) (p : RunOf Sh) (log : Log) : val f last p log ≤ 1 := by
  induction p generalizing log with
  | ret o => exact h o log
  | draw p k ih => exact mean_le_one p fun b => ih b log
  | ask x k ih => rcases x with y | x; exacts [y.elim, mean_le_one _ fun r => ih r.1 _]

/-- A run reads only the answers to attempts that are still to come. -/
theorem val_later (p : RunOf Sh) (log : Log) (h : ∀ j, log.length ≤ j → f j = f' j) : val f last p log = val f' last p log := by
  induction p generalizing log with
  | ret o => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b log h)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [val, h _ le_rfl]
    exact congrArg _ (funext fun r => ih r.1 _ fun j hj => h j (by simp at hj; omega))

theorem val_capped (p : RunOf Sh) (log : Log) (n : ℕ) (hp : p.Calls Sum.isRight n) (h : ∀ j, j < log.length + n → f j = f' j) :
    val f last p log = val f' last p log := by
  induction p generalizing log n with
  | ret o => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b log n (hp b) h)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    have h1 : 1 ≤ n := hp.1
    simp only [val, h _ (show log.length < log.length + n by omega)]
    exact congrArg _ (funext fun r => ih r.1 _ (n - 1) (hp.2 r.1) fun j hj => h j (by simp at hj; omega))

/-- A value that only attempt `τ` reads may be drawn there. -/
theorem val_linear {γ : Type} (ν : PMF γ) (g : γ → AnswersOf Sh) (τ : ℕ) (h1 : ∀ b j, j ≠ τ → g b j = f j)
    (h2 : ∀ d m, f τ d m = ν.bind fun b => g b τ d m) (p : RunOf Sh) (log : Log) :
    mean ν (fun b => val (g b) last p log) = val f last p log := by
  induction p generalizing log with
  | ret o => exact mean_const _ _
  | draw p k ih => exact (mean_comm _ _ _).trans (congrArg _ (funext fun b => ih b log))
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    by_cases e : log.length = τ
    · simp only [val, e, h2, mean_bind]
      refine congrArg _ (funext fun b => congrArg _ (funext fun r => val_later _ _ fun j hj => h1 b j ?_))
      simp at hj; omega
    · simp only [val, h1 _ _ e]
      exact (mean_comm _ _ _).trans (congrArg _ (funext fun r => ih r.1 _))

/-- A further signature in the log costs at most the chance that the run ends with it. -/
theorem val_entry {m : Bytes} {σ : Sig} {log : Log} {out : Bytes × Sig → ℝ≥0∞}
    (h : ∀ pre o, last o (pre ++ (m, none) :: log) ≤ last o (pre ++ (m, some σ) :: log) + out o) (p : RunOf Sh) (pre : Log) :
    val f last p (pre ++ (m, none) :: log) ≤ val f last p (pre ++ (m, some σ) :: log) +
      val f (fun o _ => out o) p (pre ++ (m, none) :: log) := by
  induction p generalizing pre with
  | ret o => exact h pre o
  | draw p k ih => exact (mean_mono p fun b _ => ih b pre).trans_eq (mean_add _ _ _)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [val, List.length_append, List.length_cons]
    exact (mean_mono _ fun r _ => ih r.1 ((x.2, r.2) :: pre)).trans_eq (mean_add _ _ _)

theorem tsum_mean {α ι : Type} (p : PMF α) (g : ι → α → ℝ≥0∞) : ∑' i, mean p (g i) = mean p fun a => ∑' i, g i a := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm

theorem tsum_val_out (G : ℝ≥0∞) (m : Bytes) (p : RunOf Sh) (log : Log) :
    ∑' σ : Sig, val f (fun o _ => G * ind (o = (m, σ))) p log ≤ G := by
  induction p generalizing log with
  | ret o =>
    simp only [val]
    rw [tsum_eq_single o.2 fun σ h => by rw [ind_neg fun e => h (by rw [e]), mul_zero]]
    exact mul_le_of_le_one_right' (ind_le_one _)
  | draw p k ih => simp only [val]; rw [tsum_mean]; exact mean_le p fun b _ => ih b log
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [val]; rw [tsum_mean]; exact mean_le _ fun r _ => ih r.1 _

/-- An inequality between four answers to attempt `τ` carries over to the four runs. -/
theorem hop {f1 f2 f3 f4 : AnswersOf Sh} {τ : ℕ} {δ G : ℝ≥0∞} (hl : ∀ o l, last o l ≤ 1)
    (he : ∀ m σ log pre o, last o (pre ++ (m, none) :: log) ≤ last o (pre ++ (m, some σ) :: log) + G * ind (o = (m, σ)))
    (h : ∀ j, j ≠ τ → f2 j = f1 j ∧ f3 j = f1 j ∧ f4 j = f1 j)
    (hs : ∀ d m (φ : Sh × Option Sig → ℝ≥0∞) (g : Sh → Sig → ℝ≥0∞), (∀ r, φ r ≤ 1) →
      (∀ y σ, φ (y, none) ≤ φ (y, some σ) + g y σ) → (∀ y, ∑' σ, g y σ ≤ G) →
      mean (f1 τ d m) φ + mean (f2 τ d m) φ ≤ mean (f3 τ d m) φ + mean (f4 τ d m) φ + δ) (p : RunOf Sh) (log : Log) :
    val f1 last p log + val f2 last p log ≤ val f3 last p log + val f4 last p log + δ := by
  induction p generalizing log with
  | ret o => exact le_self_add
  | draw p k ih =>
    simp only [val, ← mean_add]
    exact (mean_mono p fun b _ => ih b log).trans_eq (mean_add_const _ _ _)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    by_cases e : log.length = τ
    · have later (r : Sh × Option Sig) (f : AnswersOf Sh) (hf : ∀ j, j ≠ τ → f j = f1 j) :
          val f last (k r.1) ((x.2, r.2) :: log) = val f1 last (k r.1) ((x.2, r.2) :: log) :=
        val_later _ _ fun j hj => hf j (by simp at hj; omega)
      simp only [val, e, later _ f2 fun j hj => (h j hj).1, later _ f3 fun j hj => (h j hj).2.1,
        later _ f4 fun j hj => (h j hj).2.2]
      exact hs x.1 x.2 _ (fun y σ => val f1 (fun o _ => G * ind (o = (x.2, σ))) (k y) ((x.2, none) :: log))
        (fun r => val_le_one hl _ _) (fun y σ => val_entry (he x.2 σ log) (k y) []) fun y => tsum_val_out G _ _ _
    · simp only [val, (h _ e).1, (h _ e).2.1, (h _ e).2.2, ← mean_add]
      exact (mean_mono _ fun r _ => ih r.1 _).trans_eq (mean_add_const _ _ _)

theorem wins_le_one (H : Bytes → Out) (pk : PK) (strong : Bool) (o : Bytes × Sig) (l : Log) : wins H pk strong o l ≤ 1 :=
  mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)

theorem wins_entry (H : Bytes → Out) (pk : PK) (strong : Bool) (m : Bytes) (σ : Sig) (log pre : Log) (o : Bytes × Sig) :
    wins H pk strong o (pre ++ (m, none) :: log) ≤ wins H pk strong o (pre ++ (m, some σ) :: log) +
      (if strong then 1 else 0) * ind (o = (m, σ)) := by
  cases strong with
  | false => simp [wins]
  | true =>
    by_cases e : o = (m, σ)
    · simp only [if_true, one_mul, ind_pos e]; exact (wins_le_one ..).trans le_add_self
    · refine le_trans (mul_le_mul_right (ind_mono fun h => ?_) _) le_self_add
      simp only [if_true, List.mem_append, List.mem_cons, Prod.mk.injEq, not_or, Option.some.injEq] at h ⊢
      exact ⟨h.1, fun c => e (Prod.ext c.1 c.2), h.2.2⟩

theorem serve_val (h : (x : Empty ⊕ Ask) → Log → Closed (Two (fun _ : Empty => Unit) (fun _ => Shown) x × Log))
    (fin : (Bytes × Sig) × Log → Closed Prop) (ans : ℕ → Vec 6 Fq → Bytes → Closed (Shown × Option Sig))
    (hh : ∀ x log, h (.inr x) log = (ans log.length x.1 x.2).bind fun r => .ret (r.1, (x.2, r.2) :: log)) (p : Run)
    (log : Log) : mean (law ((p.serve h log).bind fin)) ind =
      val (fun j d m => law (ans j d m)) (fun o l => mean (law (fin (o, l))) ind) p log := by
  induction p generalizing log with
  | ret o => rfl
  | draw p k ih =>
    refine (congrArg (mean · ind) (law_draw p _)).trans ?_
    rw [mean_bind]; exact congrArg _ (funext fun b => ih b log)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [val, ← ih, Prog.serve, hh, Law.bind_assoc]
    rw [law_bind', mean_bind]; rfl

/-- The game `play` is the recursion `val`. -/
theorem play_eq (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (B : Forger (.plain H expandA)) (a : Rho × Mat)
    (s : Pair) (answer : ℕ → Vec 6 Fq → Bytes → Bytes → Closed (Shown × Option Sig)) :
    law (play (.plain H expandA) strong B a s answer) True =
      val (fun j d m => law (answer j d m (muOf H (.of a (image a.2 s)) m))) (wins H (.of a (image a.2 s)) strong)
        (B (a, image a.2 s)) [] := by
  rw [← mean_ind_true]
  refine (serve_val _ _ (fun j d m => answer j d m (muOf H (.of a (image a.2 s)) m)) (fun _ _ => rfl) _ _).trans ?_
  congr 1
  funext o l
  refine (congrArg (mean · ind) (law_bind' (accepts (fixedHash H) 55 (.of a (image a.2 s)) o.1 o.2) _)).trans ?_
  rw [mean_bind, wins, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))
end Gyre.Online
