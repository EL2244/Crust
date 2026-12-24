import Moulin.Proof.Majority.Link.ComCoinLaw
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Majority.Roster.LoneKey
open _root_.Common Shared.Gauss Moulin.Engine Moulin.Engine.Maj MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.KeyStore
open Classical Function
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT)
open Common.Hop (val)
open _root_.Common (odds)
open Shared.Gauss.Tool.Hyb (tab avg_comm avg_const avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_map val_sample)
variable {G : Setup} {α β σ τ Q Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

theorem val_rel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {g : α → σ → ℝ≥0∞} {g' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → g a s = g' a t)
    (step : ∀ x s t φ φ', Rel s t → (∀ r s' t', Rel s' t' → φ (r, s') = φ' (r, t')) → avg (h x s) φ = avg (h' x t) φ')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h g p s = val h' g' p t := by
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s t e)
  | ask x k ih => intro s t e; rw [val_ask, val_ask]; exact step x s t _ _ e fun r s' t' e' => ih r s' t' e'
abbrev putCell (T : Tab V) (z : Z) (b : V z) : Tab V := update T z (some b)
theorem val_early (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (z₀ : Z) {g : α → Tab V × Tab V' → ℝ≥0∞}
    (hg : ∀ a T T', T z₀ = none → g a (T, T') = avg (ν z₀) fun b => g a (update T z₀ (some b), T'))
    (p : Prog (Z ⊕ Z') (Two V V') α) : ∀ T T', T z₀ = none →
      val (Com.beside (tab ν) ν') g p (T, T') = avg (ν z₀) fun b => val (Com.beside (tab ν) ν') g p (update T z₀ (some b), T') := by
  induction p with
  | ret a => intro T T' e; simp only [val_ret]; exact hg a T T' e
  | draw q k ih => intro T T' e; simp only [val_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b T T' e)
  | ask x k ih =>
    intro T T' e
    rcases x with z | z
    · simp only [val_ask, Tool.Hyb.both, avg_map]
      by_cases hz : z = z₀
      · subst hz
        simp only [tab, e, update_self, Option.elim_none, Option.elim_some, avg_map, avg_pure]
      · simp only [tab, update_of_ne hz]
        cases hT : T z with
        | some v => simp only [Option.elim_some, avg_pure]; exact ih v T T' e
        | none =>
          simp only [Option.elim_none, avg_map]
          rw [avg_comm]
          refine congrArg _ (funext fun v => (ih v _ T' ((update_of_ne (Ne.symm hz) _ _).trans e)).trans ?_)
          exact congrArg _ (funext fun b => by rw [update_comm hz])
    · simp only [val_ask, Tool.Hyb.both, avg_map]
      rw [avg_comm]
      exact congrArg _ (funext fun r => ih r.1 T r.2 e)
theorem tab_apart (ν : (z : Z) → PMF (V z)) {z z₀ : Z} (hz : z ≠ z₀) (T : Tab V) (b) (φ φ' : V z × Tab V → ℝ≥0∞)
    (h : ∀ v T', φ (v, update T' z₀ (some b)) = φ' (v, T')) : avg (tab ν z (update T z₀ (some b))) φ = avg (tab ν z T) φ' := by
  simp only [tab, update_of_ne hz]
  cases T z with
  | some v => simp only [Option.elim_some, avg_pure]; exact h _ _
  | none => simp only [Option.elim_none, avg_map]; exact congrArg _ (funext fun v => by rw [update_comm (Ne.symm hz), h])
variable (D : Finset (Fin 256))
theorem family_cells {ι : Type} [Fintype ι] (P : ι → Prop) (hP : ∀ j, ¬ P j) (b : ι → Cells) :
    (lawOf (askLaw 0) (family fun j => comKey (P j))).map (fun v j => cellsOf (v j).1) b = ∏ _x : ι, (Fintype.card Cells : ℝ≥0∞)⁻¹ := by
  rw [← lawOf_family_map (askLaw 0) (fun (_ : ι) (k : ComKey × (Fin 6 → O)) => cellsOf k.1), lawOf_family]
  refine prod_congr rfl fun j _ => ?_
  rw [lawOf_map, ← lawM_eq, eq_false (hP j), cells_law, PMF.uniformOfFintype_apply]
theorem keys_flat (E : Setup) (b : Party E → Cells) : (distM 0 (comKeys (G := E) 0)).map (fun k x => cellsOf (k.1 x)) b =
    ∏ _x : Party E, (Fintype.card Cells : ℝ≥0∞)⁻¹ := by
  rw [comKeys, lawM_eq, lawOf_map, PMF.map_comp]
  exact family_cells (fun j : Party E => j ∈ E.C ∧ j.val < 0) (fun _ h => Nat.not_lt_zero _ h.2) b
theorem block_law : (distM 0 (comKeys (G := numbers D) 0)).map (fun k x => cellsOf (k.1 x)) = unif Block :=
  flat_of_const _ (keys_flat (numbers D))
end MoulinUnaided.Whole.KeyStore
