import Common.Hops.Proof.Eval
import Common.Hops.Proof.ToolsHold
import Common.Tools.Prog
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Whole.Coins.Marking
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common Shared.Gauss
open scoped ENNReal
open Shared.Gauss.Tool.Hyb (both tab nil avg_map avg_bind' val_ret val_draw val_ask val_bind val_map val_aside val_project val_pure)
variable {ι L Z β γ I Q σ α : Type} {V : Z → Type} {R : Q → Type}

theorem value_code (p : PMF β) {b : β} (hb : b ∈ p.support) : value p (code p b) = b := by
  have h : ∃ b' ∈ p.support, code p b' = code p b := ⟨b, hb, rfl⟩
  rw [value, dif_pos h]
  exact (Set.countable_iff_exists_injOn.1 p.support_countable).choose_spec h.choose_spec.1 hb h.choose_spec.2
theorem Marks.bind {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {p' : Keyed ι L V β} (h : Marks p p')
    {f : β → Prog (Empty ⊕ Z) (Two Nothing V) γ} {f'} (hf : ∀ b, Marks (f b) (f' b)) : Marks (p >>= f) (p' >>= f') := by
  induction h with
  | ret b => exact hf b
  | ask z _ ih => exact .ask z ih
  | fresh p _ ih => exact .fresh p ih
  | keyed p c l _ ih => exact .keyed p c l ih
  | cut p q g _ ih => exact .cut p q g ih
theorem Marks.serve {h : (x : Q) → σ → Prog (Empty ⊕ Z) (Two Nothing V) (R x × σ)} {h' : (x : Q) → σ → Keyed ι L V (R x × σ)}
    (hh : ∀ x s, Marks (h x s) (h' x s)) (B : Prog Q R β) (s : σ) : Marks (B.serve h s) (B.serve h' s) := by
  induction B generalizing s with
  | ret b => exact .ret _
  | draw p k ih => exact .fresh p fun c => ih c s
  | ask x k ih => exact (hh x s).bind fun r => ih r.1 r.2
abbrev Cells (ι L : Type) := Tab fun _ : ι × ℕ × L × PMF ℕ => ℕ
def next (y : Draw ι L) (z : (ι → ℕ) × Cells ι L) : PMF (ℕ × (ι → ℕ) × Cells ι L) :=
  (tab (V := fun _ : ι × ℕ × L × PMF ℕ => ℕ) (·.2.2.2) (y.1, z.1 y.1, y.2) z.2).map
    fun r => (r.1, Function.update z.1 y.1 (z.1 y.1 + 1), r.2)
theorem Marks.val {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {p' : Keyed ι L V β} (h : Marks p p') (ν : (z : Z) → PMF (V z))
    (fin : β → ℝ≥0∞) (n : ι → ℕ) (T : Cells ι L) (hT : ∀ c k y, n c ≤ k → T (c, k, y) = none) (S : Tab V) :
    Hop.val (both next ν) (fun b _ => fin b) p' ((n, T), S) = Hop.val (both nil ν) (fun b _ => fin b) p ((), S) := by
  induction h generalizing n T S with
  | ret b => simp
  | ask z _ ih => simp only [Tool.Hyb.val_ask, both, Tool.Hyb.avg_map]; exact congrArg _ (funext fun r => ih _ _ _ hT _)
  | fresh p _ ih => simp only [Tool.Hyb.val_draw]; exact congrArg _ (funext fun r => ih _ _ _ hT _)
  | keyed p c l _ ih =>
    simp only [Tool.Hyb.val_ask, Tool.Hyb.val_draw, both, next, tab, hT c _ _ le_rfl, Option.elim_none, Tool.Hyb.avg_map]
    refine le_antisymm (avg_le_avg fun b hb => le_of_eq ?_) (avg_le_avg fun b hb => ge_of_eq ?_)
    all_goals
      rw [value_code p hb]
      refine ih _ _ _ (fun c' k y hk => ?_) _
      have ne : (c', k, y) ≠ (c, n c, l, p.map (code p)) := fun e => by
        obtain ⟨rfl, rfl, -⟩ := e; rw [Function.update_self] at hk; omega
      refine (dif_neg ne).trans (hT _ _ _ (le_trans ?_ hk))
      by_cases e : c' = c
      · subst e; rw [Function.update_self]; omega
      · rw [Function.update_of_ne e]
  | cut p q g _ ih => rw [ih _ _ hT]; simp only [Tool.Hyb.val_draw, avg_bind', Tool.Hyb.avg_map]
theorem seeds_hold : Seeds := fun ι L I Q α R Γ m g A => by
  have e : (keying g ι false).chance (m.solver.run A) = Γ.chance A := by
    have one {τ Q' : Type} {R' : Q' → Type} (h : (x : Q') → τ → PMF (R' x × τ)) p t :
        val h (fun b _ => indB b) p t ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (Tool.Hyb.val_le_one _ _ (fun _ _ => Tool.Hyb.ind_le _) _ _)
    rw [Marking.solver, tools.composes, keying, Hop.box, chance_on, Game.chance, Tool.Hyb.odds_val]
    refine congrArg ENNReal.toReal ((lazy_run _ _ (fun b _ => pure (b && @decide True (propDecidable _))) _ () _).trans ?_)
    refine (val_aside ..).trans ((val_bind _ _ ((m.layer.run A ()).serve (number ι L).host (0 : ι → ℕ)) _ _).trans ?_)
    refine (congrArg (val _ · _ _) (funext fun r => funext fun t => ?_)).trans ((val_project (h' := next)
      (fun n t => (n, t.1.2)) (fun y n t φ => ?_) (fun b _ => indB b) _ _ _).trans ?_)
    · refine (val_pure ..).trans ?_
      cases r.1 <;> simp [lazy_pure, indB]
    · refine (val_map ..).trans ((Tool.Hyb.val_ask ..).trans ?_)
      simp only [both, next, Tool.Hyb.avg_map, lazyT_map, Tool.Hyb.val_ret]
      refine congrArg₂ avg ?_ (funext fun b => Tool.Hyb.val_ret ..)
      unfold tab
      cases h : t.1.2 (y.1, n y.1, y.2)
      exacts [lazyT_ask_none _ h, lazyT_ask_some _ h]
    · refine (val_aside ..).trans (Eq.trans ?_ (val_aside ..).symm)
      exact (m.marks.1.bind fun y => (Marks.serve m.marks.2.1 _ _).bind fun r => m.marks.2.2 _ _).val _ _ _ _ (fun _ _ _ _ => rfl) _
  have e' : (m.seeded g).chance A = (keying g ι true).chance (m.solver.run A) := by
    rw [Marking.seeded, Game.chance, tools.composes]; rfl
  rw [e', ← e, seeds]
  linarith [le_abs_self ((keying g ι true).chance (m.solver.run A) - (keying g ι false).chance (m.solver.run A))]
end MoulinUnaided.Whole.Draws
